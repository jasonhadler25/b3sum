import Encode
import Walk.Model

/-! The parent-root call from the locked PlatformKernels implementation.
    Only the compression is a service; its input words, counter, block
    length, flags and returned byte order follow from the program. -/
open Aeneas Aeneas.Std Result actual_api Checked OneBlock Walk
namespace Serial
open tree.PlatformKernels.Insts
abbrev K := tree.PlatformKernels

def domain (k : K) : Walk.Domain := ⟨words k.key,k.flags.val.toUInt32⟩

def joined (l r : Digest) : Block := .from (l.val ++ r.val)
  (by rw [List.length_append,l.property,r.property]; rfl)

private theorem flatten (l r : Digest) :
    core.slice.SliceArray.as_flattened (Std.Array.make 2#usize [l,r]).to_slice = ok (joined l r).to_slice := by
  have fit : (l.val ++ r.val).length ≤ Usize.max := by
    rw [List.length_append,l.property,r.property,lit]; scalar_tac
  simp only [core.slice.SliceArray.as_flattened,Std.Array.val_to_slice,Std.Array.make_val,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,fit,↓reduceDIte]
  apply congrArg ok; apply Slice.ext; rw [Slice.from_val,Std.Array.val_to_slice,joined,Std.Array.from_val]

private theorem view (b : Block) :
    core.array.TryFromSharedArraySlice.try_from 64#usize b.to_slice = ok (.Ok b) := by
  have l : b.to_slice.len = 64#usize := UScalar.eq_of_val_eq (by simp)
  simp only [core.array.TryFromSharedArraySlice.try_from,l,↓reduceDIte]
  apply congrArg ok; apply congrArg core.result.Result.Ok; apply Std.Array.ext
  rw [Std.Array.from_val,Std.Array.val_to_slice]

private theorem length :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from BLOCK_LEN = ok (.Ok 64#u8) := by
  simp only [BLOCK_LEN,U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,core.num.tryFromUScalar,lit]
  rw [ite_eq_left (by rw [UScalar.max,UScalarTy.U8_numBits_eq]; decide)]
  congr 2; apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq,lit,lit]; rfl

private theorem blockWords (l r : Words) :
    Blake3.wordsLE (bytes (joined (pack l) (pack r)).val) 0 16 = l ++ r := by
  have pair : bytes (joined (pack l) (pack r)).val = Blake3.bytesLE (l ++ r).toList := by
    apply ByteArray.ext; apply Array.toList_inj.mp
    rw [bytes,List.toList_toArray,joined,Std.Array.from_val,List.map_append,Walk.packed,Walk.packed,
      Vector.toList_append]
    simp only [Blake3.bytesLE,List.toList_toArray,List.flatMap_append]
  rw [pair]; exact unbytes (l ++ r)

private theorem flags (f : U8) : (f ||| 4#u8 ||| 8#u8).val.toUInt32 =
    (f.val.toUInt32 ||| Blake3.PARENT ||| Blake3.ROOT) := by
  apply UInt32.toNat_inj.mp
  have h (a : U8) : a.val.toUInt32.toNat = a.val := by
    have : a.val < 256 := a.hBounds
    rw [Nat.toUInt32_eq,UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  rw [h,UScalar.val_or,UScalar.val_or,UInt32.toNat_or,UInt32.toNat_or,h]; rfl

def compressed (cv : CV) (b : Block) (f : U8) : CV :=
  rust (Blake3.first8 (Blake3.BLAKE3_COMPRESS (words cv) (Blake3.wordsLE (bytes b.val) 0 16)
    0 64 f.val.toUInt32))

/-- One full block, counter zero, no premise on the Rust caller. -/
def Compression (m : Machine) : Prop := ∀ (p : Arch) (cv : CV) (b : Block) (f : U8),
  m.compress p cv b 64#u8 0#u64 f = ok (compressed cv b f)

variable [m : Machine]

theorem parent_call (k : K) (l r : Digest) :
    Blake3_servil_coreTreeKernels.parent_root k (Std.Array.make 2#usize [l,r]) = (do
      let cv ← m.compress k.platform k.key (joined l r) 64#u8 0#u64 (k.flags ||| 4#u8 ||| 8#u8)
      hasher.le_bytes cv) := by
  simp only [Blake3_servil_coreTreeKernels.parent_root,Std.lift,bind_ok,flatten,view,
    core.result.Result.expect,length,core.result.Result.unwrap,platform.Platform.compress_in_place,
    show PARENT = ok 4#u8 by rw [PARENT]; rfl,show ROOT = ok 8#u8 by rw [ROOT]; rfl]

theorem parent (native : Compression m) (k : K) (l r : Words) :
    Blake3_servil_coreTreeKernels.parent_root k (pairBytes l r) =
      ok (digest (Blake3.parentNode (domain k).key (domain k).mode l r)) := by
  rw [pairBytes,parent_call,native,bind_ok,Encode.output,compressed,words_rust,blockWords,flags]
  rfl
end Serial
