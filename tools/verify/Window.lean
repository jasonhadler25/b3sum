import Contract

/-! C2SP XOF bytes. No appeal to an assumed concatenation property of
    a reader: prove it from the definition of `Blake3.output`. -/
open Aeneas Aeneas.Std Result b3sum_api Checked
namespace B3sumVerify

abbrev Reader := blake3_servil.wrappers.OutputReader

def xof (mode : blake3_servil_core.Mode) (data : List U8) (n : Nat) : List UInt8 :=
  match mode with
  | .Plain => (Blake3.hash (bytes data) n).data.toList
  | .Keyed key => (Blake3.keyed_hash (bytes key.val) (bytes data) n).data.toList
  | .DeriveKey ctx => (Blake3.derive_key ctx.toUTF8 (bytes data) n).data.toList

theorem xof_digest (mode : blake3_servil_core.Mode) (data : List U8) :
    xof mode data 32 = c2spDigest mode data := by cases mode <;> rfl

private def block (r : Blake3.Node) (i : Nat) :=
  (Blake3.BLAKE3_COMPRESS r.h r.m i.toUInt64 r.len (r.flags ||| Blake3.ROOT)).toList

private def octets (w : Blake3.Word) :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

private def full (r : Blake3.Node) (n : Nat) : List UInt8 :=
  ((List.range n).map (block r)).flatten.flatMap octets

private theorem full_length (r : Blake3.Node) (n : Nat) : (full r n).length = 64 * n := by
  have size (l : List Blake3.Word) : (l.flatMap octets).length = 4 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      have : (octets a).length = 4 := rfl
      omega
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold full at ih ⊢
    rw [List.range_succ,List.map_append,List.flatten_append,List.flatMap_append,List.length_append,ih]
    simp only [List.map_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,size,block,
      Vector.length_toList,Nat.mul_succ]

private theorem xof_full (m : blake3_servil_core.Mode) (data : List U8) :
    ∃ r, ∀ n, xof m data n = (full r ((n+63)/64)).take n := by
  have out (r : Blake3.Node) (n : Nat) :
      (Blake3.output r n).data.toList = (full r ((n+63)/64)).take n := by
    unfold Blake3.output Blake3.bytesLE
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      List.toList_toArray, Nat.sub_zero, List.drop_zero]
    rfl
  cases m <;> simp only [xof,Blake3.hash,Blake3.keyed_hash,Blake3.derive_key,Blake3.blake3] <;>
    exact ⟨_,fun n => out _ n⟩

theorem xof_length (m : blake3_servil_core.Mode) (data : List U8) (n : Nat) :
    (xof m data n).length = n := by
  obtain ⟨r,h⟩ := xof_full m data
  rw [h,List.length_take,full_length]; omega

theorem xof_prefix (m : blake3_servil_core.Mode) (data : List U8) (k n : Nat) (le : k ≤ n) :
    (xof m data n).take k = xof m data k := by
  obtain ⟨r,h⟩ := xof_full m data
  rw [h,h,List.take_take,Nat.min_eq_left le]
  have add : (n+63)/64 = (k+63)/64 + ((n+63)/64 - (k+63)/64) := by omega
  conv => lhs; rw [add,full,List.range_add,List.map_append,List.flatten_append,List.flatMap_append]
  apply List.take_append_of_le_length
  have := full_length r ((k+63)/64)
  unfold full at this; omega

def advance (r : Reader) (n : Nat) : Reader := {r with pos := r.pos + n}

def window (r : Reader) (n : Nat) := (xof r.mode r.data (r.pos + n)).drop r.pos

theorem window_length (r : Reader) (n : Nat) : (window r n).length = n := by
  rw [window,List.length_drop,xof_length]; omega

theorem window_split (r : Reader) (k n : Nat) (le : k ≤ n) :
    window r k ++ window (advance r k) (n-k) = window r n := by
  unfold window advance
  simp only [show r.pos + k + (n - k) = r.pos + n by omega]
  rw [← xof_prefix r.mode r.data (r.pos+k) (r.pos+n) (by omega), List.drop_take,
    Nat.add_sub_cancel_left, ← List.drop_drop, List.take_append_drop]

/-- Exact-size view of the next `n` bytes (the proof of fit is needed
    even though the entire requested output need not fit in a buffer). -/
def piece (r : Reader) (n : Nat) (h : n ≤ Usize.max) : S U8 :=
  Slice.from ((window r n).map u8of) (by rw [List.length_map,window_length]; exact h)

theorem piece_length (r : Reader) (n : Nat) (h : n ≤ Usize.max) :
    (piece r n h).val.length = n := by rw [piece,Slice.from_val,List.length_map,window_length]

theorem piece_bytes (r : Reader) (n : Nat) (h : n ≤ Usize.max) :
    (piece r n h).val.map byte = window r n := by rw [piece,Slice.from_val,map_byte_u8of]

/-- Contract on the `blake3-servil` call only. No specification of the
    `b3sum` transfer count, slicing, emission or error path is assumed. -/
structure ReaderContract (rt : B3sumRuntime) : Prop where
  fill : ∀ (r : Reader) (buf : S U8), r.data.length < 2^64 → r.pos + buf.val.length < 2^64 →
    rt.b3_reader_fill r buf = ok (advance r buf.val.length, piece r buf.val.length buf.property)

theorem reader_consistent :
    ∃ rt : B3sumRuntime, Blake3Contract rt ∧ HostContract rt ∧ ReaderContract rt := by
  obtain ⟨rt,hb,hh⟩ := runtime_consistent
  let rt' : B3sumRuntime := {rt with
    b3_reader_fill r buf := ok (advance r buf.val.length, piece r buf.val.length buf.property)}
  exact ⟨rt', ⟨hb.hash_with_exact,hb.hasher_new_exact,hb.hasher_update_exact,hb.hasher_update_mt_exact,
    hb.hasher_finalize_exact,hb.hash_as_bytes_exact,hb.hash_eq_exact,hb.cv_as_bytes_exact,
    hb.last_cv_as_bytes_exact,hb.parent_cvs_exact,hb.last_parent_cv_exact,hb.root_hash_exact⟩,
    ⟨hh.use_pool_total,hh.check_poison_exact,hh.encode_hex_exact,hh.escape_total,hh.format_total⟩,
    ⟨fun _ _ _ _ => rfl⟩⟩

end B3sumVerify
