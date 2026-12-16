module
public import Api.Types
public import Api.Digest
@[expose] public section
open Aeneas Aeneas.Std Result
namespace actual_api

abbrev CV := Std.Array U32 8#usize
abbrev Block := Std.Array U8 64#usize
abbrev Key := Std.Array U8 32#usize
abbrev Arch := platform.Platform

/-- The remaining core calls. No service for `hash_with`, either serial
    route, the tree walk, context hashing, key decoding or digest equality.
    The two optional shortcut services and prefetch are used only on Arm. -/
class Machine where
  detect : Result Arch
  take : Arch → Bool → Result platform.Sme2Turn
  prefetch : Usize → Arch → Bool → Result Unit
  one : Option Arch → Slice U8 → CV → U8 → Result Key
  compress : Arch → CV → Block → U8 → U64 → U8 → Result CV
  chunks : tree.PlatformKernels → Slice U8 → U64 → Slice Key → Result (Usize × Slice Key)
  parents : tree.PlatformKernels → Slice Key → Slice Key → Result (Usize × Slice Key)
  subtree : tree.PlatformKernels → Slice U8 → Usize → U64 → Slice Key → Result (Option Usize × Slice Key)
  children : tree.PlatformKernels → Slice U8 → Usize → U64 → Result (Option (Std.Array Key 2#usize))

variable [m : Machine]
abbrev platform.Platform.detect := m.detect
abbrev platform.Sme2Turn.take := m.take
abbrev platform.Platform.compress_in_place := m.compress
abbrev tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.chunks := m.chunks
abbrev tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.parents := m.parents

def ct.eq_32 (x y : Key) : Result Bool := ok (CoreDigest.eq32 x y)
def core.str.Str.as_bytes (s : Str) : Result (Slice U8) := ok s

def core.mem.maybe_uninit.MaybeUninit.uninit (T : Type _) : Result (Option T) := ok none
def core.mem.maybe_uninit.MaybeUninit.write {T : Type _} (_ : Option T) (v : T) :
    Result (T × (T → Option T)) := ok (v,some)

def core.slice.SliceArray.as_flattened {T : Type u} {N : Usize} (s : Slice (Std.Array T N)) : Result (Slice T) :=
  let flat := s.val.flatMap Std.Array.val
  if h : flat.length ≤ Usize.max then ok (.from flat h) else fail .panic

def core.ops.range.RangeInclusive.contains {I T : Type _} (_ : core.cmp.PartialOrd I I)
    (lo : core.cmp.PartialOrd I T) (hi : core.cmp.PartialOrd T I)
    (r : core.ops.range.RangeInclusive I) (x : T) : Result Bool := do
  if r.exhausted then ok false else
    let b ← lo.le r.start x
    if b then hi.le x r.«end» else ok false

def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
    (_ : core.num.error.TryFromIntError) (_ : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := fail .panic

def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : U64) :=
  core.num.tryFromUScalar .Usize x

def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (x : Usize) :=
  core.num.tryFromUScalar .U8 x

namespace Chunks

def item {T : Type u} (n : Usize) (s : Slice T) (i : Fin (s.val.length / n.val)) : Std.Array T n :=
  .from ((s.val.drop (i.val * n.val)).take n.val) (by
    have h := Nat.mul_le_mul_right n.val i.isLt
    have h' := Nat.div_mul_le_self s.val.length n.val
    rw [Nat.succ_mul] at h
    simp only [List.length_take, List.length_drop]; omega)

def full {T : Type u} (n : Usize) (s : Slice T) : Slice (Std.Array T n) :=
  .from (List.ofFn (item n s)) (by
    rw [List.length_ofFn]; exact Nat.le_trans (Nat.div_le_self ..) s.property)

def tail {T : Type u} (n : Usize) (s : Slice T) : Slice T :=
  .from (s.val.drop (s.val.length / n.val * n.val)) (by
    rw [List.length_drop]; exact Nat.le_trans (Nat.sub_le ..) s.property)
end Chunks

def core.slice.Slice.as_chunks {T : Type u} (n : Usize) (s : Slice T) :
    Result (Slice (Std.Array T n) × Slice T) :=
  if n.val = 0 then fail .panic else ok (Chunks.full n s, Chunks.tail n s)

/- Only complete chunks are yielded. The unvisited tail stays in the slice.
   Each loan writes its own range back to the slice returned by later loans.
   `Encode.lean` proves the actual writes have width 4 and fit. -/
def core.slice.Slice.chunks_exact_mut {T : Type} (s : Slice T) (w : Usize) :
    Result (core.slice.iter.ChunksExactMut T × (core.slice.iter.ChunksExactMut T → Slice T)) :=
  if w.val = 0 then fail .panic else ok (⟨s,w.val,0⟩,fun it => it.buf)

def Chunks.view {T : Type} (s : Slice T) (i w : Nat) : Slice T :=
  .from ((s.val.drop i).take w) (by
    rw [List.length_take,List.length_drop]
    exact le_trans (Nat.min_le_right ..) (le_trans (Nat.sub_le ..) s.property))

def core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next
    {T : Type} (it : core.slice.iter.ChunksExactMut T) :
    Result (Option (Slice T) × core.slice.iter.ChunksExactMut T ×
      (core.slice.iter.ChunksExactMut T → Option (Slice T) → core.slice.iter.ChunksExactMut T)) :=
  if it.offset + it.width ≤ it.buf.val.length then
    let back (rest : core.slice.iter.ChunksExactMut T) (value : Option (Slice T)) :=
      match value with
      | none => rest
      | some chunk => { rest with buf := rest.buf.setSlice! it.offset chunk.val }
    ok (some (Chunks.view it.buf it.offset it.width), {it with offset := it.offset + it.width}, back)
  else ok (none,it,fun rest _ => rest)

/- Mixed zip: borrow only the left operand mutably. Both loops exhaust
   the left side first (or both together); keep its mutable writeback. -/
namespace core.iter
open Aeneas.Std.core.iter
structure traits.iterator.Iterator (I : Type u) (T : Type v) where
  next : I → Result (Option T × I × (I → Option T → I))

@[trait_default] def traits.iterator.Iterator.zip.trait_default {I T J U X : Type _}
    (_ : traits.iterator.Iterator I T) (d : Aeneas.Std.core.iter.traits.collect.IntoIterator X U J)
    (it : I) (s : X) : Result (adapters.zip.Zip I J × (adapters.zip.Zip I J → I)) := do
  let jt ← d.into_iter s
  ok (⟨it,jt⟩,fun z => z.fst)

def adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next {I T J U : Type _}
    (l : traits.iterator.Iterator I T) (r : Aeneas.Std.core.iter.traits.iterator.Iterator J U)
    (s : adapters.zip.Zip I J) : Result (Option (T × U) × adapters.zip.Zip I J ×
      (adapters.zip.Zip I J → Option (T × U) → adapters.zip.Zip I J)) := do
  let (a,i,f) ← l.next s.fst
  let back := fun (z : adapters.zip.Zip I J) (v : Option (T × U)) =>
    { z with fst := f z.fst (v.map Prod.fst) }
  match a with
  | none => ok (none,⟨i,s.snd⟩,back)
  | some x =>
    let (b,j) ← r.next s.snd
    match b with
    | none => ok (none,⟨i,j⟩,back)
    | some y => ok (some (x,y),⟨i,j⟩,back)
end core.iter
end actual_api
