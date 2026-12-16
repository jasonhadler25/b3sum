import Bytes

/-! `hasher::le_bytes` in the locked crate: chunks_exact_mut(4).zip(words).
    The eight loans are applied on the way out of the loop. Check each
    write and the complete byte order, not just the length of the array. -/
open Aeneas Aeneas.Std Result ControlFlow actual_api Checked
namespace OneBlock.Encode
abbrev Pair := core.iter.adapters.zip.Zip (core.slice.iter.ChunksExactMut U8) (core.slice.iter.Iter U32)

private def it (out : S U8) (cv : CV) (k : Nat) : Pair := ⟨⟨out,4,4*k⟩,⟨cv.to_slice,k⟩⟩
private def put (k : Nat) (w : U32) (z : Pair) : Pair :=
  { z with fst := { z.fst with buf := z.fst.buf.setSlice! (4*k) (core.num.U32.to_le_bytes w).val } }

private theorem step (out : S U8) (cv : CV) (k : Nat) (hk : k < cv.val.length)
    (space : 4*k+4 ≤ out.val.length) (back : Pair → Pair) :
    hasher.le_bytes_loop.body (it out cv k) back =
      ok (cont (it out cv (k+1),fun z => back (put k cv.val[k] z))) := by
  have hi : k < cv.to_slice.len.val := by simpa using hk
  have cp := copy (Chunks.view out (4*k) 4) (core.num.U32.to_le_bytes (cv.to_slice[k]'hi)).to_slice
    (by simp [Chunks.view]; omega)
  simp only [hasher.le_bytes_loop.body,it,
    actual_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next,
    space,↓reduceIte,core.slice.iter.IteratorSliceIter.next,hi,↓reduceDIte,bind_ok,
    uncurry_apply_pair,Std.lift,Option.map_some]
  erw [cp,bind_ok,Slice.getElem_Nat_eq cv.to_slice k hi]
  simp only [put,Nat.mul_succ,Std.Array.val_to_slice]

private theorem last (out : S U8) (cv : CV) (h : out.val.length = 32) (back : Pair → Pair) :
    hasher.le_bytes_loop.body (it out cv 8) back = ok (done (back (it out cv 8))) := by
  have no : ¬ 4*8+4 ≤ out.val.length := by omega
  simp only [hasher.le_bytes_loop.body,it,
    actual_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next,
    no,↓reduceIte,bind_ok,uncurry_apply_pair]

private theorem write (s : S U8) (i : Nat) (x : Four) (h : i+4 ≤ s.val.length) :
    (s.setSlice! i x.val).val.drop i = x.val ++ s.val.drop (i+4) := by
  rw [Slice.setSlice!_val,List.setSlice!,x.property,lit,Nat.min_eq_left (by omega),
      List.take_of_length_le (show x.val.length ≤ 4 by simp),List.append_assoc,
      List.drop_left' (by rw [List.length_take]; omega)]

private theorem suffix (out : S U8) (cv : CV) (len : out.val.length = 32)
    (r k : Nat) (h : k+r = 8) (back : Pair → Pair) :
    ∃ z, hasher.le_bytes_loop (it out cv k) back = ok (back z) ∧
      z.fst.buf.val.length = 32 ∧ (z.fst.buf.val.drop (4*k)).map byte =
        ((cv.val.drop k).map as32).flatMap octets := by
  induction r generalizing k back with
  | zero =>
    have : k = 8 := by omega
    subst k
    refine ⟨it out cv 8,?_,len,?_⟩
    · unfold hasher.le_bytes_loop
      rw [loop.eq_1]; simp only [last _ _ len,bind_ok]
    · simp [it,List.drop_eq_nil_of_le (Nat.le_of_eq len)]
  | succ r ih =>
    have hk : k < cv.val.length := by simp; omega
    obtain ⟨z,run,l,post⟩ := ih (k+1) (by omega) (fun e => back (put k cv.val[k] e))
    refine ⟨put k cv.val[k] z,?_,?_,?_⟩
    · unfold hasher.le_bytes_loop
      rw [loop.eq_1]; simp only [step out cv k hk (by omega),bind_ok]; exact run
    · simp [put,l]
    · rw [Nat.mul_succ] at post
      simp only [put,write z.fst.buf (4*k) (core.num.U32.to_le_bytes cv.val[k]) (by omega),
        List.map_append,encode,post,List.drop_eq_getElem_cons hk,List.map_cons,List.flatMap_cons]

theorem output (cv : CV) : hasher.le_bytes cv = ok (Walk.pack (words cv)) := by
  let init := Std.Array.repeat 32#usize 0#u8
  obtain ⟨z,run,l,post⟩ := suffix init.to_slice cv (by simp [init]) 8 0 rfl id
  change hasher.le_bytes_loop ⟨⟨init.to_slice,4,0⟩,⟨cv.to_slice,0⟩⟩ (fun z => z) = ok z at run
  simp only [hasher.le_bytes,Std.lift,Std.Array.to_slice_mut,core.slice.Slice.chunks_exact_mut,
    lit,show ¬(4:Nat) = 0 by decide,↓reduceIte,bind_ok,uncurry_apply_pair,
    actual_api.core.iter.traits.iterator.Iterator.zip.trait_default,
    SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  unfold init at run
  erw [run,bind_ok]
  apply congrArg ok; apply Std.Array.ext
  apply (List.map_injective_iff.mpr (show Function.Injective byte from
    fun a b e => congrArg (fun u : UInt8 => (⟨u.toBitVec⟩ : U8)) e))
  simp only [Nat.mul_zero,List.drop_zero] at post
  rw [Std.Array.from_slice_val _ _ l,post,Walk.packed,Blake3.bytesLE,List.toList_toArray,words_list]
  rfl
end OneBlock.Encode
