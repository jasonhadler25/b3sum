import Contract

/-! The extracted lowercase hex encoder. The loop's two inlined reads
    must agree with the actual named constant. No encoder service. -/
open Aeneas Aeneas.Std Result ControlFlow b3sum_api Checked
namespace B3sumVerify.Hex

set_option maxRecDepth 9000
set_option maxHeartbeats 620000

/-- All 16 entries in the source table in their real order. -/
theorem alphabet : output.encode_hex_stack.HEX.val = (List.range 16).map (fun i => u8of (hexChar i)) := by
  unfold output.encode_hex_stack.HEX
  rfl

private theorem lookup (x : U8) (h : x.val < 16) :
    Std.Array.index_usize output.encode_hex_stack.HEX (UScalar.cast .Usize x) = ok (u8of (hexChar x.val)) := by
  have idx : (UScalar.cast .Usize x).val = x.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    have := usize_max_ge; rw [UScalar.max] at this; omega
  obtain ⟨v,call,eq⟩ := Checked.succeeds (Std.Array.index_usize_spec output.encode_hex_stack.HEX (UScalar.cast .Usize x)
    (by rw [idx]; change x.val < output.encode_hex_stack.HEX.val.length; rw [Std.Array.length_eq]; exact h))
  simp only [call, eq, alphabet, List.getElem_map, List.getElem_range, idx]

/-- The Rust expression shifts an unsigned byte by a signed immediate.
    Aeneas's wrapping shift requires an explicit U32 operand. -/
theorem split_byte (b : U8) :
    ∃ hi, (b >>> 4#i32 = ok hi ∧ U8.wrapping_shr b (IScalar.hcast .U32 4#i32) = hi) ∧
      hi.val = (byte b).toNat / 16 ∧ (b &&& 15#u8).val = (byte b).toNat % 16 := by
  obtain ⟨hi,run,amount,bits⟩ := succeeds (UScalar.ShiftRight_IScalar_spec b 4#i32 (by decide) (by decide))
  refine ⟨hi,⟨run,?_⟩,?_,?_⟩
  · apply UScalar.eq_of_val_eq
    change (U8.wrapping_shr b _).bv.toNat = hi.bv.toNat
    rw [U8.wrapping_shr_bv_eq,bits]; rfl
  · rw [amount,Nat.shiftRight_eq_div_pow]; rfl
  · change (b.val &&& (2^4-1)) = b.val % 2^4
    rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem put (buf : S U8) (i : Usize) (x : U8) (room : i.val < buf.val.length) :
    ∃ next, Slice.update buf i x = ok next ∧ next.val.length = buf.val.length ∧
      next.val.take (i.val+1) = buf.val.take i.val ++ [x] := by
  obtain ⟨out,run,rfl⟩ := succeeds (Slice.update_spec buf i x room)
  refine ⟨_,run,by simp [Slice.set_val_eq],?_⟩
  rw [Slice.set_val_eq,List.take_add_one,List.take_set_of_le (le_refl _),List.getElem?_set]
  simp [room]

abbrev Iter := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U8)

def atByte (src : S U8) (i : Usize) : Iter := ⟨⟨src,i.val⟩,i⟩

private theorem more (src : S U8) (i : Usize) (b : U8) (rest : List U8)
    (next : src.val.drop i.val = b :: rest) :
    ∃ j, core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter U8) (atByte src i) = ok (some (i,b),atByte src j) ∧
      j.val = i.val + 1 ∧ src.val.drop j.val = rest := by
  have len := congrArg List.length next
  rw [List.length_drop,List.length_cons] at len
  have left : i.val < src.val.length := by omega
  rw [List.drop_eq_getElem_cons left] at next
  obtain ⟨rfl,tail⟩ := List.cons.inj next
  obtain ⟨j,⟨inc,_⟩,v⟩ := add_usize_both i 1#usize (by rw [lit]; exact le_trans left src.property)
  rw [lit] at v
  refine ⟨j,?_,v,by rw [v,tail]⟩
  have lt : i.val < src.len.val := left
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,atByte,core.slice.iter.IteratorSliceIter.next,
    lt,↓reduceDIte,bind_ok,uncurry_apply_pair,inc,v]
  rfl

private theorem pair (b : U8) (k : Usize) (dst : S U8) (room : 2*k.val + 2 ≤ dst.val.length) :
    ∃ hi i j first second,
      (b >>> 4#i32 = ok hi ∧ U8.wrapping_shr b (IScalar.hcast .U32 4#i32) = hi) ∧
      (2#usize * k = ok i ∧ Usize.wrapping_mul 2#usize k = i) ∧
      (i + 1#usize = ok j ∧ Usize.wrapping_add i 1#usize = j) ∧
      Std.Array.index_usize output.encode_hex_stack.HEX (UScalar.cast .Usize hi) =
        ok (u8of (hexChar ((byte b).toNat / 16))) ∧
      Std.Array.index_usize output.encode_hex_stack.HEX (UScalar.cast .Usize (b &&& 15#u8)) =
        ok (u8of (hexChar ((byte b).toNat % 16))) ∧
      Slice.update dst i (u8of (hexChar ((byte b).toNat / 16))) = ok first ∧
      Slice.update first j (u8of (hexChar ((byte b).toNat % 16))) = ok second ∧
      second.val.length = dst.val.length ∧
      (second.val.take (2*(k.val+1))).map byte = (dst.val.take (2*k.val)).map byte ++ encodeHex [byte b] := by
  obtain ⟨hi,shift,digit,last⟩ := split_byte b
  have limit := (byte b).toBitVec.isLt
  change (byte b).toNat < 256 at limit
  have left := lookup hi (by omega)
  have right := lookup (b &&& 15#u8) (by omega)
  rw [digit] at left
  rw [last] at right
  have bound := dst.property
  obtain ⟨i,twice,idx⟩ := mul_usize_both 2#usize k (by rw [lit]; omega)
  rw [lit] at idx
  obtain ⟨j,add,pos⟩ := add_usize_both i 1#usize (by rw [lit]; omega)
  rw [lit] at pos
  obtain ⟨first,write,same,start⟩ := put dst i (u8of (hexChar ((byte b).toNat / 16))) (by omega)
  obtain ⟨second,write',sz,done⟩ := put first j (u8of (hexChar ((byte b).toNat % 16))) (by omega)
  refine ⟨hi,i,j,first,second,shift,twice,add,left,right,write,write',sz.trans same,?_⟩
  rw [show 2*(k.val+1) = j.val+1 by omega,done,pos,start,idx]
  simp [encodeHex]

theorem step (src dst : S U8) (k : Usize) (b : U8) (rest : List U8)
    (next : src.val.drop k.val = b :: rest) (room : 2*k.val + 2 ≤ dst.val.length) :
    ∃ j out, output.encode_hex_stack_loop.body (atByte src k) dst = ok (cont (atByte src j, out)) ∧
      j.val = k.val + 1 ∧ src.val.drop j.val = rest ∧ out.val.length = dst.val.length ∧
      (out.val.take (2*j.val)).map byte = (dst.val.take (2*k.val)).map byte ++ encodeHex [byte b] := by
  obtain ⟨j,read,v,tail⟩ := more src k b rest next
  obtain ⟨hi,i,l,first,out,shift,index,second,left,right,a,c,len,done⟩ := pair b k dst room
  refine ⟨j,out,?_,v,tail,len,by rw [v];exact done⟩
  unfold output.encode_hex_stack.HEX at left right
  simp only [output.encode_hex_stack_loop.body,read,bind_ok,uncurry_apply_pair,Std.lift,
    shift,index,second,left,right,a,c]

private theorem walk (src : S U8) (todo : List U8) (k : Usize) (dst : S U8)
    (left : src.val.drop k.val = todo) (total : k.val + todo.length = src.val.length)
    (fit : dst.val.length = 2 * src.val.length) :
    ∃ out, output.encode_hex_stack_loop (atByte src k) dst = ok out ∧
      out.val.length = dst.val.length ∧
      out.val.map byte = (dst.val.take (2*k.val)).map byte ++ encodeHex (todo.map byte) := by
  induction todo generalizing k dst with
  | nil =>
    have endOfInput : ¬ k.val < src.len.val := by
      change ¬ k.val < src.val.length; rw [List.length_nil] at total; omega
    have size : dst.val.length ≤ 2*k.val := by rw [List.length_nil] at total; omega
    refine ⟨dst,?_,rfl,by simp [List.take_of_length_le size,encodeHex]⟩
    rw [output.encode_hex_stack_loop,loop.eq_1]
    simp only [output.encode_hex_stack_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,
      atByte,core.slice.iter.IteratorSliceIter.next,endOfInput,↓reduceDIte,bind_ok,uncurry_apply_pair]
  | cons b rest ih =>
    rw [List.length_cons] at total
    obtain ⟨j,next,call,inc,remaining,size,wrote⟩ := step src dst k b rest left (by omega)
    obtain ⟨out,run,len,eq⟩ := ih j next remaining (by omega) (size.trans fit)
    refine ⟨out,?_,len.trans size,?_⟩
    · unfold output.encode_hex_stack_loop at run ⊢
      rw [loop.eq_1]; simp only [call,bind_ok]; exact run
    · rw [eq,wrote,List.append_assoc,List.map_cons]
      simp [encodeHex]

/-- Every destination with exactly twice the input extent. This includes
    empty input and unaligned tails. No assumption on its old contents. -/
theorem encoded (src dst : S U8) (fit : dst.val.length = 2 * src.val.length) :
    ∃ out, output.encode_hex_stack src dst = ok out ∧ out.val.length = dst.val.length ∧
      out.val.map byte = encodeHex (src.val.map byte) := by
  obtain ⟨out,run,len,eq⟩ := walk src src.val 0#usize dst (by simp) (by simp) fit
  refine ⟨out,?_,len,by simpa only [lit,Nat.mul_zero,List.take_zero,List.map_nil,List.nil_append] using eq⟩
  simp only [output.encode_hex_stack,core.slice.Slice.iter,bind_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  exact run

end B3sumVerify.Hex
