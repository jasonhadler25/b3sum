import Decode.Digits
open Aeneas Aeneas.Std Result ControlFlow decode_api Checked
namespace B3sumVerify.Escape

abbrev read := check.unescape_loop0.body
abbrev loopRun := check.unescape_loop0
abbrev reply (s : String) := (core.result.Result.Ok s : Reply)

/-- A first slash must really be followed by another byte. Offset
    arithmetic in both profiles stays in range, even at maximum size. -/
theorem lead (a b : String) (plain : '\\' ∉ a.toList) (fit : Fits (a ++ "\\" ++ b)) :
    let path := a ++ "\\" ++ b
    ∃ i n pred, core.str.Str.find Char.Insts.CoreStrPatternPattern path (Char.ofNat 92) = ok (some i) ∧
      core.str.Str.len path = ok n ∧
      (n - 1#usize = ok pred ∧ Std.lift (Usize.wrapping_sub n 1#usize) = ok pred) ∧
      (i < pred ↔ b ≠ "") ∧ Str.Insts.CoreOpsIndexIndex.index left path ⟨i⟩ = ok a ∧
      ∃ j, (i + 1#usize = ok j ∧ Std.lift (Usize.wrapping_add i 1#usize) = ok j) ∧
        Str.Insts.CoreOpsIndexIndex.index right path ⟨j⟩ = ok b := by
  intro path
  obtain ⟨n,call,sz⟩ := len path fit
  have width : path.utf8ByteSize = a.utf8ByteSize + 1 + b.utf8ByteSize := by
    unfold path; rw [String.utf8ByteSize_append,String.utf8ByteSize_append]; rfl
  have all : a.utf8ByteSize + 1 + b.utf8ByteSize ≤ Usize.max := by rw [← width];exact fit
  obtain ⟨i,find,size⟩ := hit '\\' a b plain (by unfold Fits;omega)
  obtain ⟨pred,⟨sub,wrap⟩,p⟩ := sub_usize_both n 1#usize (by rw [lit];omega)
  obtain ⟨j,⟨add,plus⟩,jv⟩ := add_usize_both i 1#usize (by rw [lit];omega)
  refine ⟨i,n,pred,find,call,⟨sub,congrArg ok wrap⟩,?_,?_,j,⟨add,congrArg ok plus⟩,?_⟩
  · rw [UScalar.lt_equiv,p,lit,ne_eq,← String.utf8ByteSize_eq_zero_iff];omega
  · unfold path;rw [String.append_assoc]; exact before _ _ _ size
  · exact after _ _ _ (by rw [String.utf8ByteSize_append,jv,lit,size];rfl)

theorem first (s : String) (c : Char) (xs : List Char) (eq : s.toList = c :: xs) :
    ∃ it rest, core.str.Str.chars s = ok it ∧
      core.str.iter.Chars.Insts.CoreIterTraitsIteratorIteratorChar.next it = ok (some c,rest) := by
  refine ⟨⟨s.toList⟩,⟨xs⟩,rfl,?_⟩
  rw [eq];rfl

theorem final (s acc : String) (free : '\\' ∉ s.toList) :
    read s acc = ok (done (reply (acc ++ s))) := by
  have no := miss (Char.ofNat 92) s free
  simp only [read,check.unescape_loop0.body,no,bind_ok,alloc.string.String.push_str,
    alloc.string.String.shrink_to_fit,reply]

theorem trailing (a acc : String) (free : '\\' ∉ a.toList) (fit : Fits (a ++ "\\")) :
    read (a ++ "\\") acc = ok (done invalid) := by
  obtain ⟨i,n,p,find,size,both,guard,_⟩ := lead a "" free (by simpa)
  rw [String.append_empty] at find size
  have no := mt guard.mp (not_not.mpr rfl)
  simp only [read,check.unescape_loop0.body,find,bind_ok,size,both,no,↓reduceIte]
  simp [invalid,decode_api.core.fmt.Arguments.from_str,decode_api.toStr,alloc.fmt.format,core.hint.must_use,
    parse_api.core.fmt.Arguments.from_str,parse_api.alloc.fmt.format,parse_api.core.hint.must_use,parse_api.toStr]
end B3sumVerify.Escape
