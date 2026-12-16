import Decode.Funs
import Decode.Plan
import Parse.Text

/-! UTF-8 positions, not scalar counts. In particular, recovering a
    complete ASCII byte prefix suffices to cut at a scalar boundary. -/
open Aeneas Aeneas.Std Result decode_api Checked
namespace B3sumVerify.Escape

def raw (s : String) := s.toUTF8.data.toList
def Fits (s : String) := s.utf8ByteSize ≤ Usize.max

theorem append (s t : String) : raw (s ++ t) = raw s ++ raw t := by
  simp only [raw,String.toUTF8_eq_toByteArray,String.toByteArray_append,ByteArray.toList_data_append]

theorem width (s : String) : (raw s).length = s.utf8ByteSize := by
  rw [raw,_root_.Array.length_toList]; rfl

theorem rebuild (s : String) : (raw s).toByteArray = s.toByteArray := by
  apply ByteArray.ext; simp [raw]

theorem utf8 (s : String) : decode (raw s) = ok s := by
  rw [decode,rebuild,String.fromUTF8?,dite_eq_left s.isValidUTF8]; rfl

theorem front {a s : String} {b : List UInt8} (pre : raw s = raw a ++ b) : ∃ t, s = a ++ t := by
  have h : a.toList.utf8Encode ++ b.toByteArray = s.toList.utf8Encode := by
    have e := congrArg List.toByteArray pre
    rw [rebuild,List.toByteArray_append,rebuild] at e
    rw [← String.toByteArray_ofList,← String.toByteArray_ofList,String.ofList_toList,String.ofList_toList,e]
  obtain ⟨t,eq⟩ := List.isPrefix_of_utf8Encode_append_eq_utf8Encode _ h
  exact ⟨String.ofList t,String.toList_injective (by rw [String.toList_append,String.toList_ofList,eq])⟩

theorem counted (n : Nat) (fit : n ≤ Usize.max) : ∃ v, count n = ok v ∧ v.val = n := by
  rw [count,ite_eq_left fit]
  have lo : n < 2^UScalarTy.Usize.numBits := by
    rw [← UScalar.max_USize_eq,UScalar.max] at fit
    have : 0 < 2^UScalarTy.Usize.numBits := Nat.two_pow_pos _
    omega
  exact ⟨_,rfl,Nat.mod_eq_of_lt lo⟩

theorem len (s : String) (fits : Fits s) : ∃ v, core.str.Str.len s = ok v ∧ v.val = s.utf8ByteSize :=
  counted _ fits

abbrev left := core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr
abbrev right := core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr

theorem before (a b : String) (n : Usize) (size : n.val = a.utf8ByteSize) :
    Str.Insts.CoreOpsIndexIndex.index left (a ++ b) ⟨n⟩ = ok a := by
  have bound : n.val ≤ (a ++ b).toUTF8.size := by simp [size]
  change (if n.val ≤ (a ++ b).toUTF8.size then decode ((raw (a ++ b)).take n.val) else fail .panic) = _
  rw [ite_eq_left bound,append,size,← width,List.take_left,utf8]

theorem after (a b : String) (n : Usize) (size : n.val = a.utf8ByteSize) :
    Str.Insts.CoreOpsIndexIndex.index right (a ++ b) ⟨n⟩ = ok b := by
  have bound : n.val ≤ (a ++ b).toUTF8.size := by simp [size]
  change (if n.val ≤ (a ++ b).toUTF8.size then decode ((raw (a ++ b)).drop n.val) else fail .panic) = _
  rw [ite_eq_left bound,append,size,← width,List.drop_left,utf8]

theorem hit (c : Char) (a b : String) (no : c ∉ a.toList) (fit : Fits a) :
    ∃ i, core.str.Str.find Char.Insts.CoreStrPatternPattern (a ++ String.ofList [c] ++ b) c = ok (some i) ∧
      i.val = a.utf8ByteSize := by
  obtain ⟨i,counted,size⟩ := counted _ fit
  refine ⟨i,?_,size⟩
  rw [core.str.Str.find,String.toList_append,String.toList_append,String.toList_ofList,
      Parse.separate c [] a.toList b.toList no]
  simp only [String.ofList_toList,String.toUTF8_eq_toByteArray,String.size_toByteArray,counted,bind_ok]

theorem miss (c : Char) (a : String) (no : c ∉ a.toList) :
    core.str.Str.find Char.Insts.CoreStrPatternPattern a c = ok none := by
  rw [core.str.Str.find]
  cases h : parse_api.splitFirst [c] a.toList with
  | none => rfl
  | some pair =>
    obtain ⟨x,y⟩ := pair
    exact False.elim (no (by rw [Parse.joined _ _ _ _ h];simp))

private theorem split {c : Char} {xs : List Char} (h : c ∈ xs) :
    ∃ a b, xs = a ++ c :: b ∧ c ∉ a := by
  induction xs with
  | nil => contradiction
  | cons v vs ih =>
    by_cases first : c = v
    · exact ⟨[],vs,by rw [first];rfl,by simp⟩
    obtain ⟨a,b,eq,no⟩ := ih ((List.mem_cons.mp h).resolve_left first)
    exact ⟨v :: a,b,by rw [eq];rfl,by simp [first,no]⟩

theorem separate (c : Char) (s : String) :
    (c ∉ s.toList) ∨ ∃ a b : String, s = a ++ String.ofList [c] ++ b ∧ c ∉ a.toList := by
  by_cases free : c ∈ s.toList
  · obtain ⟨a,b,pre,no⟩ := split free
    refine .inr ⟨String.ofList a,String.ofList b,?_,by rwa [String.toList_ofList]⟩
    apply String.toList_injective
    simp only [String.toList_append,String.toList_ofList,List.append_assoc,List.singleton_append,pre]
  · exact .inl free
end B3sumVerify.Escape
