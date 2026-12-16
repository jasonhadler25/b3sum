import Parse.Boundary
import Checked

/-! `what_does_check_do.md`: distinguish raw text, which must be safe to
    display, from the file name, which can contain escaped controls. -/
open Aeneas Aeneas.Std Result parse_api Checked
namespace B3sumVerify.Parse

/-- C0, DEL/C1 and the five code points or ranges in the checkfile rules. -/
def obscures (c : Char) : Bool :=
  let n := c.toNat
  decide (n ≤ 0x1F ∨ 0x7F ≤ n ∧ n ≤ 0x9F ∨ n = 0x61C ∨ 0x200E ≤ n ∧ n ≤ 0x200F ∨
    0x202A ≤ n ∧ n ≤ 0x202E ∨ 0x2066 ≤ n ∧ n ≤ 0x2069)

def valid (s : String) : Prop := Char.ofNat 0 ∉ s.toList ∧ Char.ofNat 0xFFFD ∉ s.toList

def printable (s : String) : Prop := valid s ∧ ∀ c ∈ s.toList, obscures c = false

private theorem c1 (x : U32) :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
      core.cmp.PartialOrdU32 ⟨128#u32,159#u32,false⟩ x =
      ok (decide (128 ≤ x.val ∧ x.val ≤ 159)) := by
  change (do let lo ← ok (decide (128#u32 ≤ x))
             if lo then ok (decide (x ≤ 159#u32)) else ok false) = _
  simp only [bind_tc_ok,UScalar.le_equiv,lit,decide_eq_true_eq]
  split <;> simp_all

private theorem separate (x : U32) (k : Result Bool) :
    (match x with
    | 1564#uscalar => ok true
    | 8206#uscalar => ok true
    | 8207#uscalar => ok true
    | _ => k) = (if x.val = 1564 ∨ x.val = 8206 ∨ x.val = 8207 then ok true else k) := by
  split
  · rfl
  · rfl
  · rfl
  rename_i a b d
  rw [ite_eq_right]
  rintro (h|h|h)
  · exact a (UScalar.eq_of_val_eq h)
  · exact b (UScalar.eq_of_val_eq h)
  · exact d (UScalar.eq_of_val_eq h)

set_option maxHeartbeats 550000 in
/-- Exact agreement on every Unicode scalar, including both ends of each
    range. The Rust callback itself is transparent in this capture. -/
theorem hazard (c : Char) : output.is_terminal_hazard c = ok (obscures c) := by
  let x : U32 := ⟨c.val.toBitVec⟩
  have cv : U32.Insts.CoreConvertFromChar.from c = ok x := rfl
  have bits : c.toNat = x.val := rfl
  simp only [output.is_terminal_hazard,cv,bind_ok,core.ops.range.RangeInclusive.new,c1,
    decide_eq_true_eq,obscures,bits]
  simp only [UScalar.lt_equiv,UScalar.le_equiv,UScalar.eq_equiv,lit]
  split_ifs
  all_goals try
    first | refine (separate x (ok true)).trans ?_ | refine (separate x (ok false)).trans ?_
    split
  all_goals
    apply congrArg ok
    symm
    first | (apply decide_eq_true; omega) | (apply decide_eq_false; omega)

abbrev predicate := Tuple.Insts.CoreOpsFunctionFnMutTupleCharBool

theorem applied (c : Char) : predicate.call_mut () c = ok (obscures c, ()) := by
  change (do let b ← output.is_terminal_hazard c; ok (b, ())) = _
  rw [hazard,bind_tc_ok]

theorem searched (cs : List Char) :
    ∃ rest, visit predicate cs () = ok (cs.any obscures, rest) := by
  induction cs with
  | nil => exact ⟨_,rfl⟩
  | cons c cs ih =>
    obtain ⟨rest,run⟩ := ih
    rw [visit,applied]
    cases h : obscures c <;>
      simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte,List.any_cons,h,
        Bool.false_or,Bool.true_or,run]
    all_goals exact ⟨_,rfl⟩

theorem accepted_chars (s : String) :
    ∃ b rest, core.iter.traits.iterator.Iterator.any.default
      core.iter.traits.iterator.IteratorChars predicate ⟨s.toList⟩ () = ok (b, rest) ∧
      (b = false ↔ ∀ c ∈ s.toList, obscures c = false) := by
  obtain ⟨rest,run⟩ := searched s.toList
  exact ⟨_,rest,run,by simp [List.any_eq_false]⟩

/-- Both checks on the original name and the decoded one use this code. -/
theorem characters (s : String) :
    (valid s → check.check_for_invalid_characters s = ok (.Ok ())) ∧
    (¬valid s → ∃ e, check.check_for_invalid_characters s = ok (.Err e)) := by
  rw [invalid]
  unfold valid
  split_ifs <;> simp_all
end B3sumVerify.Parse
