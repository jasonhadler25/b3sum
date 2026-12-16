import Decode.Advance
open Aeneas Aeneas.Std Result decode_api Checked
namespace B3sumVerify.Escape

private theorem ended (s : Slice U8) (i : Nat) (cp : U32) (h : s.val.drop i = []) :
    walk ⟨s,i⟩ cp = ok (cp,none) := by
  have le : s.val.length ≤ i := by have len := congrArg List.length h; simp at len; omega
  have no : ¬ i < s.len.val := Nat.not_lt.mpr le
  rw [walk,check.unescape_loop0_loop0,loop.eq_1]
  simp only [check.unescape_loop0_loop0.body,core.slice.iter.IteratorSliceIter.next,no,↓reduceDIte,
    bind_ok,uncurry_apply_pair]

/-- A left shift per consumed digit, but a place-value sum in the
    statement. Any invalid byte returns the actual early error. -/
theorem accumulate (s : Slice U8) (xs : List U8) (i used : Nat) (cp : U32)
    (rest : s.val.drop i = xs) (fit : used + xs.length ≤ 6) (acc : cp.val < 16^used) :
    let run := walk ⟨s,i⟩ cp
    (∃ ds z, xs.map byte = ds.map ascii ∧ run = ok (z,none) ∧ z.val = cp.val * 16^ds.length + number ds) ∨
    (∃ z, run = ok (z,some invalid) ∧ ∀ ds : List Digit, xs.map byte ≠ ds.map ascii) := by
  induction xs generalizing i used cp with
  | nil => exact .inl ⟨[],cp,rfl,ended _ _ _ rest,by simp [number]⟩
  | cons b bs ih =>
    simp only [List.length_cons] at fit
    have range := Nat.pow_le_pow_right (show 0 < 16 by decide) (show used ≤ 5 by omega)
    rcases advance rest cp (by omega) with ⟨d,z,h,step,eq⟩ | ⟨stop,bad⟩
    · have nextAcc : z.val < 16^(used+1) := by rw [Nat.pow_succ,step]; have := d.isLt; omega
      rcases ih (i+1) (used+1) z (next rest).2 (by omega) nextAcc with
        ⟨ds,y,all,call,res⟩ | ⟨y,fail,no⟩
      · refine .inl ⟨d::ds,y,by rw [List.map_cons,List.map_cons,h,all],eq.trans call,?_⟩
        rw [res,step,List.length_cons,number,Nat.pow_succ]
        ring
      · refine .inr ⟨y,eq.trans fail,?_⟩
        rintro (_|⟨n,ns⟩) proof
        · contradiction
        exact no ns (List.cons.inj proof).2
    · refine .inr ⟨cp,stop,?_⟩
      rintro (_|⟨n,ns⟩) proof
      · contradiction
      exact bad n (List.cons.inj proof).1

theorem value (s : Slice U8) (size : s.val.length ≤ 6) :
    (∃ ds z, s.val.map byte = ds.map ascii ∧ walk ⟨s,0⟩ 0#u32 = ok (z,none) ∧ z.val = number ds) ∨
    (∃ z, walk ⟨s,0⟩ 0#u32 = ok (z,some invalid) ∧ ∀ ds : List Digit, s.val.map byte ≠ ds.map ascii) := by
  simpa only [show (0#u32).val = 0 from rfl,Nat.zero_mul,Nat.zero_add] using
    accumulate s s.val 0 0 0#u32 (by simp) (by omega) (by decide)
end B3sumVerify.Escape
