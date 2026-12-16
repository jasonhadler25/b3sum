import Aeneas

/-! Small reusable total-execution rules for the Aeneas prelude operations. -/
open Aeneas Aeneas.Std Result
namespace Checked

theorem lit {t : UScalarTy} (n : Nat) h : (@UScalar.ofNat t n h).val = n := UScalar.ofNatCore_val_eq _

theorem succeeds {α : Type} {r : Result α} {p : α → Prop} (h : WP.spec r p) :
    ∃ a, r = .ok a ∧ p a := by
  cases r <;> simp_all only [WP.spec_div, WP.spec_vis, WP.spec_ok, Result.ok.injEq, exists_eq_left']

/- Release MIR uses wrapping arithmetic. The same proofs first establish
   exact, in-range results of checked arithmetic for both profiles. -/
theorem wrapShift (x : U64) (s : U32) (z : U64) (h : s.val < 64) (v : z.bv = x.bv <<< s.val) :
    U64.wrapping_shl x s = z := by
  apply UScalar.eq_of_val_eq
  change (U64.bv _).toNat = (U64.bv _).toNat
  rw [U64.wrapping_shl_bv_eq,Nat.mod_eq_of_lt h,v]
  rfl

theorem wrapSub {t} (x y z : UScalar t) (h : y.val ≤ x.val) (v : z.val = x.val - y.val) :
    UScalar.wrapping_sub x y = z := by
  apply UScalar.eq_of_val_eq
  have b : x.val < UScalar.size t := by rw [UScalar.size]; exact x.hBounds
  rw [UScalar.wrapping_sub_val_eq,v,
      show x.val + (UScalar.size t - y.val) = x.val - y.val + UScalar.size t by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem wrapMul (x y z : U64) (v : z.val = x.val*y.val) : U64.wrapping_mul x y = z := by
  apply UScalar.eq_of_val_eq
  rw [U64.wrapping_mul_val_eq,← v,UScalar.size,Nat.mod_eq_of_lt z.hBounds]

/-- Recover the preceding call of an actual successful bind. -/
theorem prior {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : Std.bind x f = ok y) : ∃ v, x = ok v ∧ f v = ok y := by
  cases x with
  | ret a => exact ⟨a,rfl,by rwa [bind_ok] at run⟩
  | vis e k => rw [bind_vis] at run; exact absurd run vis_not_ok
  | div => rw [bind_div] at run; exact absurd run div_not_ok

section
unseal Result
theorem admissible_ok {α : Type} (P : α → Prop) :
    Lean.Order.admissible (fun x : Result α => ∀ a, x = ok a → P a) := by
  intro c hc all a run
  exact all (ok a) (Data.Coinductive.ITree.csup_ret_mem hc run) a rfl
end
end Checked

namespace B3sumVerify

theorem wrapAdd {ty : UScalarTy} (a b c : UScalar ty) (h : c.val = a.val + b.val) :
    UScalar.wrapping_add a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_add_val_eq, ← h, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

theorem add_usize_both (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, (a + b = ok c ∧ Std.Usize.wrapping_add a b = c) ∧ c.val = a.val + b.val := by
  have h' : a.val + b.val ≤ UScalar.max .Usize := by
    rw [UScalar.max, UScalarTy.Usize_numBits_eq]
    rw [Usize.max, Usize.numBits] at h; exact h
  obtain ⟨c, hc_ok, hc_v⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) h')
  exact ⟨c, ⟨hc_ok, wrapAdd a b c hc_v⟩, hc_v⟩

theorem sub_usize_both (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c : Usize, (a - b = ok c ∧ Std.Usize.wrapping_sub a b = c) ∧ c.val = a.val - b.val := by
  obtain ⟨c, hc_ok, hc_v, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hc_ok, Checked.wrapSub a b c h hc_v⟩, hc_v⟩

/-- One checked append rule shared by the reader, writer and outboard. -/
theorem vec_extend_from_slice_u8 (v : alloc.vec.Vec U8) (s : Slice U8)
    (hfit : v.val.length + s.val.length ≤ UScalar.max .Usize) :
    ∃ v', alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok v' ∧
      v'.val = v.val ++ s.val := by
  rw [UScalar.max_USize_eq] at hfit
  have hle : v.length + s.length ≤ Usize.max := hfit
  obtain ⟨⟨l,h⟩,call,eq,_⟩ := Checked.succeeds (List.clone_spec (l := s.val)
    (clone := core.clone.CloneU8.clone) (by intro x _; rfl))
  change l = s.val at eq
  subst l
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left hle,call,Std.bind_tc_eq,bind_ok]
  exact ⟨_,rfl,alloc.vec.Vec.from_val _ _⟩

end B3sumVerify
