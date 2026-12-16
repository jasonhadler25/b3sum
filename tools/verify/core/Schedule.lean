import Pool.Funs
import Checked

/-! The b3sum serial threshold from the separate `use_pool_for` slice.
    No assumption about the current width, a default number of threads
    or even a successful pool initialization. -/
open Aeneas Aeneas.Std Result pool_api Checked
namespace Schedule

private theorem shifted (n bits : Nat) (x : Usize) (s : I32) (y : Usize)
    (a : x.val = n) (b : s.val = (bits : Int)) (c : y.val = n <<< bits) (lim : bits < 32) :
    x <<< s = ok y := by
  obtain ⟨z,run,v,_⟩ := succeeds (UScalar.ShiftLeft_IScalar_spec x s _
    (by omega) (by rw [UScalarTy.Usize_numBits_eq]; rcases System.Platform.numBits_eq with h|h <;> rw [h] <;> omega) rfl)
  rw [run]; apply congrArg ok; apply UScalar.eq_of_val_eq
  rw [v,a,IScalar.toNat,b,Int.toNat_natCast,← c,UScalar.size,Nat.mod_eq_of_lt y.hBounds]

theorem threshold : POOL_LEN = ok 524288#usize ∧ POOL_START_LEN = ok 4194304#usize := by
  rw [POOL_LEN,POOL_START_LEN]
  exact ⟨shifted 512 10 _ _ _ rfl rfl rfl (by decide),shifted 4 20 _ _ _ rfl rfl rfl (by decide)⟩

variable [pool : Replies]

/-- The zero-width case may initialize. Include the exact request and
    propagate all service failures, including when reading the width. -/
theorem decision (n : Usize) : use_pool_for n = (do
    let w ← pool.width
    if w.val = 0 then
      if 4194304 ≤ n.val then
        let threads ← pool.initializePool 1024#usize false
        ok (decide (1 < threads.val))
      else ok false
    else ok (decide (524288 ≤ n.val ∧ 1 < w.val))) := by
  simp only [use_pool_for,actual_pool_threads,threshold,bind_ok,try_init_parallel_pool,init_pool_inner,MAX_THREADS]
  congr 1; funext w
  by_cases zero : w.val = 0 <;> by_cases small : 524288 ≤ n.val <;>
    simp [bne_iff_ne,UScalar.eq_equiv,UScalar.le_equiv,UScalar.lt_equiv,zero,small]

theorem below (n w : Usize) (read : pool.width = ok w) (small : n.val < 524288) :
    use_pool_for n = ok false := by
  rw [decision,read,bind_ok]
  simp [show ¬ 4194304 ≤ n.val by omega,not_le.mpr small]

theorem one_worker (n : Usize) (read : pool.width = ok 1#usize) : use_pool_for n = ok false := by
  rw [decision,read,bind_ok]; simp

theorem local_choice (n w : Usize) (read : pool.width = ok w) (localOnly : n.val < 524288 ∨ w = 1#usize) :
    use_pool_for n = ok false := by
  rcases localOnly with short|rfl
  · exact below _ _ read short
  · exact one_worker _ read
end Schedule
