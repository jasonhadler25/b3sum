import Api.Funs

/-! The two extracted integer reductions differ in grouping and result width.
    Each checks *all* 32 bytes. These are value claims under the load model,
    not a proof of data-independent timing or of native memory accesses. -/
open Aeneas Aeneas.Std Result
namespace CoreDigest

private theorem bound (xs : List U8) : le xs < 256 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have : x.val < 256 := x.hBounds
    rw [le,List.length_cons,Nat.pow_succ]; omega

private theorem inject (xs ys : List U8) (len : xs.length = ys.length) (h : le xs = le ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have hx : x.val < 256 := x.hBounds
      have hy : y.val < 256 := y.hBounds
      rw [le,le] at h
      rw [UScalar.eq_of_val_eq (show x.val = y.val by omega),ih ys (by simpa using len) (by omega)]

private theorem read (p : Operand) (i : Nat) (h : i+8 ≤ 32) :
    (load p i h).toNat = le ((p.val.drop i).take 8) := by
  have fit := bound ((p.val.drop i).take 8)
  rw [List.length_take,List.length_drop,p.property,show (32#usize).val = 32 by rfl,
    Nat.min_eq_left (by omega),show (256:Nat)^8 = 2^64 by decide] at fit
  rw [load,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]

private theorem same (p q : Operand) (i : Nat) (h : i+8 ≤ 32) (e : load p i h = load q i h) :
    (p.val.drop i).take 8 = (q.val.drop i).take 8 :=
  inject _ _ (by simp) ((read p i h).symm.trans ((congrArg BitVec.toNat e).trans (read q i h)))

private theorem parts (p : Operand) : p.val = (p.val.drop 0).take 8 ++ ((p.val.drop 8).take 8 ++
    ((p.val.drop 16).take 8 ++ (p.val.drop 24).take 8)) := by
  have step (i : Nat) : (p.val.drop i).take 8 ++ p.val.drop (i+8) = p.val.drop i := by
    rw [← List.drop_drop,List.take_append_drop]
  have last : (p.val.drop 24).take 8 = p.val.drop 24 := List.take_of_length_le (by simp)
  rw [last,step 16,step 8,step 0,List.drop_zero]

private theorem flag (b : Bool) :
    decide ((if b then 1#8 else 0#8) ≠ 0#8) = b ∧
    decide ((if b then 1#64 else 0#64) ≠ 0#64) = b := by cases b <;> decide

/-- The exact four independent equalities. A repeated difference in
    two lanes cannot cancel in the reduction. -/
theorem quarters (p q : Operand) : eq32 p q = true ↔
    load p 0 (by decide) = load q 0 (by decide) ∧ load p 8 (by decide) = load q 8 (by decide) ∧
    load p 16 (by decide) = load q 16 (by decide) ∧ load p 24 (by decide) = load q 24 (by decide) := by
  simp only [eq32,flag]
  simp only [decide_eq_true_eq,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,and_assoc]

theorem exact_block (p q : Operand) : eq32 p q = decide (p = q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [quarters,decide_eq_true_eq]
  constructor
  · rintro ⟨h0,h8,h16,h24⟩
    apply Std.Array.ext
    rw [parts p,parts q,same p q 0 _ h0,same p q 8 _ h8,same p q 16 _ h16,same p q 24 _ h24]
  · rintro rfl; simp

theorem bytes (x : actual_api.Hash) : actual_api.Hash.as_bytes x = ok x := rfl

theorem equal (x y : actual_api.Hash) :
    actual_api.Hash.Insts.CoreCmpPartialEqHash.eq x y = ok (decide (x = y)) := by
  rw [actual_api.Hash.Insts.CoreCmpPartialEqHash.eq,actual_api.ct.eq_32,exact_block]

theorem array (x : actual_api.Hash) (y : Operand) :
    actual_api.Hash.Insts.CoreCmpPartialEqArrayU832.eq x y = ok (decide (x = y)) := by
  rw [actual_api.Hash.Insts.CoreCmpPartialEqArrayU832.eq,actual_api.ct.eq_32,exact_block]

/-- In particular a matching prefix of the wrong length cannot pass. -/
theorem slice (x : actual_api.Hash) (y : Slice U8) :
    actual_api.Hash.Insts.CoreCmpPartialEqSliceU8.eq x y = ok (decide (x.val = y.val)) := by
  unfold actual_api.Hash.Insts.CoreCmpPartialEqSliceU8.eq actual_api.ct.eq_slice_32
    core.array.TryFromSharedArraySlice.try_from
  split
  · simp only [bind_ok,actual_api.ct.eq_32,exact_block]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h; rw [h,Std.Array.from_val]
    · intro h; apply Std.Array.ext; rw [Std.Array.from_val,h]
  · rename_i bad
    have ne : x.val ≠ y.val := by
      intro e; apply bad; apply UScalar.eq_of_val_eq; simp [← e]
    simp only [ne,decide_false,bind_ok]

end CoreDigest
