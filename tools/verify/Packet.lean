import Contract

/-! Check the packet guard of `fill` before reasoning about any particular
    reader. A buffer smaller than the minimum has no packet guarantee. -/
open Aeneas Aeneas.Std Result b3sum_api Checked
namespace B3sumVerify.Packet

abbrev Err := core.io.error.Error
abbrev Read := alloc.io.read.Read
abbrev IORes (α : Type) := core.result.Result α Err
abbrev State (R : Type) := R × S U8 × Usize
abbrev Reply (R : Type) := IORes (Usize × Bool) × R × S U8

def floorSize (minimum capacity : Nat) : Nat := if minimum ≤ capacity then minimum else 0

def Room (low left : Nat) : Prop := 0 < left ∧ low ≤ left

/-- Exact writeback of the offered suffix. The reader can change *all*
    bytes of that suffix, even when returning an error or EOF. -/
theorem offer (b : S U8) (k : Usize) (fit : k.val ≤ b.val.length) :
    ∃ (s : S U8) (back : S U8 → S U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b ⟨k⟩ =
        ok (s,back) ∧ s.val = b.val.drop k.val ∧
      ∀ w : S U8, w.val.length = s.val.length → (back w).val = b.val.take k.val ++ w.val := by
  obtain ⟨⟨s,back⟩,run,slice,len,hb⟩ := succeeds
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨k⟩ b fit)
  refine ⟨s,back,?_,slice,?_⟩
  · rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst]; exact run
  · intro w hw
    have h : w.val.length = b.val.length - k.val := hw.trans len
    rw [hb, List.setSlice!]
    simp only [h,Nat.min_self,Nat.add_sub_of_le fit,List.drop_length,List.append_nil]
    rw [← h,List.take_length]

private theorem remaining (capacity k : Usize) (fit : k.val ≤ capacity.val) :
    ∃ n : Usize, (capacity - k = ok n ∧ Std.lift (Usize.wrapping_sub capacity k) = ok n) ∧
      n.val = capacity.val - k.val := by
  obtain ⟨n,⟨checked,wrapped⟩,v⟩ := sub_usize_both capacity k fit
  exact ⟨n,⟨checked,congrArg ok wrapped⟩,v⟩

variable [files : FileCalls] {R : Type} (d : Read R)

/-- Both a full buffer and an insufficient packet tail stop before a
    read. In particular neither stop means EOF. -/
theorem pause (minimum : Usize) (r : R) (b : S U8) (k : Usize)
    (no : ¬ Room (floorSize minimum.val b.val.length) (b.val.length - k.val)) :
    fill_loop.body d minimum r b k = ok (.done (.Ok (k,false),r,b)) := by
  by_cases ht : k < b.len
  · have lt : k.val < b.val.length := (UScalar.lt_equiv ..).mp ht
    obtain ⟨n,sub,v⟩ := remaining b.len k lt.le
    change n.val = b.val.length - k.val at v
    unfold Room floorSize at no
    have nz : k > 0#usize := (UScalar.lt_equiv ..).mpr (by rw [lit]; split at no <;> omega)
    have size : b.len ≥ minimum := (UScalar.le_equiv ..).mpr (by
      change minimum.val ≤ b.val.length; split at no <;> omega)
    have small : n < minimum := (UScalar.lt_equiv ..).mpr (by split at no <;> omega)
    simp only [fill_loop.body,ht,nz,size,sub,bind_ok,small,↓reduceIte]
  · simp only [fill_loop.body,ht,↓reduceIte]

/-- The next position on a nonempty read. We use the modular spelling
    of addition in this expression only; `request` needs a fitting count
    and `advance` proves the mathematical sum even for release. -/
def next (k n : Usize) := Usize.wrapping_add k n

omit files in
theorem advance (k n : Usize) (bound : k.val + n.val ≤ Usize.max) :
    (k + n = ok (next k n) ∧ Usize.wrapping_add k n = next k n) ∧
      (next k n).val = k.val + n.val := by
  obtain ⟨u,⟨e,w⟩,v⟩ := add_usize_both k n bound
  unfold next; rw [w]; exact ⟨⟨e,rfl⟩,v⟩

def react (k : Usize) (z : IORes Usize) (r : R) (b : S U8) : ControlFlow (State R) (Reply R) :=
  match z with
  | .Ok n => if n.val = 0 then .done (.Ok (k,true),r,b) else .cont (r,b,next k n)
  | .Err e => if files.kind e = .Interrupted then .cont (r,b,k) else .done (.Err e,r,b)

/-- One actual read, offered exactly the remaining capacity. This checks
    all three copies in the translation, including both checked and
    wrapping arithmetic. `count` is the ordinary `Read` bound. -/
theorem request (minimum : Usize) (r : R) (b : S U8) (k : Usize)
    (yes : Room (floorSize minimum.val b.val.length) (b.val.length - k.val))
    (s : S U8) (back : S U8 → S U8)
    (view : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b ⟨k⟩ =
      ok (s,back))
    (z : IORes Usize) (r' : R) (w : S U8) (call : d.read r s = ok (z,r',w))
    (count : ∀ n, z = .Ok n → k.val + n.val ≤ b.val.length) :
    fill_loop.body d minimum r b k = ok (react k z r' (back w)) := by
  have lt : k.val < b.val.length := by have := yes.1; omega
  have ht : k < b.len := (UScalar.lt_equiv ..).mpr lt
  obtain ⟨rem,sub,size⟩ := remaining b.len k lt.le
  have keep {α : Type} (stop go : α) :
      (if k > 0#usize then if b.len ≥ minimum then if rem < minimum then stop else go else go else go) = go := by
    by_cases h : b.len ≥ minimum
    · have le : minimum.val ≤ b.val.length := (UScalar.le_equiv ..).mp h
      have notSmall : ¬ rem < minimum := by
        rw [UScalar.lt_equiv,size]; simpa [floorSize,le] using yes.2
      simp [h,notSmall]
    · simp [h]
  simp only [fill_loop.body,ht,↓reduceIte,sub,bind_ok]
  rw [keep]
  cases z with
  | Ok n =>
    have add := (advance k n (Nat.le_trans (count n rfl) b.property)).1
    have eq : k + n = ok (next k n) ∧ Std.lift (Usize.wrapping_add k n) = ok (next k n) :=
      ⟨add.1,rfl⟩
    cases nv : n.val <;>
      simp only [view,bind_ok,uncurry_apply_pair,call,nv,react,Nat.succ_ne_zero,↓reduceIte,eq]
  | Err e =>
    simp only [view,bind_ok,uncurry_apply_pair,call,core.io.error.Error.kind,
      core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq,decide_eq_true_eq,react]
    split <;> rfl

end B3sumVerify.Packet
