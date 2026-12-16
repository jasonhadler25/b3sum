import Manifest.Scan

/-! One call and its writebacks. The bound is on the number of bytes
    retained, not on the allocator's reserved storage or reader buffering.
    The consume operation itself may fail or diverge. -/
open Aeneas Aeneas.Std Result manifest_api Checked
open manifest_api.check
namespace B3sumVerify.Line

variable {R : Type}

def over (m : Usize) (v : Buffer) (large : Bool) (n : Usize) : Bool :=
  large || decide (m.val < v.val.length + n.val)

def route (last : Bool) (v : Buffer) (large : Bool) (t : R) : ControlFlow (State R) (Done R) :=
  if last then .done (.Ok none,t,v,large) else .cont (t,v,large)

private theorem append (v : Buffer) (s : Bytes) (n : Usize)
    (bound : n.val ≤ s.val.length) (room : v.val.length + n.val ≤ Usize.max) :
    ∃ part u,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s ⟨n⟩ = ok part ∧
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v part = ok u ∧
      u.val = v.val ++ s.val.take n.val := by
  obtain ⟨p,view,eq,len⟩ := succeeds
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ s bound)
  have got : p.val = s.val.take n.val := by rw [eq]; simp [List.slice]
  obtain ⟨u,applied,stored⟩ := vec_extend_from_slice_u8 v p (by
    rw [UScalar.max_USize_eq,got,List.length_take,Nat.min_eq_left bound]; exact room)
  exact ⟨p,u,view,applied,by rw [stored,got]⟩

private theorem remaining (m : Usize) (v : Buffer) (fit : v.val.length ≤ m.val) :
    ∃ left : Usize,
      (m - v.len = ok left ∧ Std.lift (Usize.wrapping_sub m v.len) = ok left) ∧
      left.val = m.val - v.val.length := by
  obtain ⟨u,⟨sub,wrap⟩,h⟩ := sub_usize_both m v.len fit
  exact ⟨u,⟨sub,congrArg ok wrap⟩,h⟩

variable [svc : Services] {d : Reader R} {r t : R}

theorem empty (m : Usize) (v : Buffer) (large : Bool) {s : Bytes}
    (fill : d.fill_buf r = ok (.Ok s,t)) (no : s.val.length = 0) :
    read_check_line_bounded_loop.body d m r v large = ok (.done (.Ok none,t,v,large)) := by
  simp only [read_check_line_bounded_loop.body,fill,bind_ok,uncurry_apply_pair,core.slice.Slice.is_empty,
    Slice.length,no,decide_eq_true_eq,↓reduceIte]

theorem error (m : Usize) (v : Buffer) (large : Bool) {e : Err}
    (fill : d.fill_buf r = ok (.Err e,t)) :
    read_check_line_bounded_loop.body d m r v large =
      ok (if svc.kind e = .Interrupted then .cont (t,v,large) else .done (.Err e,t,v,large)) := by
  simp only [read_check_line_bounded_loop.body,fill,bind_ok,uncurry_apply_pair,
    manifest_api.core.io.error.Error.kind,core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq,
    decide_eq_true_eq,apply_ite ok]

/-- The reader gets exactly the cut count even after the limit is
    exceeded. Only a fitting prefix can be copied, including the final LF. -/
theorem request (m : Usize) (v : Buffer) (large : Bool) {s : Bytes} {n last}
    (fill : d.fill_buf r = ok (.Ok s,t)) (yes : 0 < s.val.length) (cut : Cut s n last)
    (fit : v.val.length ≤ m.val) :
    ∃ u : Buffer, u.val.length ≤ m.val ∧
      u.val = (if over m v large n then v.val else v.val ++ s.val.take n.val) ∧
      read_check_line_bounded_loop.body d m r v large =
        Std.bind (d.consume t n) (fun z => ok (route last u (over m v large n) z)) := by
  obtain ⟨pos,it,scan,count,finish⟩ := scanned d cut
  unfold predicate at scan
  unfold increment at count
  have nz := Nat.ne_of_gt yes
  simp only [read_check_line_bounded_loop.body,fill,bind_ok,core.slice.Slice.is_empty,Slice.length,
    decide_eq_true_eq,nz,↓reduceIte,core.slice.Slice.iter,scan,uncurry_apply_pair,count,finish]
  cases large
  · obtain ⟨left,sub,len⟩ := remaining m v fit
    simp only [Bool.false_eq_true,↓reduceIte,sub,bind_ok]
    by_cases small : m.val < v.val.length + n.val
    · have gt : n > left := (UScalar.lt_equiv ..).mpr (by omega)
      refine ⟨v,fit,?_,?_⟩ <;> simp only [over,small,gt,decide_true,Bool.false_or,↓reduceIte,route,apply_ite ok]
    · have le : ¬ n > left := by intro h; have := (UScalar.lt_equiv ..).mp h; omega
      have room : v.val.length + n.val ≤ m.val := Nat.le_of_not_lt small
      obtain ⟨part,u,view,add,bytes⟩ := append v s n cut.bounds.1 (by
        rw [← UScalar.max_USize_eq,UScalar.max]; exact room.trans (Nat.le_sub_one_of_lt m.hBounds))
      refine ⟨u,?_,?_,?_⟩
      · rw [bytes,List.length_append,List.length_take,Nat.min_eq_left cut.bounds.1]; exact room
      · simp only [over,small,decide_false,Bool.false_or,Bool.false_eq_true,↓reduceIte,bytes]
      · simp only [le,↓reduceIte,view,bind_ok,add,over,small,decide_false,Bool.false_or,route,apply_ite ok]
  · refine ⟨v,fit,?_,?_⟩ <;> simp only [over,Bool.true_or,↓reduceIte,route,apply_ite ok]

end B3sumVerify.Line
