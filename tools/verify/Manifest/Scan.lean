import Manifest.Funs
import Manifest.FlowCheck
import Checked

/-! A checkfile frame ends at the first LF byte, inclusive, not at a
    buffer boundary, CR, NUL or character count. Check both Rust callbacks
    on the actual arguments, including release arithmetic. -/
open Aeneas Aeneas.Std Result manifest_api Checked
namespace B3sumVerify.Line

abbrev Buffer := alloc.vec.Vec U8
abbrev Bytes := Slice U8
abbrev Reader := alloc.io.buf_read.BufRead
abbrev Err := manifest_api.core.io.error.Error
abbrev Answer := core.result.Result (Option (core.result.Result Str err.Error)) Err
abbrev State (R : Type) := R × Buffer × Bool
abbrev Done (R : Type) := Answer × R × Buffer × Bool
abbrev lf : U8 := 10#u8

theorem limit : check.MAX_CHECK_LINE_BYTES = ok 1048576#usize := by
  have amount : 1#usize <<< 20#i32 = ok 1048576#usize := by
    obtain ⟨n,call,v,_⟩ := succeeds (UScalar.ShiftLeft_IScalar_spec 1#usize 20#i32 _
      (by decide) (by rw [UScalarTy.Usize_numBits_eq]; rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide) rfl)
    rw [call]
    apply congrArg ok; apply UScalar.eq_of_val_eq
    rw [v,lit,lit,UScalar.size,UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  simp only [check.MAX_CHECK_LINE_BYTES,amount]

/-- The only permissible extents consumed on one offer. No assumption
    about the remaining bytes after the separator. -/
inductive Cut (s : Bytes) : Usize → Bool → Prop
  | full (no : lf ∉ s.val) : Cut s s.len false
  | first {k : Usize} {front rest : List U8} (no : lf ∉ front)
      (eq : s.val = front ++ lf :: rest) (len : k.val = front.length + 1) : Cut s k true

private theorem split_at_lf (xs : List U8) :
    lf ∉ xs ∨ ∃ front rest, lf ∉ front ∧ xs = front ++ lf :: rest := by
  induction xs with
  | nil => exact .inl (by simp)
  | cons x xs ih =>
    by_cases hit : lf = x
    · exact .inr ⟨[],xs,by simp,by rw [hit]; rfl⟩
    rcases ih with no | ⟨front,rest,no,eq⟩
    · exact .inl (by simp [no,hit])
    · exact .inr ⟨x::front,rest,by simp [no,hit],by rw [eq]; rfl⟩

theorem Cut.exists (s : Bytes) : ∃ k last, Cut s k last := by
  rcases split_at_lf s.val with no | ⟨front,rest,no,eq⟩
  · exact ⟨_,_,.full no⟩
  · have h : front.length + 1 < 2^UScalarTy.Usize.numBits := by
      have := s.len.hBounds
      rw [Slice.len_val,Slice.length,eq,List.length_append,List.length_cons] at this
      omega
    exact ⟨Usize.ofNatCore _ h,_,.first no eq rfl⟩

theorem Cut.bounds {s : Bytes} {k last} (cut : Cut s k last) :
    k.val ≤ s.val.length ∧ (0 < s.val.length → 0 < k.val) := by
  cases cut with
  | full => exact ⟨Nat.le_refl _,id⟩
  | first _ eq len => rw [len,eq,List.length_append,List.length_cons]; omega

variable {R : Type} (d : Reader R)

open manifest_api.check.read_check_line_bounded in
abbrev predicate := closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool d

open manifest_api.check.read_check_line_bounded in
abbrev increment := closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize d

open manifest_api.check.read_check_line_bounded in
theorem delimiter (b : U8) :
    closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut d () b = ok (decide (b = lf), ()) := by
  simp only [closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut,lf]

open manifest_api.check.read_check_line_bounded in
theorem successor (i n : Usize) (v : n.val = i.val + 1) :
    (increment d).call_once () i = ok n := by
  obtain ⟨k,add,h⟩ := add_usize_both i 1#usize (by
    rw [lit,← v,← UScalar.max_USize_eq,UScalar.max]; exact Nat.le_sub_one_of_lt n.hBounds)
  have e : k = n := UScalar.eq_of_val_eq (by rw [h,lit,v])
  subst k
  simp only [closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once,add]

private theorem clear_scan {xs : List U8} (no : lf ∉ xs) :
    locate (predicate d) xs () = ok none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at no
    simp only [locate,delimiter,bind_ok,Ne.symm no.1,ih no.2,Option.map]; rfl

private theorem first_scan {xs : List U8} (no : lf ∉ xs) (ys : List U8) :
    locate (predicate d) (xs ++ lf :: ys) () = ok (some xs.length) := by
  induction xs with
  | nil => simp only [List.nil_append,locate,delimiter,bind_ok,List.length_nil]; rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at no
    simp only [List.cons_append,locate,delimiter,bind_ok,Ne.symm no.1,ih no.2,Option.map,List.length_cons]; rfl

theorem scanned {s : Bytes} {n last} (cut : Cut s n last) :
    ∃ pos it, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      (predicate d) ⟨s,0⟩ () = ok (pos,it) ∧
      core.option.Option.map_or (increment d) pos s.len () = ok n ∧
      core.option.Option.is_some pos = last := by
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
  simp only [List.drop_zero]
  cases cut with
  | full no =>
    rw [clear_scan d no,bind_ok]
    exact ⟨_,_,rfl,rfl,rfl⟩
  | @first _ front rest no eq len =>
    have h : front.length < 2^UScalarTy.Usize.numBits := by have := n.hBounds; omega
    rw [eq,first_scan d no rest,bind_ok]
    simp only [h,↓reduceDIte]
    exact ⟨_,_,rfl,successor d _ _ len,rfl⟩

end B3sumVerify.Line
