import Manifest.Stream

/-! Sufficient conditions for termination and a concrete witness for all
    finite streams, not just the empty or single-fill case. -/
open Aeneas Aeneas.Std Result manifest_api Checked
open manifest_api.check
namespace B3sumVerify.Line

section
variable {R : Type} {d : Reader R} {unread : R → List U8}

/-- A sufficient progress condition. The exact-history and normal-return
    results do not need this stronger, interruption-free assumption. -/
def Ready (d : Reader R) : Prop := ∀ r, ∃ s t, d.fill_buf r = ok (.Ok s,t) ∧
  ∀ n, 0 < n.val → n.val ≤ s.val.length → ∃ u, d.consume t n = ok u

variable [svc : Services]

private theorem path (law : Faithful d unread) (ready : Ready d) (r : R) :
    ∃ t ps why, History d r t ps why ∧ (why = .newline ∨ why = .eof) := by
  generalize h : (unread r).length = k
  induction k using Nat.strongRecOn generalizing r with
  | ind k ih =>
    obtain ⟨s,t,fill,advance⟩ := ready r
    by_cases empty : s.val.length = 0
    · exact ⟨_,_,_,.eof fill empty,.inr rfl⟩
    have pos := Nat.pos_of_ne_zero empty
    obtain ⟨n,last,cut⟩ := Cut.exists s
    have next := cut.bounds.2 pos
    obtain ⟨u,take⟩ := advance n next cut.bounds.1
    cases last
    · rw [law.consume fill take cut.bounds.1,List.length_append,List.length_take,
        Nat.min_eq_left cut.bounds.1] at h
      obtain ⟨z,ps,why,more,endOfLine⟩ := ih (unread u).length (by omega) u rfl
      exact ⟨_,_,_,.next fill pos cut take more,endOfLine⟩
    · exact ⟨_,_,_,.last fill pos cut take,.inl rfl⟩

/-- On finite input and successful calls even a very long record must
    finish. No total count has to fit in a machine word. -/
theorem returns (law : Faithful d unread) (ready : Ready d) (r : R) (initial : Buffer) (m : Usize) :
    ∃ u t, read_check_line_bounded d r initial m = ok (bounded m (frame (unread r)),u,t) ∧
      unread t = suffix (unread r) ∧ u.val.length ≤ m.val := by
  obtain ⟨t,ps,why,h,normal⟩ := path law ready r
  obtain ⟨_,boundary⟩ := h.account law
  obtain ⟨u,run,stored⟩ := of_history h m initial
  obtain ⟨_,_,_,saved,fit,_⟩ := storage m.val ps
  rcases normal with rfl | rfl <;>
    exact ⟨u,t,by rw [← boundary.1]; exact run,boundary.2,by rwa [stored,saved]⟩

/-- Even with the same buffer and a fill spanning multiple records,
    rejecting an oversized first line does not eat any of the next. -/
theorem resumes (law : Faithful d unread) (ready : Ready d) (r : R) (initial : Buffer) (m : Usize)
    (front rest : List U8) (layout : unread r = front ++ lf :: rest)
    (first : lf ∉ front) (large : m.val < front.length + 1) :
    ∃ u t v z, read_check_line_bounded d r initial m = ok (tooLong,u,t) ∧
      u.val.length ≤ m.val ∧ unread t = rest ∧
      read_check_line_bounded d t u m = ok (bounded m (frame rest),v,z) ∧ unread z = suffix rest := by
  obtain ⟨u,t,a,atRest,fit⟩ := returns law ready r initial m
  have len : (frame (unread r)).length = front.length + 1 := by
    rw [layout,frame,List.idxOf_append,ite_eq_right first,List.idxOf_cons_self,Nat.zero_add,
      List.take_length_add_append,List.length_append]; rfl
  rw [layout,suffix,List.idxOf_append,ite_eq_right first,List.idxOf_cons_self,Nat.zero_add,
    List.drop_length_add_append,List.drop_succ_cons,List.drop_zero] at atRest
  obtain ⟨v,z,b,after,_⟩ := returns law ready t u m
  rw [bounded,dite_eq_right (show ¬(frame (unread r)).length ≤ m.val by omega)] at a
  rw [atRest] at b after
  exact ⟨_,_,_,_,a,fit,atRest,b,after⟩

/-- A reader of any fixed positive width, including one byte. -/
def chunks (width : Usize) : Reader (List U8) where
  readReadInst := {}
  fill_buf xs := ok (.Ok (.from (xs.take width.val) (by
    rw [List.length_take,← UScalar.max_USize_eq,UScalar.max]
    exact le_trans (Nat.min_le_left ..) (Nat.le_sub_one_of_lt width.hBounds))),xs)
  consume xs n := ok (xs.drop n.val)

omit svc in
theorem available (width : Usize) (pos : 0 < width.val) :
    Ready (chunks width) ∧ Faithful (chunks width) id := by
  refine ⟨fun xs => ⟨_,_,rfl,fun _ _ _ => ⟨_,rfl⟩⟩,?_,?_,?_⟩
  · intro xs t s fill empty
    cases ok_injective fill
    rw [Slice.from_val,List.length_take] at empty
    have nil : xs = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨nil,nil⟩
  · intro _ _ _ h; cases ok_injective h
  · intro xs t u s n fill take bound
    cases ok_injective fill
    cases ok_injective take
    simp only [Slice.from_val,List.length_take] at bound
    simp only [id_eq,Slice.from_val,List.take_take,Nat.min_eq_left (show n.val ≤ width.val by omega),
      List.take_append_drop]

theorem arbitrary_chunks (xs : List U8) (initial : Buffer) (m width : Usize) (pos : 0 < width.val) :
    ∃ out, read_check_line_bounded (chunks width) xs initial m = ok (bounded m (frame xs),out,suffix xs) ∧
      out.val.length ≤ m.val := by
  obtain ⟨ready,law⟩ := available width pos
  obtain ⟨u,t,run,same,fit⟩ := returns law ready xs initial m
  exact ⟨u,same ▸ run,fit⟩

end

/-- Explicit composition of the two extracted roots. Does not assume
    that a higher-level batch caller used this limit. -/
def standard [Services] {R : Type} (d : Reader R) (r : R) (initial : Buffer) := do
  let cap ← check.MAX_CHECK_LINE_BYTES
  read_check_line_bounded d r initial cap

private theorem absent (m : Usize) (xs : List U8) :
    bounded m xs = .Ok none ↔ xs = [] := by
  unfold bounded
  split
  · simp only [decoded,Slice.from_val]
    by_cases emp : xs = []
    · simp [emp]
    · simp only [emp,↓reduceIte]; split <;> simp [invalid]
  · rename_i over
    have ne : xs ≠ [] := by intro eq; rw [eq] at over; exact over (Nat.zero_le _)
    simp [tooLong,ne]

/-- User-visible rule at the actual default limit. Empty input is not
    the same thing as a bare newline, an overlong line or invalid text. -/
theorem at_limit [Services] {R : Type} {d : Reader R} {unread : R → List U8} (law : Faithful d unread)
    (r t : R) (initial out : Buffer) {value} (run : standard d r initial = ok (.Ok value,out,t)) :
    let xs := frame (unread r)
    unread t = suffix (unread r) ∧ out.val.length ≤ 1048576 ∧
      (value = none ↔ unread r = []) ∧
      (1048576 < xs.length → core.result.Result.Ok value = tooLong) ∧
      (xs.length ≤ 1048576 → out.val = xs) ∧
      (xs.length ≤ 1048576 → xs ≠ [] → ¬(encoded xs).IsValidUTF8 → core.result.Result.Ok value = invalid) ∧
      (∀ s : Str, value = some (.Ok s) ↔ xs.length ≤ 1048576 ∧ xs ≠ [] ∧
        (encoded xs).IsValidUTF8 ∧ (s : Slice U8).val = xs) := by
  simp only [standard,limit,Std.bind_tc_eq,bind_ok] at run
  obtain ⟨answer,tail,bound,kept⟩ := record law _ _ _ run
  simp only [lit] at bound kept
  refine ⟨tail,bound,?_,?_,kept,?_,fun s => ?_⟩
  · have eof := absent 1048576#usize (frame (unread r))
    rw [← answer] at eof
    simpa [frame] using eof
  · intro long
    rw [answer,bounded,dite_eq_right (by rw [lit]; exact Nat.not_le_of_lt long)]
  · intro fits ne bad
    rw [answer,bounded,dite_eq_left (by rw [lit]; exact fits),decoded,Slice.from_val,
      ite_eq_right ne,ite_eq_right bad]
  · simpa only [lit] using text law _ _ _ run s

end B3sumVerify.Line
