import Manifest.Record

/-! Relate actual calls to a logical finite byte stream. A reader may
    buffer internally; the remaining *logical* bytes, not its file offset,
    determine what the next call sees. -/
open Aeneas Aeneas.Std Result manifest_api Checked
open manifest_api.check
namespace B3sumVerify.Line

/-- If LF is absent, idxOf returns the length; `take` then yields the
    entire stream including a final unterminated, nonempty record. -/
def frame (xs : List U8) := xs.take (xs.idxOf lf + 1)
def suffix (xs : List U8) := xs.drop (xs.idxOf lf + 1)

variable {R : Type}

/-- Standard buffered input laws, for calls that return. These constrain
    neither chunk boundaries nor when errors occur. In particular consume
    receives no preferred offset or information about the byte cap. -/
structure Faithful (d : Reader R) (unread : R → List U8) : Prop where
  empty : ∀ {r t s}, d.fill_buf r = ok (.Ok s,t) → s.val.length = 0 → unread r = [] ∧ unread t = []
  error : ∀ {r t e}, d.fill_buf r = ok (.Err e,t) → unread r = unread t
  consume : ∀ {r t u s n}, d.fill_buf r = ok (.Ok s,t) → d.consume t n = ok u →
    n.val ≤ s.val.length → unread r = s.val.take n.val ++ unread u

private theorem prepend {xs : List U8} (no : lf ∉ xs) (ys : List U8) :
    frame (xs ++ ys) = xs ++ frame ys ∧ suffix (xs ++ ys) = suffix ys := by
  unfold frame suffix
  rw [List.idxOf_append,ite_eq_right no,Nat.add_comm (ys.idxOf lf) xs.length,Nat.add_assoc,
    List.take_length_add_append,List.drop_length_add_append]
  exact ⟨rfl,rfl⟩

private theorem delimited {s : Bytes} {n} (cut : Cut s n true) :
    ∃ front, lf ∉ front ∧ s.val.take n.val = front ++ [lf] := by
  cases cut with
  | @first _ front rest no eq len =>
    exact ⟨front,no,by rw [eq,len,List.take_length_add_append]; rfl⟩

variable [svc : Services] {d : Reader R} {unread : R → List U8} {r t : R}

def Boundary (xs data tail : List U8) : Stop → Prop
  | .failure _ => lf ∉ data
  | .newline | .eof => data = frame xs ∧ tail = suffix xs

/-- No LF crossed on a fatal read. Otherwise the consumed data are the
    first frame and nothing is lost from the next one. -/
theorem History.account {ps why} (path : History d r t ps why) (law : Faithful d unread) :
    unread r = ps.flatten ++ unread t ∧ Boundary (unread r) ps.flatten (unread t) why := by
  induction path with
  | eof fill no =>
    obtain ⟨a,b⟩ := law.empty fill no
    rw [a,b]; exact ⟨rfl,rfl,rfl⟩
  | failure fill _ => exact ⟨law.error fill,by simp [Boundary]⟩
  | retry fill _ _ ih => rw [law.error fill]; exact ih
  | @next r t u s n z ps why fill _ cut take _ ih =>
    rw [law.consume fill take cut.bounds.1,List.flatten_cons]
    refine ⟨by rw [ih.1,List.append_assoc],?_⟩
    have no : lf ∉ s.val.take n.val := by
      cases cut with
      | full miss => exact fun h => miss (List.mem_of_mem_take h)
    obtain ⟨head,tail⟩ := prepend no (unread u)
    cases why with
    | failure => exact fun h => (List.mem_append.mp h).elim no ih.2
    | eof | newline =>
      have ⟨a,b⟩ := ih.2
      exact ⟨by rw [a,head],by rw [b,tail]⟩
  | @last r t u s n fill _ cut take =>
    obtain ⟨front,no,eq⟩ := delimited cut
    rw [law.consume fill take cut.bounds.1,eq,List.flatten_cons,List.flatten_nil,List.append_nil]
    rw [List.append_assoc,List.singleton_append]
    obtain ⟨head,tail⟩ := prepend no (lf :: unread u)
    refine ⟨rfl,?_,?_⟩
    · rw [head]; simp [frame]
    · rw [tail]; simp [suffix]

/-- Applies equally to a good record, an invalid UTF-8 error, an oversize
    error, and EOF. The retained prefix of an oversize line is *not* the
    input to the decision. -/
theorem record (law : Faithful d unread) (m : Usize) (initial out : Buffer) {value}
    (ret : read_check_line_bounded d r initial m = ok (.Ok value,out,t)) :
    core.result.Result.Ok value = bounded m (frame (unread r)) ∧ unread t = suffix (unread r) ∧
      out.val.length ≤ m.val ∧ ((frame (unread r)).length ≤ m.val → out.val = frame (unread r)) := by
  obtain ⟨ps,why,h,eq,answer⟩ := (Line.exact ..).mp ret
  obtain ⟨_,endpoints⟩ := h.account law
  obtain ⟨_,_,_,saved,fit,_⟩ := storage m.val ps
  have H : ps.flatten = frame (unread r) ∧ unread t = suffix (unread r) ∧
      core.result.Result.Ok value = bounded m ps.flatten := by
    cases why with
    | failure => cases answer
    | eof | newline => exact ⟨endpoints.1,endpoints.2,answer⟩
  rw [← H.1,eq]
  exact ⟨H.2.2,H.2.1,by rwa [saved],fun bound => whole bound⟩

/-- The caller gets validated bytes iff this first frame is nonempty,
    fits the inclusive byte cap, and encodes a sequence of Unicode scalar
    values. Includes all delimiters, even CR followed by LF. -/
theorem text (law : Faithful d unread) (m : Usize) (initial out : Buffer) {value}
    (ret : read_check_line_bounded d r initial m = ok (.Ok value,out,t)) (s : Str) :
    let xs := frame (unread r)
    value = some (.Ok s) ↔ xs.length ≤ m.val ∧ xs ≠ [] ∧ (encoded xs).IsValidUTF8 ∧
      (s : Slice U8).val = xs := by
  dsimp only
  rw [← accepted,← (record law m initial out ret).1]
  exact core.result.Result.Ok.injEq .. |>.symm.to_iff

private theorem not_retryable {ps e} (h : History d r t ps (.failure e)) : svc.kind e ≠ .Interrupted := by
  generalize hwhy : Stop.failure e = why at h
  induction h with
  | eof | last => cases hwhy
  | failure _ bad => cases hwhy; exact bad
  | retry _ _ _ ih | next _ _ _ _ _ ih => exact ih hwhy

/-- Failure while draining is still a read error. An observed failure
    cannot be a retryable interruption or a disguised line/EOF result. -/
theorem fatal (law : Faithful d unread) (m : Usize) (initial out : Buffer) {e}
    (ret : read_check_line_bounded d r initial m = ok (.Err e,out,t)) :
    ∃ parts, History d r t parts (.failure e) ∧ svc.kind e ≠ .Interrupted ∧
      unread r = parts.flatten ++ unread t ∧ lf ∉ parts.flatten ∧ out.val.length ≤ m.val := by
  obtain ⟨ps,why,h,eq,answer⟩ := (Line.exact ..).mp ret
  have same : why = .failure e := by
    cases why with
    | failure => cases answer; rfl
    | newline | eof =>
      simp only [Stop.answer,bounded] at answer
      split at answer
      · unfold decoded at answer; split at answer <;> try cases answer
        split at answer <;> cases answer
      · cases answer
  subst why
  obtain ⟨a,b⟩ := h.account law
  obtain ⟨_,_,_,saved,fit,_⟩ := storage m.val ps
  exact ⟨ps,h,not_retryable h,a,b,by rwa [eq,saved]⟩

end B3sumVerify.Line
