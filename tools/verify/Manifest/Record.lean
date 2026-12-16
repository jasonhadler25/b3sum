import Manifest.Replay

/-! The independent record rule. Classify *all consumed bytes*, not the
    vector left on return. Check the cap before UTF-8; no CR/LF stripping
    here. A terminal I/O error wins even if the line is already too long. -/
open Aeneas Aeneas.Std Result manifest_api Checked
open manifest_api.check
namespace B3sumVerify.Line

def tooLong : Answer := .Ok (some (.Err (.Msg "Check line exceeds maximum length")))
def invalid : Answer := .Ok (some (.Err (.Msg "Invalid UTF-8 in check line")))

def decoded (s : Bytes) : Answer :=
  if s.val = [] then .Ok none
  else if (encoded s.val).IsValidUTF8 then .Ok (some (.Ok s)) else invalid

def bounded (m : Usize) (data : List U8) : Answer :=
  if h : data.length ≤ m.val then
    decoded (.from data (by
      rw [← UScalar.max_USize_eq,UScalar.max]; exact h.trans (Nat.le_sub_one_of_lt m.hBounds)))
  else tooLong

def Stop.answer (m : Usize) (data : List U8) : Stop → Answer
  | .failure e => .Err e
  | .newline | .eof => bounded m data

theorem accepted (s : Str) (m : Usize) (data : List U8) :
    bounded m data = .Ok (some (.Ok s)) ↔
    data.length ≤ m.val ∧ data ≠ [] ∧ (encoded data).IsValidUTF8 ∧ (s : Slice U8).val = data := by
  unfold bounded
  split
  · rename_i fits
    simp only [decoded,Slice.from_val]
    split
    · rename_i emp; simp [emp]
    · rename_i ne
      split
      · rename_i valid
        constructor
        · intro h; cases h; exact ⟨fits,ne,valid,Slice.from_val _ _⟩
        · rintro ⟨_,_,_,h⟩
          apply congrArg core.result.Result.Ok; apply congrArg some; apply congrArg core.result.Result.Ok
          apply Slice.ext; rw [Slice.from_val,h]
      · rename_i bad; simp [invalid,bad]
  · rename_i long; simp [tooLong,long]

variable [svc : Services] {R : Type} {d : Reader R} {r t : R} {m : Usize}

private theorem finish (initial u : Buffer) (large : Bool)
    (run : read_check_line_bounded_loop d r (alloc.vec.Vec.new U8) m false = ok (.Ok none,t,u,large)) :
    read_check_line_bounded d r initial m = ok ((if large then tooLong else decoded u.deref),u,t) := by
  simp only [read_check_line_bounded,alloc.vec.Vec.clear,bind_ok,run,uncurry_apply_pair]
  cases large
  · have eq : u.deref.val = u.val := Slice.from_val _ _
    simp only [Bool.false_eq_true,↓reduceIte,decoded,eq,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,
      bind_ok,decide_eq_true_eq,List.length_eq_zero_iff]
    by_cases emp : u.val = []
    · simp only [emp,↓reduceIte]
    simp only [emp,↓reduceIte,core.str.converts.from_utf8,bind_ok,eq,ByteArray.validateUTF8_eq_true_iff]
    by_cases valid : (encoded u.val).IsValidUTF8
    · simp only [valid,↓reduceIte]
    · simp only [valid,↓reduceIte,manifest_api.core.fmt.Arguments.from_str,manifest_api.toStr,
        alloc.fmt.format,core.hint.must_use,bind_ok,invalid]
  · simp only [↓reduceIte,manifest_api.core.fmt.Arguments.from_str,manifest_api.toStr,alloc.fmt.format,
      core.hint.must_use,bind_ok,tooLong]

omit svc in
private theorem classify (u : Buffer) {ps : Parts} (stored : u.val = keep m.val ps) :
    (if decide (m.val < ps.flatten.length) then tooLong else decoded u.deref) = bounded m ps.flatten := by
  simp only [bounded,decide_eq_true_eq]
  by_cases fits : ps.flatten.length ≤ m.val
  · have eq : u.deref.val = ps.flatten := (Slice.from_val _ _).trans (stored.trans (whole fits))
    rw [ite_eq_right (Nat.not_lt.mpr fits),dite_eq_left fits]
    apply congrArg decoded; apply Slice.ext; rw [Slice.from_val,eq]
  · rw [ite_eq_left (Nat.lt_of_not_le fits),dite_eq_right fits]

/-- Existence for any finite history, without a service totality premise.
    No dependency on the *previous* contents of the reusable buffer. -/
theorem of_history {parts why} (path : History d r t parts why) (m : Usize) (initial : Buffer) :
    ∃ u : Buffer, read_check_line_bounded d r initial m = ok (why.answer m parts.flatten,u,t) ∧
      u.val = keep m.val parts := by
  obtain ⟨u,run,stored⟩ := replay path m (alloc.vec.Vec.new U8) false (Nat.zero_le _)
  simp only [saved,spilled,alloc.vec.Vec.new,alloc.vec.Vec.from_val,List.length_nil,Nat.zero_add,
    Nat.sub_zero,Bool.false_or,Bool.false_eq_true,↓reduceIte,List.nil_append] at run stored
  refine ⟨u,?_,stored⟩
  cases why with
  | eof | newline =>
    have h := finish initial _ _ run
    rw [classify u stored] at h; exact h
  | failure e =>
    simp only [read_check_line_bounded,alloc.vec.Vec.clear,bind_ok,run,uncurry_apply_pair,
      Stop.answer,Stop.signal]

/-- A return, including an error, is equivalent to precisely such calls,
    line decision, post-buffer and reader. No infinite history is assumed
    to terminate. No premise on reader truthfulness is needed here. -/
theorem exact (d : Reader R) (m : Usize) (r t : R) (initial out : Buffer) (z : Answer) :
    read_check_line_bounded d r initial m = ok (z,out,t) ↔
    ∃ parts why, History d r t parts why ∧ out.val = keep m.val parts ∧ z = why.answer m parts.flatten := by
  constructor
  · intro ret
    have called := ret
    rw [read_check_line_bounded,alloc.vec.Vec.clear,bind_ok] at called
    obtain ⟨a,run,_⟩ := prior called
    obtain ⟨parts,why,path⟩ := history m r _ _ a (Nat.zero_le _) run
    obtain ⟨u,eq,stored⟩ := of_history path m initial
    rw [ret] at eq
    obtain ⟨hz,hout,ht⟩ := Prod.mk.inj (ok_injective eq) |>.imp_right Prod.mk.inj
    exact ⟨parts,why,ht.symm ▸ path,hout.symm ▸ stored,hz⟩
  · rintro ⟨parts,why,path,val,rfl⟩
    obtain ⟨u,eq,stored⟩ := of_history path m initial
    have same : u = out := alloc.vec.Vec.ext _ _ (stored.trans val.symm)
    rwa [same] at eq

end B3sumVerify.Line
