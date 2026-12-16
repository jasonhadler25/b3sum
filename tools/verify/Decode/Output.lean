import Decode.Spelling
open Aeneas Aeneas.Std Result
namespace B3sumVerify.Escape
open Parse

private theorem join {s t : String} (a : printable s) (b : printable t) : printable (s ++ t) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa only [String.toList_append,List.mem_append,not_or] using And.intro a.1.1 b.1.1
  · simpa only [String.toList_append,List.mem_append,not_or] using And.intro a.1.2 b.1.2
  · intro c h
    rw [String.toList_append,List.mem_append] at h
    exact h.elim (a.2 _) (b.2 _)

private theorem digitClear : ∀ n : Digit,
    printable (String.ofList [Char.ofNat (ascii n).toNat]) := by
  simp only [printable,valid,String.toList_ofList,List.mem_singleton,forall_eq]
  decide +kernel

private theorem clearCode {code c} (tok : Token code c) : printable code := by
  have alphabet (ds : List Digit) : printable (digits ds) := by
    induction ds with
    | nil => simp [digits,printable,valid]
    | cons d _ ih =>
      have add := join (digitClear d) ih
      rw [digits,← String.ofList_append] at add
      exact add
  cases tok with
  | hex i j _ => exact join (by change printable (String.ofList ['x']);simp [printable,valid];decide) (alphabet _)
  | unicode ds _ _ _ =>
    refine join (join ?_ (alphabet ds)) ?_
    · change printable (String.ofList ['u','{']);simp [printable,valid];decide
    · change printable (String.ofList ['}']);simp [printable,valid];decide
  | lf => change printable (String.ofList ['n']);simp [printable,valid];decide
  | cr => change printable (String.ofList ['r']);simp [printable,valid];decide
  | tab => change printable (String.ofList ['t']);simp [printable,valid];decide
  | slash => change printable (String.ofList ['\\']);simp [printable,valid];decide

/-- No NUL, replacement character, or listed terminal hazard on the wire.
    No claim about arbitrary glyphs or their appearance. -/
theorem clean (s : String) (good : valid s) : printable (text s) := by
  have skip := good.2
  unfold text
  generalize s.toList = cs at *
  clear good
  induction cs with
  | nil => simp [render,printable,valid]
  | cons c cs ih =>
    rw [List.mem_cons,not_or] at skip
    rw [render]
    apply join _ (ih skip.2)
    cases flag : quote c
    · simp only [quote,Bool.or_eq_false_iff] at flag
      have no : Char.ofNat 0 ≠ c := by intro h;subst c;exact Bool.noConfusion flag.2
      simpa only [Bool.false_eq_true,↓reduceIte,printable,valid,String.toList_ofList,List.mem_singleton,
        forall_eq] using And.intro (And.intro no skip.1) flag.2
    · exact join (clearCode Token.slash) (clearCode (character c flag))

theorem recovers (s : String) (fit : Fits (text s)) :
    decode_api.check.unescape (text s) = ok (.Ok s) := (success _ _ fit).mpr (inverse s)

def shownText (s : String) := Parse.lead (marker s) ++ text s

private theorem noMix {a : String} (b : String) (plain : marker a = false) : text a ≠ "\\" ++ b := by
  obtain ⟨h,free⟩ := plainOutput plain
  rw [h]
  rintro rfl
  apply free;rw [String.toList_append];exact List.mem_append_left _ (by decide)

/-- A display of a canonical output name identifies the original *text*.
    This need not hold for arbitrary human-edited spellings. -/
theorem distinct {a b : String} (fa : Fits (text a)) (fb : Fits (text b))
    (eq : shownText a = shownText b) : a = b := by
  have same : text a = text b := by
    unfold shownText Parse.lead at eq
    cases x : marker a <;> cases y : marker b <;> simp [x,y] at eq
    · exact eq
    · exact False.elim (noMix _ x eq)
    · exact False.elim (noMix _ y eq.symm)
    · exact eq
  have first := recovers a fa
  rw [same,recovers b fb] at first
  cases ok_injective first;rfl

theorem recordName (s : String) (h : Digest) (validPath : valid s) (ne : s ≠ "") :
    Name (marker s) (text s) (original s h) := by
  refine ⟨clean s validPath,validPath,ne,?_⟩
  cases m : marker s
  · exact ⟨(plainOutput m).1.symm,by simp [original,m]⟩
  · exact ⟨inverse s,by simp [original,m]⟩

def outputLine (bsd : Bool) (s : String) (h : Digest) := wire (marker s) bsd h (text s) ++ "\n"

theorem parseOutput (bsd : Bool) (s : String) (h : Digest) (good : valid s) (ne : s ≠ "")
    (fit : Fits (text s)) :
    @parse_api.check.parse_check_line linked (outputLine bsd s h) = ok (.Ok (original s h)) := by
  apply (@Parse.grammar linked _ _).mpr
  exact ⟨marker s,bsd,text s,false,true,(spelled _ _ _ fit).mpr (recordName s h good ne),rfl⟩
end B3sumVerify.Escape
