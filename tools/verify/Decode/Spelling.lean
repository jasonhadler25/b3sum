import Decode.Link

/-! A canonical *producer contract* from the checkfile rules. Use two
    lowercase hex digits for ASCII controls other than LF, CR and TAB, and
    four for the listed C1 and directional characters. This section does
    not assume the decoder does the inverse. Nor does it prove the Rust
    formatter, the OS path conversion, or any effect of printing. -/
open Aeneas Aeneas.Std Result
namespace B3sumVerify.Escape
open Parse

def unitDigit (n : Nat) : Digit := ⟨n%16,by omega⟩

def two (n : Nat) : List Digit := [unitDigit (n/16),unitDigit n]

def four (n : Nat) : List Digit := two (n/256) ++ two n

def spelling (c : Char) : String :=
  if c = '\\' then "\\"
  else if c = '\n' then "n"
  else if c = '\r' then "r"
  else if c = '\t' then "t"
  else if c.toNat ≤ 127 then "x" ++ digits (two c.toNat)
  else "u{" ++ digits (four c.toNat) ++ "}"

def quote (c : Char) : Bool := c == '\\' || obscures c

def render : List Char → String
  | [] => ""
  | c :: cs => (if quote c then "\\" ++ spelling c else String.ofList [c]) ++ render cs

def marker (s : String) := s.toList.any quote

def text (s : String) := render s.toList

def original (s : String) (h : Digest) : Entry :=
  ⟨if marker s then some ("\\" ++ text s) else none,s,h⟩

private theorem asciiToken (c : Char) (small : c.toNat ≤ 127) :
    Token ("x" ++ digits (two c.toNat)) c := by
  have val : 16*(unitDigit (c.toNat/16)).val + (unitDigit c.toNat).val = c.toNat := by
    unfold unitDigit;simp only;omega
  have tok := Token.hex (unitDigit (c.toNat/16)) (unitDigit c.toNat) (by rw [val];exact small)
  rw [val,Char.ofNat_toNat] at tok;exact tok

private theorem wideToken (c : Char) (small : c.toNat < 65536) :
    Token ("u{" ++ digits (four c.toNat) ++ "}") c := by
  have val : number (four c.toNat) = c.toNat := by
    simp only [four,two,List.cons_append,List.nil_append,number,List.length_cons,List.length_nil,unitDigit]
    omega
  have tok := Token.unicode (four c.toNat) (by simp [four,two]) (by simp [four,two])
    (by rw [val];exact c.valid)
  rw [val,Char.ofNat_toNat] at tok;exact tok

theorem character (c : Char) (flag : quote c = true) : Token (spelling c) c := by
  by_cases b : c = '\\'
  · subst c;exact Token.slash
  by_cases n : c = '\n'
  · subst c;exact Token.lf
  by_cases r : c = '\r'
  · subst c;exact Token.cr
  by_cases t : c = '\t'
  · subst c;exact Token.tab
  simp only [spelling,b,n,r,t,↓reduceIte]
  split
  · exact asciiToken c (by assumption)
  · apply wideToken
    simp only [quote,Bool.or_eq_true,beq_iff_eq,b,false_or,obscures,decide_eq_true_eq] at flag
    omega

private theorem prepend {s t : String} (read : Reads s t) (a : String) (plain : '\\' ∉ a.toList) :
    Reads (a ++ s) (a ++ t) := by
  cases read with
  | literal s h => exact .literal _ (by simp [plain,h])
  | @more b empty code c tok s t tail =>
    have step := Reads.more (a ++ b) (by simp [plain,empty]) tok tail
    simpa only [String.append_assoc] using step

/-- An output spelling decodes exactly once back to the source scalar
    sequence, even when a literal backslash is followed by a token letter. -/
theorem inverse (s : String) : Reads (text s) s := by
  suffices ∀ cs, Reads (render cs) (String.ofList cs) by simpa only [text,String.ofList_toList] using this s.toList
  intro cs
  induction cs with
  | nil => exact .literal _ (by decide)
  | cons c cs ih =>
    rw [render,show String.ofList (c :: cs) = String.ofList [c] ++ String.ofList cs by
      rw [← String.ofList_append];rfl]
    by_cases flag : quote c = true
    · rw [ite_eq_left flag]
      simpa only [String.empty_append] using Reads.more "" (by decide) (character c flag) ih
    · rw [ite_eq_right flag]
      exact prepend ih _ (by simp [quote] at flag; simp [Ne.symm flag.1])

/-- If there is no leading escape flag, *no* literal backslash occurs
    even in the first position. This is about canonical output only. -/
theorem plainOutput {s : String} (rawName : marker s = false) :
    text s = s ∧ '\\' ∉ s.toList := by
  suffices ∀ cs : List Char, cs.any quote = false → render cs = String.ofList cs ∧ '\\' ∉ cs by
    simpa only [text,String.ofList_toList] using this s.toList rawName
  intro cs
  induction cs with
  | nil => exact fun _ => ⟨rfl,by simp⟩
  | cons c cs ih =>
    simp only [List.any_cons,Bool.or_eq_false_iff]
    rintro ⟨h,k⟩
    have e : c ≠ '\\' := by simp [quote] at h;exact h.1
    obtain ⟨eq,no⟩ := ih k
    simp [render,h,eq,Ne.symm e,no]
end B3sumVerify.Escape
