import Decode.Unicode

/-! A token consumes one backslash and a bounded prefix. In particular an
    escaped backslash can never start a second token in the same iteration. -/
open Aeneas Aeneas.Std Result ControlFlow decode_api
namespace B3sumVerify.Escape

private theorem pair {i j k l : Digit} {s t : String} (eq : digits [i,j] ++ s = digits [k,l] ++ t) :
    i = k ∧ j = l ∧ s = t := by
  have h := congrArg raw eq
  simp only [append,encoded,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq] at h
  exact ⟨unique h.1,unique h.2.1,(Parse.same s t).mp h.2.2⟩

/-- Sufficiency, including complete consumption of the digits or closing
    brace. The remaining input is arbitrary, even malformed. -/
theorem token {code : String} {c : Char} (tok : Token code c) (a s acc : String)
    (free : '\\' ∉ a.toList) (fit : Fits (a ++ "\\" ++ (code ++ s))) :
    read (a ++ "\\" ++ (code ++ s)) acc = ok (cont (s,acc ++ a ++ String.ofList [c])) := by
  cases tok with
  | lf => exact short _ _ _ 'n' _ free (.inl ⟨rfl,rfl⟩) fit
  | cr => exact short _ _ _ 'r' _ free (.inr (.inl ⟨rfl,rfl⟩)) fit
  | tab => exact short _ _ _ 't' _ free (.inr (.inr (.inl ⟨rfl,rfl⟩))) fit
  | slash => exact short _ _ _ '\\' _ free (.inr (.inr (.inr ⟨rfl,rfl⟩))) fit
  | hex i j low =>
    rw [show "x" ++ digits [i,j] ++ s = "x" ++ (digits [i,j] ++ s) from String.append_assoc] at fit ⊢
    rcases hex a (digits [i,j] ++ s) acc free fit with ⟨k,l,t,eq,_,run⟩ | ⟨_,no⟩
    · obtain ⟨rfl,rfl,rfl⟩ := pair eq
      exact run
    · exact False.elim (Nat.not_lt.mpr low (no i j s rfl))
  | unicode ds one six valid =>
    have join : "u{" ++ digits ds ++ "}" ++ s = "u{" ++ (digits ds ++ "}" ++ s) := by
      rw [String.append_assoc,String.append_assoc,← String.append_assoc (s₁ := digits ds)]
    rw [join] at fit ⊢
    have head : ("u{" ++ (digits ds ++ "}" ++ s)).toList = 'u' :: '{' :: (digits ds ++ "}" ++ s).toList := by
      rw [String.toList_append];rfl
    rcases unicode a _ acc free fit _ head with ⟨es,t,eq,_,run⟩ | ⟨_,no⟩
    · obtain ⟨same,rfl⟩ := splitClose (noBrace ds) (noBrace es) ((String.append_right_inj _).mp eq)
      rwa [← digit_inj same] at run
    · exact False.elim (no ds s rfl ⟨one,six,valid⟩)

/-- Necessity and totality. After the first backslash we must either
    finish with this precise error or consume a legal token. -/
theorem branch (a b acc : String) (free : '\\' ∉ a.toList) (fit : Fits (a ++ "\\" ++ b)) :
    let step := read (a ++ "\\" ++ b) acc
    step = ok (done invalid) ∨ ∃ code c s, Token code c ∧ b = code ++ s ∧
      step = ok (cont (s,acc ++ a ++ String.ofList [c])) := by
  have known {code c s} (good : Token code c) (split : b = code ++ s) :
      ∃ u v t, Token u v ∧ b = u ++ t ∧ read (a ++ "\\" ++ b) acc = ok (cont (t,acc ++ a ++ String.ofList [v])) := by
    subst b
    exact ⟨_,_,_,good,rfl,token good _ _ _ free fit⟩
  cases head : b.toList with
  | nil =>
    have eq : b = "" := String.toList_injective head
    subst b;left;rw [String.append_empty] at fit ⊢;exact trailing _ _ free fit
  | cons c cs =>
    have chars : b = String.ofList [c] ++ String.ofList cs := by
      apply String.toList_injective;rw [String.toList_append,String.toList_ofList,String.toList_ofList,head];rfl
    by_cases lf : c = 'n'
    · subst c;exact .inr (known Token.lf (s := String.ofList cs) chars)
    by_cases cr : c = 'r'
    · subst c;exact .inr (known Token.cr (s := String.ofList cs) chars)
    by_cases tab : c = 't'
    · subst c;exact .inr (known Token.tab (s := String.ofList cs) chars)
    by_cases slash : c = '\\'
    · subst c;exact .inr (known Token.slash (s := String.ofList cs) chars)
    by_cases x : c = 'x'
    · subst c
      change b = "x" ++ String.ofList cs at chars
      rcases hex a (String.ofList cs) acc free (chars ▸ fit) with ⟨i,j,t,eq,low,run⟩ | ⟨bad,_⟩
      · refine .inr ⟨_,_,t,.hex i j low,?_,?_⟩
        · rw [chars,eq,String.append_assoc]
        · rw [chars];exact run
      · left;rw [chars];exact bad
    by_cases u : c = 'u'
    · subst c
      rcases unicode a b acc free fit cs head with ⟨ds,t,eq,good,run⟩ | ⟨bad,_⟩
      · refine .inr ⟨_,_,t,.unicode ds good.1 good.2.1 good.2.2,?_,run⟩
        simp only [eq,String.append_assoc]
      · exact .inl bad
    exact .inl (unknown _ _ _ _ _ free fit head ⟨lf,cr,tab,slash,x,u⟩)
end B3sumVerify.Escape
