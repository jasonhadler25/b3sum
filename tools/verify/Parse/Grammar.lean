import Parse.Segments

/-! A grammar, not another parser. Each accepted input is *equal* to a
    record with the returned digest and name, including any escape marker
    and line ending. Conversely every such input returns that exact record. -/
open Aeneas Aeneas.Std Result parse_api
namespace B3sumVerify.Parse

def ending (cr lf : Bool) : String := (if cr then "\r" else "") ++ (if lf then "\n" else "")

def wire (marked bsd : Bool) (h : Digest) (s : String) : String :=
  lead marked ++ columns bsd (hexText h) s

def Form [Decoder] (line : String) (r : Entry) : Prop :=
  ∃ marked bsd s cr lf, names marked s r ∧ line = wire marked bsd r.expected_hash s ++ ending cr lf

private theorem undo (c : Char) (s : String) :
    ∃ removed : Bool, s = pop c s ++ if removed then String.ofList [c] else "" := by
  unfold pop
  cases h : [c].isPrefixOf? s.toList.reverse with
  | none => exact ⟨false,by simp⟩
  | some xs =>
    refine ⟨true, String.toList_injective ?_⟩
    have eq := congrArg List.reverse ((starts _ _ _).mp h)
    simpa only [List.reverse_reverse,List.reverse_append,List.reverse_singleton,↓reduceIte,
      Option.map_some,Option.getD_some,String.toList_append,String.toList_ofList] using eq

theorem endings (line : String) : ∃ cr lf, line = trim line ++ ending cr lf := by
  obtain ⟨lf,one⟩ := undo (Char.ofNat 10) line
  obtain ⟨cr,two⟩ := undo (Char.ofNat 13) (pop (Char.ofNat 10) line)
  refine ⟨cr,lf,?_⟩
  rw [two,String.append_assoc] at one
  exact one

private theorem no_pop (c : Char) (s : String) (clean : c ∉ s.toList) : pop c s = s := by
  unfold pop
  cases h : [c].isPrefixOf? s.toList.reverse with
  | none => rfl
  | some xs =>
    have no : c ∉ s.toList.reverse := by simpa using clean
    exact False.elim (no (by rw [(starts _ _ _).mp h]; simp))

private theorem pop_last (c : Char) (s : String) : pop c (s ++ String.ofList [c]) = s := by
  simp only [pop,String.toList_append,String.toList_ofList,List.reverse_append,List.reverse_singleton]
  rw [(starts _ _ _).mpr rfl,Option.map_some,List.reverse_reverse,String.ofList_toList,Option.getD_some]

private theorem no_end (marked bsd : Bool) (h : Digest) (s : String) (safe : printable s) :
    let t := wire marked bsd h s
    t ≠ "" ∧ '\r' ∉ t.toList ∧ '\n' ∉ t.toList := by
  have cr : '\r' ∉ s.toList := fun e => Bool.noConfusion (show true = false from safe.2 _ e)
  have lf : '\n' ∉ s.toList := fun e => Bool.noConfusion (show true = false from safe.2 _ e)
  have digits : hexText h ≠ "" := by
    intro eq; have n := width h; rw [eq] at n; contradiction
  obtain ⟨dc,dl⟩ := (reserved h).2.2.2
  cases marked <;> cases bsd <;>
    simp [wire,lead,columns,cr,lf,dc,dl,digits]

theorem delimited (s : String) (cr lf : Bool) (hc : '\r' ∉ s.toList) (hl : '\n' ∉ s.toList) :
    trim (s ++ ending cr lf) = s := by
  have a : pop (Char.ofNat 10) s = s := no_pop _ _ hl
  have b : pop (Char.ofNat 13) s = s := no_pop _ _ hc
  have c : pop (Char.ofNat 10) (s ++ "\r") = s ++ "\r" := no_pop _ _ (by
    rw [String.toList_append,List.mem_append]; exact not_or.mpr ⟨hl,by decide⟩)
  have x : ∀ t, pop (Char.ofNat 10) (t ++ "\n") = t := fun t => pop_last _ t
  have y : pop (Char.ofNat 13) (s ++ "\r") = s := pop_last _ s
  cases cr <;> cases lf <;> simp [ending,trim,a,b,c,x,y]
  change pop (Char.ofNat 13) (pop (Char.ofNat 10) (s ++ ("\r" ++ "\n"))) = s
  rw [← String.append_assoc,x,y]

/-- Necessity and sufficiency on valid UTF-8 input. Quantification over
    the decoder includes failure and non-return. `names` states exactly
    which reply is needed in the marked case and *only* in that case. -/
theorem grammar [d : Decoder] (line : String) (r : Entry) :
    check.parse_check_line line = ok (.Ok r) ↔ Form line r := by
  rw [selected]
  constructor
  · rintro ⟨_,h,s,f,bytes,valid⟩
    obtain ⟨cr,lf,endOfLine⟩ := endings line
    obtain ⟨bsd,body⟩ := segments _ _ _ f
    rw [← text,same] at bytes
    refine ⟨_,bsd,s,cr,lf,valid,?_⟩
    exact endOfLine.trans (congrArg (· ++ ending cr lf) (by rwa [bytes] at body))
  · rintro ⟨marked,bsd,s,cr,lf,valid,rfl⟩
    obtain ⟨ne,hc,hl⟩ := no_end marked bsd r.expected_hash s valid.1
    rw [delimited _ _ _ hc hl]
    refine ⟨ne,hexText r.expected_hash,s,recovered marked bsd _ s,text _,?_⟩
    have lead' := mark marked bsd r.expected_hash s
    dsimp only at lead'
    rw [wire,lead']
    cases marked <;> exact valid
end B3sumVerify.Parse
