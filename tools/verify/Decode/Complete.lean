import Decode.Token

/-! The outer loop always finishes on fitting inputs, with no successful
    prefix result on a later error. `Reads` makes no reference to a loop,
    an accumulator or an externally supplied decoder. -/
open Aeneas Aeneas.Std Result ControlFlow decode_api
namespace B3sumVerify.Escape

private theorem stop {s acc r} (step : read s acc = ok (done r)) : loopRun s acc = ok r := by
  unfold loopRun check.unescape_loop0;rw [loop.eq_1];simp only [step,bind_ok]

private theorem resume {s acc b next} (step : read s acc = ok (cont (b,next))) :
    loopRun s acc = loopRun b next := by
  unfold loopRun check.unescape_loop0;rw [loop.eq_1];simp only [step,bind_ok]

theorem accepts {s t : String} (good : Reads s t) (acc : String) (fit : Fits s) :
    loopRun s acc = ok (reply (acc ++ t)) := by
  induction good generalizing acc with
  | literal s free => exact stop (final s acc free)
  | @more a free code c escape s t _ ih =>
    have sub : Fits s := by unfold Fits at *;rw [String.utf8ByteSize_append] at fit;omega
    rw [String.append_assoc] at fit ⊢
    rw [resume (token escape _ _ _ free fit),ih _ sub]
    simp only [String.append_assoc]

/-- Strict decrease in remaining UTF-8 bytes. This is not an assumption
    of termination of the Rust iterator. -/
theorem progress (s acc : String) (fit : Fits s) :
    loopRun s acc = ok invalid ∨ ∃ t, Reads s t ∧ loopRun s acc = ok (reply (acc ++ t)) := by
  generalize n : s.utf8ByteSize = k
  induction k using Nat.strongRecOn generalizing s acc with
  | ind k ih =>
    rcases separate '\\' s with free | ⟨a,b,eq,plain⟩
    · exact .inr ⟨s,.literal s free,stop (final s acc free)⟩
    change s = a ++ "\\" ++ b at eq
    subst s
    rcases branch a b acc plain fit with bad | ⟨code,c,u,tok,more,go⟩
    · exact .inl (stop bad)
    subst b
    have lt : u.utf8ByteSize < k := by
      simp only [String.utf8ByteSize_append,show "\\".utf8ByteSize = 1 by rfl] at n;omega
    have small : Fits u := lt.le.trans (n ▸ fit)
    rw [resume go]
    rcases ih _ lt u (acc ++ a ++ String.ofList [c]) small rfl with stop' | ⟨t,ok',run⟩
    · exact .inl stop'
    refine .inr ⟨a ++ String.ofList [c] ++ t,?_,?_⟩
    · rw [← String.append_assoc (s₁ := a ++ "\\")];exact .more a plain tok ok'
    · rw [run];simp only [String.append_assoc]

theorem start (s : String) (fit : Fits s) : check.unescape s = loopRun s "" := by
  obtain ⟨n,size,_⟩ := len s fit
  simp only [check.unescape,size,alloc.string.String.with_capacity,bind_ok,loopRun]

theorem total (s : String) (fit : Fits s) :
    check.unescape s = ok invalid ∨ ∃ t, Reads s t ∧ check.unescape s = ok (reply t) := by
  rw [start s fit];simpa only [String.empty_append] using progress s "" fit

/-- Successful decoding consumes *all* the text. -/
theorem success (s t : String) (fit : Fits s) :
    check.unescape s = ok (.Ok t) ↔ Reads s t := by
  constructor
  · intro call
    rcases total s fit with h | ⟨u,read,r⟩
    · rw [call] at h;cases ok_injective h
    rw [call] at r
    cases ok_injective r;exact read
  · intro h
    rw [start s fit,accepts h "" fit,String.empty_append]

/-- There are no other failures in the model; this includes a dangling
    backslash, a bad digit in the middle or the *last* invalid token. -/
theorem failure (s : String) (fit : Fits s) :
    check.unescape s = ok invalid ↔ ¬ ∃ t, Reads s t := by
  constructor
  · rintro call ⟨t,h⟩
    rw [(success s t fit).mpr h] at call;cases ok_injective call
  · intro no
    rcases total s fit with h | ⟨u,read,_⟩
    · exact h
    exact False.elim (no ⟨u,read⟩)

private theorem narrow {code c} (tok : Token code c) :
    (String.ofList [c]).utf8ByteSize ≤ 1 + code.utf8ByteSize := by
  rw [← String.singleton_eq_ofList,String.utf8ByteSize_singleton]
  have max := c.utf8Size_le_four
  cases tok with
  | hex i j _ => rw [String.utf8ByteSize_append,length];exact max
  | unicode ds pos _ _ =>
    rw [String.utf8ByteSize_append,String.utf8ByteSize_append,length,
      show "u{".utf8ByteSize = 2 by rfl,show "}".utf8ByteSize = 1 by rfl];omega
  | _ => decide

/-- Output *length*, not a bound on allocation, capacity or peak memory. -/
theorem bounded {s t : String} (good : Reads s t) : t.utf8ByteSize ≤ s.utf8ByteSize := by
  induction good with
  | literal => exact Nat.le_refl _
  | more _ _ tok _ ih =>
    have one := narrow tok
    simp only [String.utf8ByteSize_append,show "\\".utf8ByteSize = 1 by rfl];omega
end B3sumVerify.Escape
