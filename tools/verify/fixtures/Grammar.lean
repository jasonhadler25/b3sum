import Parse.Grammar

/-! Exercise the wire language from `Parse.grammar`, not the parser as its
    own oracle. The Python side separately checks the columns and names. -/
open Aeneas Aeneas.Std B3sumVerify B3sumVerify.Parse

private def samples : List (Bool × String) := [
  (false, " leading  and trailing "), (false, "q) = r  (€"),
  (false, "plain\\path"), (false, "BLAKE3 (two) =  ok)"),
  (true, "line\\nbreak"), (true, "back\\\\slash"),
  (true, "tab\\tx\\x20end"), (true, "money\\u{20ac}")]

def main : IO Unit := do
  for ((marked, s), i) in samples.zipIdx do
    let input := if i % 2 = 0 then "" else "abc"
    let bytes := c2spDigest .Plain (input.toUTF8.data.toList.map u8of)
    let h : Digest := .from (bytes.map u8of) (by rw [List.length_map,c2spDigest_length]; rfl)
    for bsd in [false, true] do
      for cr in [false, true] do
        for lf in [false, true] do
          let line := wire marked bsd h s ++ ending cr lf
          IO.println s!"[{i},{bsd},{cr},{lf},{line.toUTF8.data.toList.map UInt8.toNat}]"
