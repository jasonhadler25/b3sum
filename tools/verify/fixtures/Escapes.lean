import Decode.Roundtrip

/- Use numbers for every byte in the transcript, including controls in
   the *input*. Never derive a filesystem path from this fixture. -/
open Aeneas Aeneas.Std B3sumVerify B3sumVerify.Escape

private def ranges : List Nat :=
  [1:33].toList ++ [92] ++ [126:161].toList ++ [0x61b:0x61e].toList ++ [0x200d:0x2011].toList ++
  [0x2029:0x2030].toList ++ [0x2065:0x206b].toList ++ [0x20ac,0xd7ff,0xe000,0x1f642,0x10fffd,0x10ffff]

private def names : List String :=
  (ranges.map fun cp => "c" ++ toString cp ++ "-" ++ String.ofList [Char.ofNat cp] ++ "z") ++
  ["  ", "a) = b  c", "\\", "\\n", "\\x1b", "\\u{06ab}", "BLAKE3 (\\\r\n) = ", "€\\x\t\n\r"]

private def digest (s : String) : Parse.Digest :=
  let ds := c2spDigest .Plain (s.toUTF8.data.toList.map u8of)
  .from (ds.map u8of) (by rw [List.length_map,c2spDigest_length];rfl)

def main : IO Unit := do
  let empty := digest ""
  let abc := digest "abc"
  for bsd in [false,true] do
    for (s,i) in names.zipIdx do
      let bytes := packet bsd s (if i % 2 = 0 then empty else abc)
      IO.println s!"[{bsd},{i},{marker s},{cost bsd s},{(raw s).map UInt8.toNat},{(raw (shownText s)).map UInt8.toNat},{bytes.map fun b => (byte b).toNat}]"
