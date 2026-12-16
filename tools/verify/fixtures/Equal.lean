import Contract
import Api.Digest

/-! Exercise the extracted integer comparison against the empty-input
    C2SP vector. Compare its answers separately to the actual host CLI. -/
open Aeneas Aeneas.Std B3sumVerify

private def operand (xs : List UInt8) : IO CoreDigest.Operand := do
  if h : xs.length = 32 then
    return .from (xs.map u8of) (by rw [List.length_map,h]; rfl)
  throw (IO.userError "wrong digest length")

def main : IO Unit := do
  let reference := c2spDigest .Plain []
  let digest ← operand reference
  -- A difference in the same bit of two different 64-bit words must
  -- not cancel. Also exercise every individual bit and an exact match.
  let pairs := [[0,64], [0,128], [0,192], [64,128], [64,192], [128,192]]
  for faults in [[]] ++ (List.range 256).map (fun i => [i]) ++ pairs do
    let mut xs := reference
    for bit in faults do
      let byteIndex := bit / 8
      xs := xs.set byteIndex (xs[byteIndex]! ^^^ ((1 : UInt8) <<< UInt8.ofNat (bit % 8)))
    let expected ← operand xs
    let answer := CoreDigest.eq32 expected digest
    IO.println s!"[{xs.map UInt8.toNat},{answer}]"
