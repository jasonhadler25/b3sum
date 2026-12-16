import Layout

/-! Executable examples for comparing the *actual CLI* with the byte
    specification used by the proofs. Not a proof or an exported premise. -/
open Aeneas Aeneas.Std b3sum_api B3sumVerify

private def payload (n : Nat) : List U8 :=
  (List.range n).map fun i => u8of (UInt8.ofNat (i % 251))

private def modes : List blake3_servil_core.Mode :=
  [.Plain, .Keyed (.from (payload 32) (by simp [payload])), .DeriveKey "b3sum output example"]

private def formats : List args.OutputFormat :=
  [.Raw, .Text .DigestOnly, .Text .Gnu, .Text .Bsd]

def main : IO Unit := do
  for (n, len) in [(0,0),(0,32),(1,1),(63,31),(64,32),(65,17),(1023,32),(1024,23),(1025,32),(2049,32)] do
    let label : Layout.Name := if n % 2 = 0 then ⟨b3sum_api.toStr "sample",false⟩
      else ⟨b3sum_api.toStr "line\\nbreak\\\\file",true⟩
    for (mode, i) in modes.zipIdx do
      let digest := (c2spDigest mode (payload n)).take len
      for (fmt, j) in formats.zipIdx do
        let bytes := (Layout.record fmt label digest).map UInt8.toNat
        IO.println s!"[{n},{len},{i},{j},{bytes}]"
