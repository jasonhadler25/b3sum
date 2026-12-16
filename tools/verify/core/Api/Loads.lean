module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std
namespace CoreDigest

abbrev Operand := Std.Array U8 32#usize

def le : List U8 → Nat
  | [] => 0
  | b :: rest => b.val + 256 * le rest

/-- The inline integer templates read unaligned little-endian 64-bit
    words from each of two fixed-size operands. No address semantics. -/
def load (p : Operand) (i : Nat) (_fits : i + 8 ≤ 32) : BitVec 64 :=
  .ofNat 64 (le ((p.val.drop i).take 8))

end CoreDigest
