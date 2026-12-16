module
public import Api.Calls
@[expose] public section
open Aeneas Aeneas.Std
namespace actual_api

abbrev maxDegree : Usize := 32#usize
abbrev twiceMaxDegree : Usize := 64#usize
theorem maxDegree_le : maxDegree.val ≤ 128 := by decide
theorem twiceMaxDegree_eq : twiceMaxDegree.val = 2 * maxDegree.val := by decide

def width : Arch → Usize
  | .SSE41 => 4#usize
  | .AVX2 => 8#usize
  | .AVX512 => 32#usize

def turn (p : Arch) : platform.Sme2Turn := ⟨p⟩
def selector (p : Arch) := some p

-- The extracted Rust path repeats the module name. The actual subtree
-- and children methods are transparent on x86.
set_option linter.dupNamespace false in
abbrev chunk_root.chunk_root [m : Machine] (p : Arch) := m.one (some p)

end actual_api
