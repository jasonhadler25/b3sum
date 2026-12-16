module
public import Api.Calls
@[expose] public section
open Aeneas Aeneas.Std
namespace actual_api

abbrev maxDegree : Usize := 128#usize
abbrev twiceMaxDegree : Usize := 256#usize
theorem maxDegree_le : maxDegree.val ≤ 128 := by decide
theorem twiceMaxDegree_eq : twiceMaxDegree.val = 2 * maxDegree.val := by decide

def width : Arch → Usize
  | .NEON => 16#usize
  | .SME2 => 128#usize

def turn (p : Arch) : platform.Sme2Turn := ⟨p,false⟩
def selector (_ : Arch) : Option Arch := none

def core.ops.range.Range.contains {I T : Type _} (_ : core.cmp.PartialOrd I I)
    (lo : core.cmp.PartialOrd I T) (hi : core.cmp.PartialOrd T I)
    (r : core.ops.range.Range I) (x : T) : Result Bool := do
  let b ← lo.le r.start x
  if b then hi.lt x r.«end» else .ok false

variable [m : Machine]
abbrev prefetch_cold := m.prefetch
abbrev hash_one_chunk_root := m.one none
abbrev tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.subtree := m.subtree
abbrev tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.children := m.children

end actual_api
