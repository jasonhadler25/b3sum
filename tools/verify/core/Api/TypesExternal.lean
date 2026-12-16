module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std
namespace actual_api

abbrev core.mem.maybe_uninit.MaybeUninit (T : Type u) := Option T

/-- Mutable iterator positions are in bytes of the original slice. -/
structure core.slice.iter.ChunksExactMut (T : Type) where
  buf : Slice T
  width : Nat
  offset : Nat

end actual_api
