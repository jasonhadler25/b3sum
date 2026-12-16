module
public import Pool.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace pool_api

/-- Observations at the acquire load and at pool initialization.
    No assumption on the pool width or the scheduling decision. -/
class Replies where
  width : Result Usize
  initializePool : Usize → Bool → Result Usize

abbrev actual_pool_threads [pool : Replies] := pool.width
abbrev init_pool_inner [pool : Replies] := pool.initializePool

end pool_api
