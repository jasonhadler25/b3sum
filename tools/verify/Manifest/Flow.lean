/-! Compare the complete decision trees of one iteration up to the next
    backedge OR return (including everything reached after breaking).
    A node ID denotes the entire serialized instruction or selector. No
    assumption that either arm is unreachable, or that an effect always
    succeeds. A call that stops early sees the same prefix on both sides.

    The two new tags are internal. The serializer checks the fresh local,
    Ok(None) construction, real Result variants and every use of the return
    place. It supplies separate trees, not a proof tactic. This is about
    control flow, not the semantics or memory safety of individual atoms. -/
namespace LineFlow

inductive Code where
  | skip
  | seq (a b : Code)
  | work (ids : List Nat)
  | choose (selector : Nat) (left right : Code)
  | put (id : Nat) (isOk : Bool)
  | mark
  | inspect (normal fatal : Code)
  | again
  | leave
  | ret

structure Program where
  inside : Code
  after : Code

inductive Tree where
  | act (id : Nat) (rest : Tree)
  | branch (selector : Nat) (left right : Tree)
  | repeatLoop
  | returned
  | invalid

def Tree.valid : Tree → Bool
  | .act _ xs => xs.valid
  | .branch _ a b => a.valid && b.valid
  | .repeatLoop | .returned => true
  | .invalid => false

inductive Tag where
  | empty
  | pending
  | written (isOk : Bool)

/-- Every original write is observable. A temporary normal marker can
    only be installed before a result is written, and must be replaced
    by a real Ok. In particular it cannot escape on a break or retry. -/
def Code.expand (code : Code) (next leave : Tag → Tree) (tag : Tag) : Tree :=
  match code with
  | .skip => next tag
  | .seq a b => a.expand (b.expand next leave) leave tag
  | .work ids => ids.foldr Tree.act (next tag)
  | .choose i a b => .branch i (a.expand next leave tag) (b.expand next leave tag)
  | .put i ok => match tag, ok with
    | .empty, _ | .pending, true => .act i (next (.written ok))
    | _, _ => .invalid
  | .mark => match tag with
    | .empty => next .pending
    | _ => .invalid
  | .inspect a b => match tag with
    | .pending => a.expand next leave tag
    | .written false => b.expand next leave tag
    | _ => .invalid
  | .again => match tag with
    | .empty => .repeatLoop
    | _ => .invalid
  | .leave => leave tag
  | .ret => match tag with
    | .written _ => .returned
    | _ => .invalid

def Program.round (p : Program) : Tree :=
  let bad := fun _ => Tree.invalid
  p.inside.expand bad (p.after.expand bad bad) .empty

end LineFlow
