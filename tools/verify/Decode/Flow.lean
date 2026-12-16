/-! Expand either decoder loop to its next backedge, entry into the other
    loop, or return. An atom includes the operands, span and any nested
    unwind code. A branch compares both continuations even if one happens
    not to be reachable. The only transparent administrative operations
    are a fresh Bool for the character tests and a fresh Option carrying
    the *same owned value* across one break. No Rust/MIR semantics for an
    atom, library law, borrowing judgment or termination is proved here. -/
namespace DecodeFlow

inductive Edge
  | outer
  | inner
  | returned
  | invalid
  deriving DecidableEq

inductive Tree
  | leaf (atEnd : Edge)
  | work (id : Nat) (next : Tree)
  | select (id : Nat) (left right : Tree)
  | equal (localId key : Nat) (yes no : Tree)

def Tree.paths (e : Edge) : Tree → Nat
  | .leaf to => if to = e then 1 else 0
  | .work _ next => next.paths e
  | .select _ a b | .equal _ _ a b => a.paths e + b.paths e

/-- The source discriminant is a `Copy` of a single local scalar; the
    alternate syntax tests the same scalar at each position. -/
def Tree.table (src : Nat) (fallback : Tree) : List (Nat × Tree) → Tree
  | [] => fallback
  | (k,a) :: rest => .equal src k a (table src fallback rest)

def Tree.resolve (values : Nat → Nat) : Tree → Tree
  | .leaf e => .leaf e
  | .work k t => .work k (t.resolve values)
  | .select i a b => .select i (a.resolve values) (b.resolve values)
  | .equal i k a b => if values i = k then a.resolve values else b.resolve values

/-- Table normalization agrees with an ordered lookup at every input,
    not only a sample of the six literals and the fallback. -/
theorem lookup (src : Nat) (fallback : Tree) (xs : List (Nat × Tree)) (v : Nat → Nat) :
    (Tree.table src fallback xs).resolve v = ((xs.lookup (v src)).getD fallback).resolve v := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨k,t⟩ := p
    by_cases eq : v src = k
    · simp [List.lookup,Tree.table,Tree.resolve,eq]
    · have b : (v src == k) = false := beq_eq_false_iff_ne.mpr eq
      simp [List.lookup,Tree.table,Tree.resolve,eq,b,ih]

inductive Code
  | skip
  | seq (first next : Code)
  | work (ids : List Nat)
  | choose (id : Nat) (left right : Code)
  | switch (src : Nat) (keys : List Nat) (a b c d e f other : Code)
  | test (src key : Nat) (yes no : Code)
  | put (id : Nat) (ok : Bool)
  | pack (hasError : Bool)
  | unpack (finished failed : Code)
  | enter
  | again
  | resumeOuter
  | leave
  | ret

inductive Slot
  | empty
  | written (ok : Bool)
  | channel (hasError : Bool)

private def invalid := Tree.leaf .invalid

/-- No actions between a move into the channel and its immediate
    inspection after the break. A returned result must actually be set,
    exactly once. An exit carrying a digit error must restore that error. -/
def Code.expand (code : Code) (inner : Bool) (next leave : Slot → Tree) (slot : Slot) : Tree :=
  match code with
  | .skip => next slot
  | .seq a b => a.expand inner (b.expand inner next leave) leave slot
  | .leave => leave slot
  | .pack err => match slot, err with
    | .empty, false | .written false, true => next (.channel err)
    | _, _ => invalid
  | .unpack ok err => match slot with
    | .channel false => ok.expand inner next leave .empty
    | .channel true => err.expand inner next leave (.written false)
    | _ => invalid
  | .work ids => match slot with
    | .channel _ => invalid
    | _ => ids.foldr Tree.work (next slot)
  | .choose i a b => match slot with
    | .empty => .select i (a.expand inner next leave slot) (b.expand inner next leave slot)
    | _ => invalid
  | .switch i keys a b c d e f other => match slot, keys with
    | .empty, [p,q,r,s,t,u] => Tree.table i (other.expand inner next leave slot)
        [(p,a.expand inner next leave slot), (q,b.expand inner next leave slot),
         (r,c.expand inner next leave slot), (s,d.expand inner next leave slot),
         (t,e.expand inner next leave slot), (u,f.expand inner next leave slot)]
    | _, _ => invalid
  | .test i k a b => match slot with
    | .empty => .equal i k (a.expand inner next leave slot) (b.expand inner next leave slot)
    | _ => invalid
  | .put k ok => match slot with
    | .empty => .work k (next (.written ok))
    | _ => invalid
  | .enter => match inner,slot with
    | false,.empty => .leaf .inner
    | _,_ => invalid
  | .again => match slot with
    | .empty => .leaf (if inner then .inner else .outer)
    | _ => invalid
  | .resumeOuter => match inner,slot with
    | true,.empty => .leaf .outer
    | _,_ => invalid
  | .ret => match slot with
    | .written _ => .leaf .returned
    | _ => invalid

structure Program where
  outer : Code
  inner : Code
  postInner : Code
  postOuter : Code

def Program.round (p : Program) (inside : Bool) : Tree :=
  let bad := fun _ => invalid
  let finish := p.postOuter.expand false bad bad
  if inside then p.inner.expand true bad (p.postInner.expand false bad finish) .empty
  else p.outer.expand false bad finish .empty

def Tree.ends (t : Tree) (outer inner returns : Nat) : Prop :=
  t.paths .invalid = 0 ∧ t.paths .outer = outer ∧ t.paths .inner = inner ∧ t.paths .returned = returns

def Preserved (a b : Program) : Prop :=
  a.round false = b.round false ∧ a.round true = b.round true ∧
  (b.round false).ends 5 1 10 ∧ (b.round true).ends 1 1 2

end DecodeFlow
