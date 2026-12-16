module
public import Manifest.Types
@[expose] public section
open Aeneas Aeneas.Std Result
namespace manifest_api

class Services where
  kind : core.io.error.Error → core.io.error.ErrorKind

deriving instance DecidableEq for core.io.error.ErrorKind

def core.io.error.Error.kind [svc : Services] (e : core.io.error.Error) := ok (svc.kind e)

def core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq
    (a b : core.io.error.ErrorKind) : Result Bool := ok (decide (a = b))

def alloc.vec.Vec.clear {T : Type _} (_A : Type _) (_v : alloc.vec.Vec T) : Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)

def core.option.Option.map_or {T U F : Type _} (d : core.ops.function.FnOnce F T U)
    (x : Option T) (fallback : U) (f : F) : Result U :=
  match x with
  | some t => d.call_once f t
  | none => ok fallback

/-- Model the missing `position` service by traversal, not by a preselected
    byte or offset. Run the caller's actual predicate on successive bytes. -/
def locate {T P : Type _} (d : core.ops.function.FnMut P T Bool) :
    List T → P → Result (Option Nat)
  | [], _ => ok none
  | x :: xs, p => do
    let (stop, p') ← d.call_mut p x
    if stop then ok (some 0) else
      let pos ← locate d xs p'
      ok (pos.map Nat.succ)

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
    {T P : Type _} (d : core.ops.function.FnMut P T Bool) (it : core.slice.iter.Iter T) (p : P) :
    Result (Option Usize × core.slice.iter.Iter T) := do
  let pos ← locate d (it.slice.val.drop it.i) p
  match pos with
  | none => ok (none, {it with i := it.slice.val.length})
  | some n =>
    if h : n < 2^UScalarTy.Usize.numBits then
      ok (some (Usize.ofNatCore n h), {it with i := it.i + n + 1})
    else fail .panic

def encoded (xs : List U8) : ByteArray := ⟨(xs.map fun x => UInt8.ofBitVec x.bv).toArray⟩

/-- Stdlib contract: decide UTF-8 on the whole slice and borrow those
    same bytes. Uses Lean's UTF-8 validator, not a second Rust decoder. -/
def core.str.converts.from_utf8 (s : Slice U8) :
    Result (core.result.Result Str core.str.error.Utf8Error) :=
  ok (if (encoded s.val).validateUTF8 then .Ok s else .Err ())

/- Only literal format strings occur in this slice. Preserve them across
   all three calls instead of erasing the arguments to Unit. -/
def toStr (s : String) := s
def core.fmt.Arguments.from_str (s : String) := ok s
def alloc.fmt.format (s : String) := ok s
def core.hint.must_use {T : Type _} (x : T) := ok x

end manifest_api
