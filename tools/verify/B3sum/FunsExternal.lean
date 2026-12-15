module
public import Aeneas
public import B3sum.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
open b3sum_api

/-! Stdlib models and the `B3sumRuntime` boundary class for `b3sum` verification.
    Every `blake3-servil` call and OS/stdout I/O call is parameterized through
    `B3sumRuntime` so no implementation assumption is hidden as an axiom. -/

/-- All external `blake3-servil` and OS/I/O boundary operations called by `b3sum`. -/
class B3sumRuntime where
  -- `blake3-servil` / `blake3-servil-core` library boundary (governed by `Blake3Contract` -> C2SP `Blake3.lean`):
  b3_hash_with : blake3_servil_core.Mode → Slice U8 → Result blake3_servil_core.Hash
  b3_hasher_new : blake3_servil_core.Mode → Option U64 → Result blake3_servil.wrappers.Hasher
  b3_hasher_update : blake3_servil.wrappers.Hasher → Slice U8 →
    Result (blake3_servil.wrappers.Hasher × (blake3_servil.wrappers.Hasher → blake3_servil.wrappers.Hasher))
  b3_hasher_update_mt : blake3_servil.wrappers.Hasher → Slice U8 →
    Result (blake3_servil.wrappers.Hasher × (blake3_servil.wrappers.Hasher → blake3_servil.wrappers.Hasher))
  b3_hasher_finalize : blake3_servil.wrappers.Hasher → Result blake3_servil_core.Hash
  b3_reader_fill : blake3_servil.wrappers.OutputReader → Slice U8 →
    Result (blake3_servil.wrappers.OutputReader × Slice U8)
  b3_hash_as_bytes : blake3_servil_core.Hash → Result (Std.Array U8 32#usize)
  b3_hash_eq : blake3_servil_core.Hash → blake3_servil_core.Hash → Result Bool
  -- `blake3_servil_core::throughput` Merkle-tree boundary (used by `src/outboard.rs`):
  b3_cv_as_bytes : blake3_servil_core.throughput.Cv → Result (Std.Array U8 32#usize)
  b3_last_cv_as_bytes : blake3_servil_core.throughput.LastCv → Result (Std.Array U8 32#usize)
  b3_tree_parent_cvs : blake3_servil_core.throughput.TreeHasher →
    Slice blake3_servil_core.throughput.Cv → Slice blake3_servil_core.throughput.Cv →
    Result (Slice blake3_servil_core.throughput.Cv)
  b3_tree_last_parent_cv : blake3_servil_core.throughput.TreeHasher →
    blake3_servil_core.throughput.Cv → blake3_servil_core.throughput.LastCv →
    Result blake3_servil_core.throughput.LastCv
  b3_tree_root_hash : blake3_servil_core.throughput.TreeHasher →
    blake3_servil_core.throughput.Cv → blake3_servil_core.throughput.LastCv → U64 →
    Result blake3_servil_core.Hash
  -- `b3sum` local runtime / OS / stdout boundary:
  use_pool_for : Usize → Result Bool
  write_all_stdout : Slice U8 → Result (Usize × core.result.Result Unit core.io.error.Error)
  check_poison : output.OutBuf → Result (core.result.Result Unit core.io.error.Error)
  escape_terminal_text : Str → Bool → Result (alloc.borrow.Cow Str String)
  encode_hex_stack : Slice U8 → Slice U8 → Result (Slice U8)
  write_formatted_line :
    ∀ {T0 : Type _}, core.ops.function.FnOnce T0 output.OutBuf (core.result.Result Unit err.Error) →
      std.path.Path → args.TextFormat → output.OutBuf → T0 →
      Result (core.result.Result Unit err.Error × output.OutBuf)
  format_args : core.fmt.Arguments → Result String

namespace b3sum_api

/-! ### Standard-library models -/

def U32.Insts.CoreConvertFromChar.from (c : Char) : Result U32 :=
  ok ⟨BitVec.ofNat 32 c.val.toNat⟩

def P.Insts.CoreOpsFunctionFnOnceTupleTU.call_once
    {T : Type _} {U : Type _} (_FromInst : core.convert.From U T)
    (f : T → Result U) (x : T) : Result U :=
  f x

def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : U64) :
    Result (core.result.Result Usize core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize x

def Shared0T.Insts.CoreFmtDisplay.fmt {T : Type _}
    (_DisplayInst : core.fmt.Display T) (_ : T) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (.Ok (), f)

def Str.Insts.CoreFmtDisplay.fmt (_ : Str) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (.Ok (), f)

def core.hint.must_use {T : Type _} (x : T) : Result T := ok x

def core.iter.traits.iterator.Iterator.map.default
    {Self : Type _} {B : Type _} {F : Type _} {Clause0_Item : Type _}
    (_IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
    (_FnMutInst : core.ops.function.FnMut F Clause0_Item B)
    (iter : Self) (f : F) : Result (core.iter.adapters.map.Map Self F) :=
  ok ⟨iter, f⟩

def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
    {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _}
    (itInst : core.iter.traits.iterator.Iterator I Clause0_Item)
    (fnInst : core.ops.function.FnMut F Clause0_Item B)
    (m : core.iter.adapters.map.Map I F) :
    Result (Option B × core.iter.adapters.map.Map I F) := do
  let (o, iter') ← itInst.next m.iter
  match o with
  | none => ok (none, ⟨iter', m.f⟩)
  | some x =>
    let (y, f') ← fnInst.call_mut m.f x
    ok (some y, ⟨iter', f'⟩)

def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
    (_ : core.num.error.TryFromIntError) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (.Ok (), f)

def core.ops.range.RangeInclusive.contains
    {Idx : Type _} {U : Type _}
    (_inst0 : core.cmp.PartialOrd Idx Idx)
    (inst1 : core.cmp.PartialOrd Idx U)
    (inst2 : core.cmp.PartialOrd U Idx)
    (r : core.ops.range.RangeInclusive Idx) (item : U) : Result Bool := do
  if r.exhausted then ok false
  else
    let lo ← inst1.le r.start item
    let hi ← inst2.le item r.«end»
    ok (lo && hi)

def core.option.Option.unwrap_or_else
    {T : Type _} {F : Type _}
    (fnInst : core.ops.function.FnOnce F Unit T)
    (o : Option T) (f : F) : Result T :=
  match o with
  | some x => ok x
  | none => fnInst.call_once f ()

def core.option.Option.as_deref
    {T : Type _} {Target : Type _}
    (derefInst : core.ops.deref.Deref T Target)
    (o : Option T) : Result (Option Target) :=
  match o with
  | none => ok none
  | some x => do let y ← derefInst.deref x; ok (some y)

def std.ffi.os_str.OsStr.as_encoded_bytes (s : std.ffi.os_str.OsStr) : Result (Slice U8) :=
  ok s

def std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref (p : std.path.PathBuf) :
    Result std.path.Path :=
  ok p

def core.result.Result.is_err {T : Type _} {E : Type _} (r : core.result.Result T E) : Result Bool :=
  match r with
  | .Ok _ => ok false
  | .Err _ => ok true

def core.str.Str.as_bytes (s : Str) : Result (Slice U8) := ok s

def alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
    {B : Type _} {Clause0_Owned : Type _}
    (toOwned : alloc.borrow.ToOwned B Clause0_Owned)
    (c : alloc.borrow.Cow B Clause0_Owned) : Result B :=
  match c with
  | .Borrowed b => ok b
  | .Owned o => toOwned.coreborrowBorrowInst.borrow o

def alloc.borrow.Cow.Insts.CoreFmtDisplay.fmt
    {B : Type _} {Clause1_Owned : Type _}
    (_d0 : core.fmt.Display B) (_to : alloc.borrow.ToOwned B Clause1_Owned)
    (_d1 : core.fmt.Display Clause1_Owned)
    (_c : alloc.borrow.Cow B Clause1_Owned) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (.Ok (), f)

def alloc.fmt.format [rt : B3sumRuntime] (a : core.fmt.Arguments) : Result String :=
  rt.format_args a

def stringToSlice (s : String) : Result (Slice U8) :=
  let bs := s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)
  if h : bs.length ≤ Usize.max then
    ok (.from bs h)
  else fail .panic

def alloc.string.String.Insts.CoreBorrowBorrowStr.borrow (s : String) : Result Str :=
  stringToSlice s

def std.path.Path.to_str (p : std.path.Path) : Result (Option Str) :=
  let bs := p.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)
  if h : bs.length ≤ Usize.max then
    ok (some (.from bs h))
  else fail .panic

def Str.Insts.AllocBorrowToOwnedString.to_owned (s : Str) : Result String :=
  ok (String.fromUTF8! ⟨(s.val.map fun b => UInt8.ofBitVec b.bv).toArray⟩)

def alloc.string.String.as_bytes (s : String) : Result (Slice U8) :=
  stringToSlice s

def alloc.string.String.Insts.CoreFmtDisplay.fmt (_ : String) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (.Ok (), f)

def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref (s : String) : Result Str :=
  stringToSlice s

def alloc.string.ToString.Blanket.to_string
    {T : Type _} (_d : core.fmt.Display T) (_ : T) : Result String :=
  ok "error"

def alloc.vec.Vec.clear {T : Type _} (_A : Type _) (_v : alloc.vec.Vec T) : Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)

/-! ### `blake3-servil` and `b3sum` boundary bindings (routed through `[rt : B3sumRuntime]`) -/

def blake3_servil_core.OUT_LEN : Result Usize := ok 32#usize

def blake3_servil_core.convenience.hash_with [rt : B3sumRuntime] := rt.b3_hash_with
def blake3_servil.wrappers.Hasher.new [rt : B3sumRuntime] := rt.b3_hasher_new
def blake3_servil.wrappers.Hasher.update [rt : B3sumRuntime] := rt.b3_hasher_update
def blake3_servil.throughput.update_multithreaded [rt : B3sumRuntime] := rt.b3_hasher_update_mt
def blake3_servil.wrappers.Hasher.finalize [rt : B3sumRuntime] := rt.b3_hasher_finalize
def blake3_servil.wrappers.OutputReader.fill [rt : B3sumRuntime] := rt.b3_reader_fill
def blake3_servil_core.Hash.as_bytes [rt : B3sumRuntime] := rt.b3_hash_as_bytes
def blake3_servil_core.Hash.Insts.CoreCmpPartialEqHash.eq [rt : B3sumRuntime] := rt.b3_hash_eq
def blake3_servil_core.throughput.Cv.as_bytes [rt : B3sumRuntime] := rt.b3_cv_as_bytes
def blake3_servil_core.throughput.LastCv.as_bytes [rt : B3sumRuntime] := rt.b3_last_cv_as_bytes
def blake3_servil_core.throughput.TreeHasher.parent_cvs [rt : B3sumRuntime] := rt.b3_tree_parent_cvs
def blake3_servil_core.throughput.TreeHasher.last_parent_cv [rt : B3sumRuntime] := rt.b3_tree_last_parent_cv
def blake3_servil_core.throughput.TreeHasher.root_hash [rt : B3sumRuntime] := rt.b3_tree_root_hash

def use_pool_for [rt : B3sumRuntime] := rt.use_pool_for
def output.write_all_stdout [rt : B3sumRuntime] := rt.write_all_stdout
def output.OutBuf.check_poison [rt : B3sumRuntime] := rt.check_poison
def output.escape_terminal_text [rt : B3sumRuntime] := rt.escape_terminal_text
def output.encode_hex_stack [rt : B3sumRuntime] := rt.encode_hex_stack
def output.write_formatted_line [rt : B3sumRuntime]
    {T0 : Type _} (fnInst : core.ops.function.FnOnce T0 output.OutBuf (core.result.Result Unit err.Error)) :=
  rt.write_formatted_line fnInst

def err.Error.Insts.CoreFmtDisplay.fmt (_ : err.Error) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (.Ok (), f)

/-- UTF-8 byte-slice conversion for string literals inside `b3sum_api`, avoiding `by decide`
    string-literal reduction proofs that Lean 4.36 `leanchecker --from-export` drops implicit
    `String.ofList`/`Char.ofNat` dependency edges on. Identical to `Aeneas.Std.toStr` on all
    valid Rust string literals (`s.toUTF8.size ≤ Usize.max`). -/
def toStr (s : String) : Str :=
  let bs := s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)
  if h : bs.length ≤ Usize.max then Slice.from bs h else Slice.from [] (Nat.zero_le _)

end b3sum_api
