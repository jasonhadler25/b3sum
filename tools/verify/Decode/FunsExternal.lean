module
public import Decode.Types
@[expose] public section
open Aeneas Aeneas.Std Result
namespace decode_api

/- Strings are scalar sequences; find, index, byte views and length
   use *UTF-8 byte offsets*, not character counts. -/
def count (n : Nat) : Result Usize :=
  if n ≤ Usize.max then ok ⟨BitVec.ofNat _ n⟩ else fail .panic

def core.str.Str.len (s : String) := count s.toUTF8.size
abbrev core.str.Str.as_bytes := parse_api.core.str.Str.as_bytes
abbrev core.str.Str.chars := parse_api.core.str.Str.chars

def core.str.iter.Chars.Insts.CoreIterTraitsIteratorIteratorChar.next (x : parse_api.Chars) :
    Result (Option Char × parse_api.Chars) :=
  ok (x.remaining.head?,⟨x.remaining.tail⟩)

def core.str.Str.find (_ : core.str.pattern.Pattern Char) (s : String) (c : Char) : Result (Option Usize) :=
  match parse_api.splitFirst [c] s.toList with
  | none => ok none
  | some (left, _) => do
    let i ← count (String.ofList left).toUTF8.size
    ok (some i)

def core.str.Str.strip_prefix (_ : core.str.pattern.Pattern String) (s p : String) : Result (Option String) :=
  ok ((p.toList.isPrefixOf? s.toList).map String.ofList)

def decode (xs : List UInt8) : Result String :=
  match String.fromUTF8? xs.toByteArray with
  | some s => ok s
  | none => fail .panic

def Str.Insts.CoreOpsIndexIndex.index {I O : Type} (d : core.slice.index.SliceIndex I String O)
    (text : String) (range : I) := d.index range text

/- Only immutable Index is used. Refuse a call to any other slot. -/
def unused {α β : Type} (_ : α) (_ : β) : Result γ := fail .panic

namespace core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr
def index (r : core.ops.range.RangeTo Usize) (s : String) :=
  if r.«end».val ≤ s.toUTF8.size then decode (s.toUTF8.data.toList.take r.«end».val) else fail .panic
abbrev get := @unused
abbrev get_mut := @unused
abbrev get_unchecked := @unused
abbrev get_unchecked_mut := @unused
abbrev index_mut := @unused
end core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr

namespace core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr
def index (r : core.ops.range.RangeFrom Usize) (s : String) :=
  if r.start.val ≤ s.toUTF8.size then decode (s.toUTF8.data.toList.drop r.start.val) else fail .panic
abbrev get := @unused
abbrev get_mut := @unused
abbrev get_unchecked := @unused
abbrev get_unchecked_mut := @unused
abbrev index_mut := @unused
end core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr

abbrev core.ops.range.RangeInclusive.contains := @actual_api.core.ops.range.RangeInclusive.contains

def Char.Insts.CoreConvertFromU8.from (b : U8) := ok (Char.ofNat b.val)
def core.char.methods.Char.from_u32 (x : U32) : Result (Option Char) :=
  ok (if x.val.isValidChar then some (Char.ofNat x.val) else none)

def core.option.Option.ok_or_else {T E F : Type} (d : core.ops.function.FnOnce F Unit E)
    (v : Option T) (f : F) : Result (core.result.Result T E) :=
  match v with
  | some x => ok (.Ok x)
  | none => do let e ← d.call_once f (); ok (.Err e)

/- Successful allocation, no address/capacity observations. -/
def alloc.string.String.with_capacity (_ : Usize) := ok ""
def alloc.string.String.push_str (s t : String) := ok (s ++ t)
def alloc.string.String.push (s : String) (c : Char) := ok (s ++ String.ofList [c])
def alloc.string.String.shrink_to_fit (s : String) := ok s
abbrev toStr := parse_api.toStr
abbrev core.hint.must_use := @parse_api.core.hint.must_use
abbrev core.fmt.Arguments.from_str := parse_api.core.fmt.Arguments.from_str
abbrev alloc.fmt.format := parse_api.alloc.fmt.format
end decode_api
