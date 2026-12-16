module
public import Parse.Types
public import Api.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace parse_api

/-- The escape decoder is an *unconstrained* service. Its return is still
    subject to the actual post-decoding checks, even on a hostile reply. -/
class Decoder where
  decode : String → Result (core.result.Result String err.Error)

abbrev check.unescape [d : Decoder] := d.decode

def toStr (s : String) := s
def core.str.Str.is_empty (s : String) := ok (decide (s = ""))
def core.str.Str.as_bytes (s : String) : Result (Slice U8) :=
  let xs := s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)
  if h : xs.length ≤ Usize.max then ok (.from xs h) else fail .panic

/- Only two Pattern instances cross this boundary, Char and &str. Operate
   on Unicode scalars, without normalization or conversion through paths. -/
class Literal (P : Type) where
  text : P → List Char
instance : Literal Char := ⟨fun c => [c]⟩
instance : Literal String := ⟨String.toList⟩

def core.str.Str.strip_prefix {P : Type} [Literal P] (_ : core.str.pattern.Pattern P)
    (s : String) (p : P) : Result (Option String) :=
  ok (((Literal.text p).isPrefixOf? s.toList).map String.ofList)

def core.str.Str.strip_suffix (_ : core.str.pattern.Pattern Char) (s : String) (c : Char) :
    Result (Option String) :=
  ok (([c].isPrefixOf? s.toList.reverse).map fun l => String.ofList l.reverse)

def core.str.Str.contains (_ : core.str.pattern.Pattern Char) (s : String) (c : Char) :
    Result Bool := ok (s.toList.contains c)

/-- Cut at the first occurrence of a nonempty delimiter. For `rsplit_once`
    search from the other end; earlier delimiters stay in the name. -/
def splitFirst (pat : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | x :: xs => match pat.isPrefixOf? (x :: xs) with
    | some ys => some ([], ys)
    | none => (splitFirst pat xs).map fun p => (x :: p.1, p.2)

def core.str.Str.split_once (_ : core.str.pattern.Pattern String) (s p : String) :=
  ok ((splitFirst p.toList s.toList).map fun t => (String.ofList t.1, String.ofList t.2))

def core.str.Str.rsplit_once (_ : core.str.pattern.Pattern String) (s p : String) :=
  ok ((splitFirst p.toList.reverse s.toList.reverse).map fun t =>
    (String.ofList t.2.reverse, String.ofList t.1.reverse))

def core.option.Option.and_then {T U F : Type _} (d : core.ops.function.FnOnce F T (Option U))
    (x : Option T) (f : F) : Result (Option U) :=
  match x with
  | none => ok none
  | some y => d.call_once f y

def core.option.Option.or_else {T F : Type _} (d : core.ops.function.FnOnce F Unit (Option T))
    (x : Option T) (f : F) : Result (Option T) :=
  match x with
  | none => d.call_once f ()
  | some _ => ok x

def U32.Insts.CoreConvertFromChar.from (c : Char) : Result U32 := ok ⟨c.val.toBitVec⟩

abbrev core.ops.range.RangeInclusive.contains := @actual_api.core.ops.range.RangeInclusive.contains

/- Supply the shared chunk dictionary using Aeneas's own cursor. Mixed zip
   uses the existing mutable-left implementation including its writeback. -/
abbrev core.slice.iter.ChunksExact.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
    {T : Type _} := @core.slice.iter.IteratorChunksExact.next T

structure Chars where
  remaining : List Char

def core.str.Str.chars (s : String) : Result Chars := ok ⟨s.toList⟩
def core.iter.traits.iterator.IteratorChars := Chars.remaining

def visit {F : Type _} (p : core.ops.function.FnMut F Char Bool) :
    List Char → F → Result (Bool × Chars)
  | [], _ => ok (false, ⟨[]⟩)
  | c :: cs, f => do
    let (stop, f') ← p.call_mut f c
    if stop then ok (true, ⟨cs⟩) else visit p cs f'

def core.iter.traits.iterator.Iterator.any.default {F : Type _} (d : Chars → List Char)
    (p : core.ops.function.FnMut F Char Bool) (s : Chars) := visit p (d s)

/- Both are extracted from the authenticated Cargo.lock dependency.
   The external constant's template expects a Result, not a bare Usize. -/
def blake3_servil_core.OUT_LEN := ok actual_api.OUT_LEN
def blake3_servil_core.Hash.Insts.CoreConvertFromArrayU832.from :=
  actual_api.Hash.Insts.CoreConvertFromArrayU832.from

def std.path.PathBuf.Insts.CoreConvertFromString.from (s : String) : Result std.path.PathBuf := ok s
def alloc.string.String.is_empty := core.str.Str.is_empty
def alloc.string.String.Insts.CoreOpsArithAddShared0StrString.add (s t : String) := ok (s ++ t)
def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref (s : String) := ok s

/- Formatting has only literal error messages. The only value converted
   with `ToString` is already valid text, displayed verbatim. -/
def core.fmt.Arguments.from_str (s : String) := ok s
def alloc.fmt.format (s : String) := ok s
def core.hint.must_use {T : Type _} (x : T) := ok x
def Str.Insts.CoreFmtDisplay.fmt (_ : String) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)
def alloc.string.ToString.Blanket.to_string (_ : core.fmt.Display String) (s : String) := ok s
end parse_api
