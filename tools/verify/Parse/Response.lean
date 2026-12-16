import Parse.Guard

/-! Where the final bytes and display come from. Use the very last iteration
    of the real loop: no separate modeled parser after the byte writes. -/
open Aeneas Aeneas.Std Result ControlFlow parse_api
namespace B3sumVerify.Parse

abbrev Entry := check.ParsedCheckLine
abbrev Digest := blake3_servil_core.Hash
abbrev Out := core.slice.iter.IterMut U8
abbrev Pairs := core.slice.iter.ChunksExact U8
abbrev Cursor := core.iter.adapters.zip.Zip Out Pairs

def cursor (dst : Slice U8) (i : Nat) (q : Pairs) : Cursor := ⟨⟨dst,i⟩,q⟩

def put (i : Nat) (x : U8) (z : Cursor) : Cursor :=
  {z with fst := {z.fst with slice := z.fst.slice.setAtNat i x}}

noncomputable def scan [Decoder] (arr : Slice U8 → Digest) (pre : Option String) (s : String)
    (it : Cursor) (back : Cursor → Cursor) :=
  check.parse_check_line_loop arr (fun t => t.slice) (fun z => z.fst) it back pre s

/-- With a marked name, the exact decoder result is subject to the second
    check. Even when the input is printable, a rejected decoded name
    returns that error. Preserve the original display on success. -/
theorem marked [d : Decoder] (arr : Slice U8 → Digest) (tag s path : String) (dst : Slice U8)
    (q : Pairs) (back : Cursor → Cursor) (result : core.result.Result Unit err.Error)
    (safe : printable s) (reply : d.decode s = ok (.Ok path)) (hasName : path ≠ "")
    (post : check.check_for_invalid_characters path = ok result) :
    let endIt := cursor dst dst.val.length q
    check.parse_check_line_loop.body arr (fun t => t.slice) (fun z => z.fst) (some tag) s endIt back =
      ok (done (match result with
        | .Ok _ => .Ok ⟨some ("\\" ++ s),path,arr (back endIt).fst.slice⟩
        | .Err e => .Err e)) := by
  have raw := (characters s).1 safe.1
  obtain ⟨b,rest,call,h⟩ := accepted_chars s
  rw [h.mpr safe.2] at call
  unfold predicate at call
  have no : ¬dst.val.length < dst.len.val := Nat.lt_irrefl _
  have fill (u : String) : core.convert.IntoFrom.into std.path.PathBuf.Insts.CoreConvertFromString u =
      ok u := by simp [core.convert.IntoFrom.into,std.path.PathBuf.Insts.CoreConvertFromString.from]
  simp only [check.parse_check_line_loop.body,parse_api.core.fmt.Arguments.from_str,
    alloc.fmt.format,core.hint.must_use,parse_api.toStr,fill]
  simp only [cursor,actual_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.IteratorIterMut.next,no,↓reduceDIte,bind_ok,uncurry_apply_pair,constructed,raw,
    core.result.Result.Insts.CoreOpsTry.branch,parse_api.core.str.Str.chars,call,core.option.Option.is_some,
    Bool.false_eq_true,Option.isSome_some,↓reduceIte,check.unescape,reply,
    alloc.string.ToString.Blanket.to_string,alloc.string.String.is_empty,
    core.str.Str.is_empty,alloc.string.String.Insts.CoreOpsArithAddShared0StrString.add,
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,post,decide_eq_true_eq,hasName]
  cases result with
  | Ok _ => simp only [bind_ok]
  | Err e => simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,Std.bind_tc_eq,bind_ok]
end B3sumVerify.Parse
