import Parse.Response

/-! Discharge the entire suffix of the loop, through the final digest
    conversion, raw and decoded text guards and returned structure. -/
open Aeneas Aeneas.Std Result ControlFlow parse_api
namespace B3sumVerify.Parse

/-- A safe display and a possibly rather different path. A literal
    backslash in an unmarked Unix name is *not* an escape request. -/
def names [d : Decoder] (marked : Bool) (s : String) (r : Entry) : Prop :=
  printable s ∧ valid r.file_path ∧ r.file_path ≠ "" ∧
  if marked then d.decode s = ok (.Ok r.file_path) ∧ r.escaped_display = some ("\\" ++ s)
  else r.file_path = s ∧ r.escaped_display = none

private theorem chars (s : String) :
    ∃ r, check.check_for_invalid_characters s = ok r ∧ (valid s ↔ r = .Ok ()) := by
  by_cases h : valid s
  · exact ⟨_,(characters s).1 h,iff_of_true h rfl⟩
  obtain ⟨e,call⟩ := (characters s).2 h
  exact ⟨_,call,iff_of_false h (by simp)⟩

set_option maxHeartbeats 950000 in
/-- Precisely which records can pass after the last call to `next`.
    No success or totality premise on the supplied decoder. -/
theorem finish [d : Decoder] (arr : Slice U8 → Digest) (pre : Option String) (s : String) (dst : Slice U8)
    (q : Pairs) (back : Cursor → Cursor) (r : Entry) :
    let endIt := cursor dst dst.val.length q
    scan arr pre s endIt back = ok (.Ok r) ↔
      r.expected_hash = arr (back endIt).fst.slice ∧ names pre.isSome s r := by
  obtain ⟨display,file,hash⟩ := r
  obtain ⟨a,raw,v⟩ := chars s
  obtain ⟨b,rest,call,clean⟩ := accepted_chars s
  unfold predicate at call
  have no : ¬dst.val.length < dst.len.val := Nat.lt_irrefl _
  dsimp only [scan,check.parse_check_line_loop]
  rw [loop.eq_1]
  simp only [check.parse_check_line_loop.body,cursor,
    actual_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.IteratorIterMut.next,no,↓reduceDIte,bind_ok,uncurry_apply_pair,
    constructed,raw,core.result.Result.Insts.CoreOpsTry.branch,names,printable,v,← clean]
  cases a with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok _ =>
    simp only [parse_api.core.str.Str.chars,bind_ok,call,uncurry_apply_pair,core.option.Option.is_some]
    cases b
    case true => simp [parse_api.core.fmt.Arguments.from_str,alloc.fmt.format,core.hint.must_use]
    cases pre with
    | none =>
      simp [alloc.string.ToString.Blanket.to_string,alloc.string.String.is_empty,
        core.str.Str.is_empty,alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,raw,
        std.path.PathBuf.Insts.CoreConvertFromString.from,parse_api.core.fmt.Arguments.from_str,
        alloc.fmt.format,core.hint.must_use]
      split <;> simp_all
      grind only
    | some _ =>
      simp only [Option.isSome_some,Bool.false_eq_true,↓reduceIte,check.unescape]
      cases h : d.decode s with
      | div => simp [bind_div,div_not_ok]
      | vis e k => simp [bind_vis,vis_not_ok]
      | ret z =>
        cases z with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        | Ok t =>
          obtain ⟨p,result,pv⟩ := chars t
          simp [alloc.string.ToString.Blanket.to_string,parse_api.toStr,alloc.string.String.is_empty,
            core.str.Str.is_empty,alloc.string.String.Insts.CoreOpsArithAddShared0StrString.add,
            alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,result,
            std.path.PathBuf.Insts.CoreConvertFromString.from,parse_api.core.fmt.Arguments.from_str,
            alloc.fmt.format,core.hint.must_use]
          cases p <;> split <;> simp_all [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] <;> grind only
end B3sumVerify.Parse
