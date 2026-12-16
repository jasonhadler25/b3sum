import Parse.Construct

/-! Facts about the actual callbacks before simplifying any particular
    input. In particular, error precedence is independent of which
    forbidden scalar occurs first in a name. -/
open Aeneas Aeneas.Std Result parse_api parse_api.check.parse_check_line
namespace B3sumVerify.Parse

theorem invalid (s : String) :
    check.check_for_invalid_characters s =
      if Char.ofNat 0 ∈ s.toList then ok (.Err (.Msg "Null character in path"))
      else if Char.ofNat 0xFFFD ∈ s.toList then ok (.Err (.Msg "Unicode replacement character in path"))
      else ok (.Ok ()) := by
  simp only [check.check_for_invalid_characters,core.str.Str.contains,List.contains_iff_mem,
    parse_api.core.fmt.Arguments.from_str,parse_api.toStr,alloc.fmt.format,core.hint.must_use,bind_ok]

theorem bsd_split (s : String) :
    closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrOptionPairShared2StrShared3Str.call_once () s =
      core.str.Str.rsplit_once SharedBStr.Insts.CoreStrPatternPattern s ") = " := by
  simp only [closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrOptionPairShared2StrShared3Str.call_once,
    parse_api.toStr]

theorem bsd_order (path hash : String) :
    closure_1.Insts.CoreOpsFunctionFnOnceTuplePairShared1StrShared2StrPairShared3StrShared4Str.call_once
      () (path,hash) = ok (hash,path) := by
  simp only [closure_1.Insts.CoreOpsFunctionFnOnceTuplePairShared1StrShared2StrPairShared3StrShared4Str.call_once,
    uncurry_apply_pair]

theorem gnu_split (s : String) :
    closure_2.Insts.CoreOpsFunctionFnOnceTupleOptionPairShared1StrShared2Str.call_once s () =
      core.str.Str.split_once SharedBStr.Insts.CoreStrPatternPattern s "  " := by
  simp only [closure_2.Insts.CoreOpsFunctionFnOnceTupleOptionPairShared1StrShared2Str.call_once,
    parse_api.toStr]
end B3sumVerify.Parse
