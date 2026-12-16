import Decode.Hex
open Aeneas Aeneas.Std Result ControlFlow decode_api Checked
namespace B3sumVerify.Escape

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

def Scalar (ds : List Digit) : Prop := 1 ≤ ds.length ∧ ds.length ≤ 6 ∧ (number ds).isValidChar

def Uni (s acc : String) (run : Step) : Prop :=
  (∃ ds t, s = "u{" ++ (digits ds ++ "}" ++ t) ∧ Scalar ds ∧
    run = ok (cont (t,acc ++ String.ofList [Char.ofNat (number ds)]))) ∨
  (run = ok (done invalid) ∧ ∀ ds t, s = "u{" ++ (digits ds ++ "}" ++ t) → ¬ Scalar ds)

private theorem opens (s : String) :
    let get := core.str.Str.strip_prefix SharedBStr.Insts.CoreStrPatternPattern s (decode_api.toStr "u{")
    (∃ b, get = ok (some b) ∧ s = "u{" ++ b) ∨ (get = ok none ∧ ∀ b, s ≠ "u{" ++ b) := by
  change (∃ b, ok (("u{".toList.isPrefixOf? s.toList).map String.ofList) = ok (some b) ∧ _) ∨
    (ok (("u{".toList.isPrefixOf? s.toList).map String.ofList) = ok none ∧ _)
  cases h : "u{".toList.isPrefixOf? s.toList with
  | some l =>
    refine .inl ⟨String.ofList l,rfl,String.toList_injective ?_⟩
    simp only [String.toList_append,String.toList_ofList];exact (Parse.starts _ _ _).mp h
  | none =>
    refine .inr ⟨rfl,?_⟩
    rintro b rfl
    rw [String.toList_append,(Parse.starts _ _ _).mpr rfl] at h;contradiction

theorem digit_inj {i j : List Digit} (h : digits i = digits j) : i = j := by
  have e := congrArg raw h
  rw [encoded,encoded] at e
  exact (List.map_inj_right (fun _ _ eq => unique eq)).mp e

/-- The closing delimiter is the first `}`. Embedded delimiters in the
    remaining input belong to the next iteration. -/
theorem splitClose {x y u v : String} (first : '}' ∉ x.toList) (second : '}' ∉ y.toList)
    (eq : x ++ "}" ++ u = y ++ "}" ++ v) : x = y ∧ u = v := by
  have a := Parse.separate '}' [] x.toList u.toList first
  have b := Parse.separate '}' [] y.toList v.toList second
  have text := congrArg String.toList eq
  simp only [String.toList_append] at text
  change x.toList ++ ['}'] ++ u.toList = y.toList ++ ['}'] ++ v.toList at text
  rw [text,b] at a
  obtain ⟨l,r⟩ := Prod.mk.inj (Option.some.inj a.symm)
  exact ⟨String.toList_injective l,String.toList_injective r⟩

private theorem faults :
    check.unescape.closure_2.Insts.CoreOpsFunctionFnOnceTupleError.call_once () () =
      ok (.Msg "Invalid backslash escape") ∧
    check.unescape.closure_3.Insts.CoreOpsFunctionFnOnceTupleError.call_once () () =
      ok (.Msg "Invalid backslash escape") ∧
    check.unescape.closure_5.Insts.CoreOpsFunctionFnOnceTupleError.call_once () () =
      ok (.Msg "Invalid backslash escape") := by
  simp [check.unescape.closure_2.Insts.CoreOpsFunctionFnOnceTupleError.call_once,
    check.unescape.closure_3.Insts.CoreOpsFunctionFnOnceTupleError.call_once,
    check.unescape.closure_5.Insts.CoreOpsFunctionFnOnceTupleError.call_once,
    decode_api.core.fmt.Arguments.from_str,decode_api.toStr,alloc.fmt.format,core.hint.must_use,
    parse_api.core.fmt.Arguments.from_str,parse_api.alloc.fmt.format,parse_api.core.hint.must_use,parse_api.toStr]

private theorem range (n : Usize) :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize ⟨1#usize,6#usize,false⟩ n = ok (decide (1 ≤ n.val ∧ n.val ≤ 6)) := by
  change (do let lo ← ok (decide (1#usize ≤ n))
             if lo then ok (decide (n ≤ 6#usize)) else ok false) = _
  simp only [bind_tc_ok,UScalar.le_equiv,lit,decide_eq_true_eq]
  split <;> simp_all

/-- The UTF-8 *byte length* inside braces is checked before the loop.
    Thus even an initial zero counts towards six, and all valid scalar
    values, but neither surrogates nor numbers over U+10FFFF, pass. -/
theorem unicode (a s acc : String) (free : '\\' ∉ a.toList) (fit : Fits (a ++ "\\" ++ s))
    (cs : List Char) (head : s.toList = 'u' :: cs) : Uni s (acc ++ a) (read (a ++ "\\" ++ s) acc) := by
  obtain ⟨i,n,p,find,size,sub,guard,frontVal,j,inc,tail⟩ := lead _ _ free fit
  obtain ⟨it,rest,chars,next⟩ := first _ _ _ head
  simp +decide only [read,check.unescape_loop0.body,find,bind_ok,size,sub,guard.mpr (nonempty head),↓reduceIte,
    frontVal,inc,tail,chars,next,uncurry_apply_pair,core.option.Option.unwrap,Result.ofOption,
    alloc.string.String.push_str]
  rcases opens s with ⟨b,strip,shape⟩ | ⟨strip,absent⟩
  case inr =>
    refine .inr ⟨?_,fun ds t eq => False.elim (absent _ eq)⟩
    simp only [strip,bind_ok,core.option.Option.ok_or_else,faults,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,
      Std.bind_tc_eq,invalid]
  simp only [strip,bind_ok,core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch]
  rcases separate '}' b with absent | ⟨x,t,eq,fresh⟩
  case inl =>
    refine .inr ⟨?_,?_⟩
    · simp only [miss '}' b absent,bind_ok,faults,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,
        Std.bind_tc_eq,invalid]
    intro ds u hyp;exfalso;apply absent
    rw [(String.append_right_inj "u{").mp (shape.symm.trans hyp),String.toList_append,String.toList_append]
    exact List.mem_append_left _ (List.mem_append_right _ (by decide))
  change b = x ++ "}" ++ t at eq
  subst b
  have inside : Fits (x ++ "}" ++ t) := by
    unfold Fits at fit ⊢
    rw [shape,String.utf8ByteSize_append,String.utf8ByteSize_append,String.utf8ByteSize_append] at fit;omega
  have okx : Fits x := by
    unfold Fits at *;rw [String.utf8ByteSize_append,String.utf8ByteSize_append] at inside;omega
  have correct : ∀ ds u, s = "u{" ++ (digits ds ++ "}" ++ u) → x = digits ds := by
    intro ds u h
    exact (splitClose fresh (noBrace ds) ((String.append_right_inj "u{").mp (shape.symm.trans h))).1
  obtain ⟨k,close,offset⟩ := hit '}' x t fresh okx
  obtain ⟨l,measure,num⟩ := len x okx
  have get := before x ("}" ++ t) k offset
  rw [← String.append_assoc] at get
  simp only [close,bind_ok,get,core.ops.range.RangeInclusive.new,measure,range,num,decide_eq_true_eq]
  by_cases okSize : 1 ≤ x.utf8ByteSize ∧ x.utf8ByteSize ≤ 6
  case neg =>
    refine .inr ⟨?_,?_⟩
    · simp only [okSize,↓reduceIte,bad]
    rintro ds u h ⟨one,six,_⟩
    exact okSize (by rw [correct _ _ h,length];exact ⟨one,six⟩)
  obtain ⟨w,view,rawEq⟩ := octets x okx
  have matchBytes : w.val.map byte = raw x := by rw [rawEq,map_byte_u8of]
  have nbytes : w.val.length ≤ 6 := by rw [rawEq,List.length_map,width];exact okSize.2
  simp only [ite_eq_left okSize,view,bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rcases value w nbytes with ⟨ds,cp,dig,run,denotes⟩ | ⟨z,run,no⟩
  case inr =>
    refine .inr ⟨?_,fun ds u h => False.elim (no ds ?_)⟩
    · simp only [run,bind_ok,uncurry_apply_pair]
    · rw [matchBytes,correct _ _ h,encoded]
  have spell : x = digits ds := (Parse.same _ _).mp (matchBytes.symm.trans (dig.trans (encoded ds).symm))
  simp only [run,bind_ok,uncurry_apply_pair,core.char.methods.Char.from_u32,denotes]
  by_cases valid : (number ds).isValidChar
  case neg =>
    refine .inr ⟨?_,?_⟩
    · simp only [valid,↓reduceIte,faults,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,
        Std.bind_tc_eq,invalid]
    intro es u h
    rw [digit_inj ((correct es u h).symm.trans spell)]
    exact fun good => valid good.2.2
  have lengths := okSize
  rw [spell,length] at lengths
  refine .inl ⟨ds,t,by rw [shape,spell],⟨lengths.1,lengths.2,valid⟩,?_⟩
  obtain ⟨j,⟨add,wrap⟩,sz⟩ := add_usize_both k 1#usize (by
    unfold Fits at inside
    rw [String.utf8ByteSize_append,String.utf8ByteSize_append,show "}".utf8ByteSize = 1 by rfl] at inside
    rw [lit,offset];omega)
  have plus : Std.lift (Usize.wrapping_add k 1#usize) = ok j := congrArg ok wrap
  have cut := after (x ++ "}") t j (by rw [sz,lit,offset,String.utf8ByteSize_append];rfl)
  simp only [valid,↓reduceIte,bind_ok,alloc.string.String.push,And.intro add plus,cut]
end B3sumVerify.Escape
