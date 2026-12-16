import Decode.Short
open Aeneas Aeneas.Std Result ControlFlow decode_api Checked
namespace B3sumVerify.Escape

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

theorem octets (s : String) (fit : Fits s) :
    ∃ w, core.str.Str.as_bytes s = ok w ∧ w.val = (raw s).map u8of := by
  change ∃ w, (if h : ((raw s).map u8of).length ≤ Usize.max then
      ok (Slice.from ((raw s).map u8of) h) else fail .panic) = ok w ∧ _
  rw [dite_eq_left (by rw [List.length_map,width];exact fit)]
  exact ⟨_,rfl,by rw [Slice.from_val]⟩

private theorem look {w : Slice U8} {s : String} (view : w.val = (raw ("x" ++ s)).map u8of)
    (long : w.len ≥ 3#usize) :
    ∃ x y t, Slice.index_usize w 1#usize = ok x ∧ Slice.index_usize w 2#usize = ok y ∧
      raw s = byte x :: byte y :: t := by
  have n : 3 ≤ w.val.length := long
  obtain ⟨x,fst,ex⟩ := succeeds (Slice.index_usize_spec w 1#usize (by change 1 < w.val.length;omega))
  obtain ⟨y,snd,ey⟩ := succeeds (Slice.index_usize_spec w 2#usize (by change 2 < w.val.length;omega))
  rw [append,show raw "x" = [120] by rfl] at view
  cases e : raw s with
  | nil => simp [view,e] at n
  | cons a bs =>
    cases f : bs with
    | nil => simp [view,e,f] at n
    | cons b ts =>
      simp only [ex,view,e,f,List.singleton_append,List.map_cons] at fst
      simp only [ey,view,e,f,List.singleton_append,List.map_cons] at snd
      exact ⟨u8of a,u8of b,ts,fst,snd,rfl⟩

private theorem bytesOf {s : String} {i j : Digit} {t : String} (eq : s = digits [i,j] ++ t) :
    raw s = ascii i :: ascii j :: raw t := by rw [eq,append,encoded];rfl

private theorem matched {s : String} {x y : UInt8} {z : List UInt8} (pair : raw s = x :: y :: z)
    {i j : Digit} {t : String} (eq : s = digits [i,j] ++ t) :
    x = ascii i ∧ y = ascii j ∧ z = raw t := by
  simpa only [List.cons.injEq] using pair.symm.trans (bytesOf eq)

abbrev Step := Result (ControlFlow (String × String) Reply)

theorem bad : (do
    let a ← decode_api.core.fmt.Arguments.from_str (decode_api.toStr "Invalid backslash escape")
    let s ← alloc.fmt.format a
    let m ← core.hint.must_use s
    ok (done (core.result.Result.Err (err.Error.Msg m))) : Step) = ok (done invalid) := by
  simp only [decode_api.core.fmt.Arguments.from_str,decode_api.toStr,alloc.fmt.format,core.hint.must_use,
    parse_api.core.fmt.Arguments.from_str,parse_api.alloc.fmt.format,parse_api.core.hint.must_use,bind_ok]
  rfl

private theorem fault (e : err.Error) :
    check.unescape.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once () e =
      ok (.Msg "Invalid backslash escape") ∧
    check.unescape.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once () e =
      ok (.Msg "Invalid backslash escape") := by
  simp [check.unescape.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
    check.unescape.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
    decode_api.core.fmt.Arguments.from_str,decode_api.toStr,alloc.fmt.format,core.hint.must_use,
    parse_api.core.fmt.Arguments.from_str,parse_api.alloc.fmt.format,parse_api.core.hint.must_use,parse_api.toStr]

def Hex (s acc : String) (run : Step) : Prop :=
  (∃ i j t, s = digits [i,j] ++ t ∧ 16*i.val + j.val ≤ 127 ∧
    run = ok (cont (t,acc ++ String.ofList [Char.ofNat (16*i.val + j.val)]))) ∨
  (run = ok (done invalid) ∧ ∀ (i j : Digit) t, s = digits [i,j] ++ t → 127 < 16*i.val + j.val)

/-- The 3-byte test is on the UTF-8 encoding. Only *after* both nibbles
    and the 7-bit check pass do we infer a scalar boundary at offset 3. -/
theorem hex (a s acc : String) (free : '\\' ∉ a.toList) (fit : Fits (a ++ "\\" ++ ("x" ++ s))) :
    Hex s (acc ++ a) (read (a ++ "\\" ++ ("x" ++ s)) acc) := by
  have head : ("x" ++ s).toList = 'x' :: s.toList := by rw [String.toList_append];rfl
  obtain ⟨i,n,p,find,size,sub,guard,frontVal,j,inc,tail⟩ := lead _ _ free fit
  obtain ⟨it,rest,chars,next⟩ := first _ _ _ head
  obtain ⟨w,view,xs⟩ := octets ("x" ++ s) (by unfold Fits at *;rw [String.utf8ByteSize_append] at fit;omega)
  simp +decide only [read,check.unescape_loop0.body,find,bind_ok,size,sub,guard.mpr (nonempty head),↓reduceIte,
    frontVal,inc,tail,chars,next,uncurry_apply_pair,core.option.Option.unwrap,Result.ofOption,
    alloc.string.String.push_str,view]
  by_cases room : w.len ≥ 3#usize
  case neg =>
    refine .inr ⟨?_,?_⟩
    · rw [ite_eq_right room];exact bad
    · intro h l t eq
      exfalso;apply room
      change 3 ≤ w.val.length
      rw [xs,List.length_map,width,eq,String.utf8ByteSize_append,String.utf8ByteSize_append,length]
      change 3 ≤ 1 + (2 + _);omega
  obtain ⟨x,y,z,fst,snd,rawEq⟩ := look xs room
  simp only [room,↓reduceIte,fst,bind_ok]
  rcases digit x with ⟨h,xh,hv,xcall,hval⟩ | ⟨e,call,no⟩
  case inr =>
    refine .inr ⟨?_,fun i _ _ eq => False.elim (no i (matched rawEq eq).1)⟩
    simp only [call,core.result.Result.map_err_err,fault,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,
      Std.bind_tc_eq,invalid]
  simp only [xcall,core.result.Result.map_err_ok,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,snd]
  rcases digit y with ⟨l,yl,lv,ycall,lval⟩ | ⟨e,call,no⟩
  case inr =>
    refine .inr ⟨?_,fun _ j _ eq => False.elim (no j (matched rawEq eq).2.1)⟩
    simp only [call,core.result.Result.map_err_err,fault,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,
      Std.bind_tc_eq,invalid]
  obtain ⟨m,⟨prod,prod'⟩,v⟩ := Parse.times16 hv (by rw [hval];exact h.isLt)
  have mul : Std.lift (U8.wrapping_mul 16#u8 hv) = ok m := congrArg ok prod'
  obtain ⟨b,add,sz⟩ := succeeds (UScalar.add_spec (x := m) (y := lv)
    (by rw [UScalar.max,UScalarTy.U8_numBits_eq];have := h.isLt;have := l.isLt;omega))
  have sum : Std.lift (U8.wrapping_add m lv) = ok b := congrArg ok (wrapAdd _ _ _ sz)
  rw [v,hval,lval] at sz
  simp only [ycall,core.result.Result.map_err_ok,bind_ok,
    And.intro prod mul,And.intro add sum,UScalar.le_equiv,lit,sz]
  by_cases low : 16*h.val + l.val ≤ 127
  · obtain ⟨t,eq⟩ := front (a := digits [h,l]) (s := s) (b := z) (by rw [rawEq,xh,yl,encoded];rfl)
    refine .inl ⟨h,l,t,eq,low,?_⟩
    have cut := after ("x" ++ digits [h,l]) t 3#usize (by rw [String.utf8ByteSize_append,length];rfl)
    simp only [low,↓reduceIte,eq,← String.append_assoc,Char.Insts.CoreConvertFromU8.from,sz,bind_ok,
      alloc.string.String.push,cut]
  · refine .inr ⟨?_,?_⟩
    · simp only [low,↓reduceIte,bad]
    intro i j t eq
    obtain ⟨a,b,_⟩ := matched rawEq eq
    rw [unique (a.symm.trans xh),unique (b.symm.trans yl)]; omega
end B3sumVerify.Escape
