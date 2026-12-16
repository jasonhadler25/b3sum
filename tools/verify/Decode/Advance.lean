import Decode.Lang
open Aeneas Aeneas.Std Result ControlFlow decode_api Checked
namespace B3sumVerify.Escape

abbrev Reply := core.result.Result String err.Error
def invalid : Reply := .Err (.Msg "Invalid backslash escape")
abbrev Iter := core.slice.iter.Iter U8
abbrev walk := check.unescape_loop0_loop0

theorem shift (cp : U32) (room : cp.val < 16^5) :
    ∃ z : U32, (cp <<< 4#i32 = ok z ∧ Std.lift (U32.wrapping_shl cp (IScalar.hcast .U32 4#i32)) = ok z) ∧
      z.val = 16 * cp.val := by
  rw [show IScalar.hcast .U32 4#i32 = 4#u32 by rfl]
  obtain ⟨z,call,sz,bits⟩ := succeeds (UScalar.ShiftLeft_IScalar_spec cp 4#i32 _ (by decide) (by decide) rfl)
  refine ⟨z,⟨call,?_⟩,?_⟩
  · apply congrArg ok; apply UScalar.eq_of_val_eq
    change (U32.bv _).toNat = z.bv.toNat
    rw [U32.wrapping_shl_bv_eq]; exact congrArg BitVec.toNat bits.symm
  · rw [sz,Nat.shiftLeft_eq,UScalar.size,UScalarTy.U32_numBits_eq]
    change cp.val * 16 % 2^32 = _
    rw [Nat.mod_eq_of_lt (by omega),Nat.mul_comm]

theorem shifted (z cp : U32) (v : U8) (val : v.val < 16) (bound : z.val = 16 * cp.val) :
    (z ||| core.convert.num.FromU32U8.from v).val = 16 * cp.val + v.val := by
  rw [UScalar.val_or,core.convert.num.FromU32U8.from_val_eq,bound]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 4) val cp.val).symm

theorem next {s : Slice U8} {i : Nat} {b : U8} {bs : List U8} (rest : s.val.drop i = b :: bs) :
    core.slice.iter.IteratorSliceIter.next (T := U8) ⟨s,i⟩ = ok (some b,⟨s,i+1⟩) ∧
      s.val.drop (i+1) = bs := by
  have lt : i < s.val.length := by
    have size := congrArg List.length rest
    rw [List.length_drop,List.length_cons] at size;omega
  rw [← List.getElem_cons_drop lt] at rest
  obtain ⟨first,last⟩ := List.cons.inj rest
  refine ⟨?_,last⟩
  have h : i < s.len.val := lt
  simp only [core.slice.iter.IteratorSliceIter.next,h,↓reduceDIte]
  rw [← first];rfl

/-- Numeric input may contain arbitrary bytes, not just ASCII. Preserve
    the exact mapped error, or the next byte position and accumulator. -/
theorem advance {s : Slice U8} {i : Nat} {b : U8} {bs : List U8} (rest : s.val.drop i = b :: bs)
    (cp : U32) (bound : cp.val < 16^5) :
    let now := walk ⟨s,i⟩ cp
    (∃ d z, byte b = ascii d ∧ (z : U32).val = 16*cp.val + d.val ∧ now = walk ⟨s,i+1⟩ z) ∨
      (now = ok (cp,some invalid) ∧ ∀ d, byte b ≠ ascii d) := by
  dsimp only [walk,check.unescape_loop0_loop0]
  rw [loop.eq_1]
  simp only [check.unescape_loop0_loop0.body,(next rest).1,bind_ok,uncurry_apply_pair]
  rcases digit b with ⟨d,h,v,hex,value⟩ | ⟨e,hex,no⟩
  · obtain ⟨z,both,sz⟩ := shift cp bound
    refine .inl ⟨d,z ||| core.convert.num.FromU32U8.from v,h,?_,?_⟩
    · rw [shifted z cp v (by rw [value];exact d.isLt) sz,value]
    · simp only [hex,core.result.Result.map_err_ok,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,both]
      simp only [Std.lift,bind_ok]
  · refine .inr ⟨?_,no⟩
    have cleanup : check.unescape.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once () e =
        ok (.Msg "Invalid backslash escape") := by
      simp only [check.unescape.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        decode_api.core.fmt.Arguments.from_str,decode_api.toStr,alloc.fmt.format,core.hint.must_use,
        parse_api.core.fmt.Arguments.from_str,parse_api.alloc.fmt.format,parse_api.core.hint.must_use,parse_api.toStr,
        bind_ok]
    simp only [hex,core.result.Result.map_err_err,cleanup,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,
      Std.bind_tc_eq,invalid]
end B3sumVerify.Escape
