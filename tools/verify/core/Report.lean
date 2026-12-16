import Join
import Verdict
import Delivery

/-! Two compositions on the serial path. No hypotheses about Hash::eq,
    Hash::as_bytes, hash_with, or any parallel worker. Not a model of the
    outer CLI parser, OS effects, path selection or file stability. -/
open Aeneas Aeneas.Std Result b3sum_api
namespace B3sumVerify.Locked
open Layout

private theorem same (d expected : Hash) : d = expected ↔ expected.val.map byte = d.val.map byte := by
  constructor
  · rintro rfl; rfl
  · intro eq
    apply Std.Array.ext
    exact (List.map_injective_iff.mpr fun (x y : U8) hxy => by
      have := congrArg u8of hxy; simpa only [u8of_byte] using this) eq.symm

variable [m : actual_api.Machine] [pool : pool_api.Replies] [files : FileCalls]

/-- Even if a different hash path supplied the digest, or hashing failed,
    every returned Boolean checks the actual result. No Lower, width,
    serial, display or healthy-output hypothesis. -/
theorem returned (other : B3sumRuntime) (display : Str) (expected : Hash)
    (res : core.result.Result Hash err.Error) (a : Args) (o last : Buf) (b : Bool)
    (reported : @check.emit_checked_result (link other) files display expected res a o = ok (.Ok b,last)) :
    b = true ↔ res = .Ok expected := by
  let _ : B3sumRuntime := link other
  exact report_true_iff expected (CoreDigest.equal expected) display res a o last b reported

noncomputable def checkRun (other : B3sumRuntime) (mode : Mode) (x : S U8) (display : Str)
    (expected : Hash) (a : Args) (o : Buf) :=
  let _ : B3sumRuntime := link other
  do let h ← run other mode x
     check.emit_checked_result display expected (.Ok h) a o

/-- Every returned Boolean is the comparison with all 32 C2SP bytes.
    No successful write, short display, healthy buffer or quiet premise. -/
theorem verdict (other : B3sumRuntime) (lower : Serial.Lower m) (mode : Mode) (fits : Fits mode)
    (x : S U8) (choice : pool_api.use_pool_for x.len = ok false)
    (display : Str) (expected : Hash) (a : Args) (o last : Buf) (b : Bool)
    (h : checkRun other mode x display expected a o = ok (.Ok b,last)) :
    b = true ↔ expected.val.map byte = c2spDigest mode x.val := by
  obtain ⟨d,found,value⟩ := digest other lower mode fits x choice
  simp only [checkRun,found,bind_tc_ok] at h
  rw [returned other display expected (.Ok d) a o last b h,
    core.result.Result.Ok.injEq,← value,same]

/-- Quiet success characterizes the entire response, even if the
    starting buffer cannot accept any writes. -/
theorem quiet (other : B3sumRuntime) (lower : Serial.Lower m) (mode : Mode) (fits : Fits mode)
    (x : S U8) (choice : pool_api.use_pool_for x.len = ok false)
    (display : Str) (expected : Hash) (a : Args) (q : a.command = .Check true) (o last : Buf) :
    checkRun other mode x display expected a o = ok (.Ok true,last) ↔
      expected.val.map byte = c2spDigest mode x.val ∧
      (∃ s, other.escape_terminal_text display false = ok s) ∧ last = o := by
  let _ : B3sumRuntime := link other
  obtain ⟨d,found,value⟩ := digest other lower mode fits x choice
  simp only [checkRun,found,bind_tc_ok]
  rw [quiet_accept_exact expected (CoreDigest.equal expected) display (.Ok d) a q o last,
    core.result.Result.Ok.injEq,← value]
  rw [same]; rfl

noncomputable def printRun (other : B3sumRuntime) (mode : Mode) (x : S U8)
    (p : std.path.Path) (a : Args) (o : Buf) :=
  let _ : B3sumRuntime := link other
  do let h ← run other mode x
     Delivery.emit h p a o

/-- All modes, all four standard output layouts and both line policies,
    including any earlier buffered bytes. Each returned result has a
    receipt. With progress, the whole record is credited. -/
theorem stdout (other : B3sumRuntime) (lower : Serial.Lower m) (mode : Mode) (fits : Fits mode)
    (x : S U8) (choice : pool_api.use_pool_for x.len = ok false)
    (a : Args) (len : U64) (fmt : args.OutputFormat) (p : std.path.Path) (v : Name)
    (cmd : a.command = .Hash len 0#u64 fmt) (short : len.val ≤ 32)
    (shown : named fmt → @Visible other p v) (o : Buf) (hp : o.poisoned = false)
    (cap : o.buf.val.length ≤ 32768)
    (size : 32768 + (record fmt v ((c2spDigest mode x.val).take len.val)).length ≤ UScalar.max .Usize) :
    Args.is_standard_32 a = ok true ∧
      Delivery.Settles o (record fmt v ((c2spDigest mode x.val).take len.val)) (printRun other mode x p a o) := by
  let _ : B3sumRuntime := link other
  obtain ⟨d,found,value⟩ := digest other lower mode fits x choice
  obtain ⟨xs,layout,route⟩ := Layout.print CoreDigest.bytes d a len _ fmt p v cmd short shown
  rw [value] at layout
  refine ⟨by simp [args_is_standard_32_exact,cmd,short],?_⟩
  simp only [printRun,found,bind_tc_ok]
  exact Delivery.of_route hp cap size layout route
end B3sumVerify.Locked
