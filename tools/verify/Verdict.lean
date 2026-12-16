import Dispatch

/-! What a *returned* decision of `check::emit_checked_result` means.
    No assumptions about error formatting, escaping, poisoning, buffer space,
    line flushing, stdout, or the `--quiet` flag. We distinguish the two
    Rust results (the file and the verdict) from Aeneas failures. -/
open Aeneas Aeneas.Std Result b3sum_api
namespace B3sumVerify

private theorem finished {α β : Type} {a : Result α} {f : α → Result β} {y : β}
    (h : Std.bind a f = ok y) : ∃ x, a = ok x ∧ f x = ok y := by
  cases a <;> simp only [bind_ok,bind_vis,bind_div,vis_not_ok,div_not_ok] at h
  exact ⟨_, rfl, h⟩

private theorem passed
    {r : Result (core.result.Result Unit core.io.error.Error × output.OutBuf)}
    {k : output.OutBuf → Result (core.result.Result Bool err.Error × output.OutBuf)}
    {b : Bool} {last : output.OutBuf}
    (h : (do
      let (reply, buf) ← r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch reply
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => k buf
      | core.ops.control_flow.ControlFlow.Break residual =>
        let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Bool err.Error.Insts.CoreConvertFromError residual
        ok (e, buf)) = ok (.Ok b, last)) :
    ∃ next, r = ok (.Ok (), next) ∧ k next = ok (.Ok b, last) := by
  obtain ⟨⟨reply, next⟩, h1, h2⟩ := finished h
  cases reply with
  | Ok => exact ⟨next, h1, by simpa only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok, bind_tc_ok] using h2⟩
  | Err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      err.Error.Insts.CoreConvertFromError.from] at h2

variable [FileCalls]

/-- Even with arbitrary runtime replies, a verdict on a digest must be
    exactly the hash comparator's reply. A failed hash cannot report `true`. -/
theorem report_verdict [rt : B3sumRuntime] (display : Str) (expected : blake3_servil_core.Hash)
    (res : core.result.Result blake3_servil_core.Hash err.Error) (args : Args)
    (out last : output.OutBuf) (b : Bool)
    (h : check.emit_checked_result display expected res args out = ok (.Ok b, last)) :
    match res with
    | .Ok found => rt.b3_hash_eq expected found = ok b
    | .Err _ => b = false := by
  unfold check.emit_checked_result at h
  obtain ⟨safe, _, h⟩ := finished h
  cases res with
  | Ok found =>
    change rt.b3_hash_eq expected found = ok b
    obtain ⟨cmp, eq, h⟩ := finished h
    cases cmp with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨quiet, _, h⟩ := finished h
      cases quiet with
      | true =>
        simp only [↓reduceIte, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
        rw [← h.1]; exact eq
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨s, _, h⟩ := finished h
        obtain ⟨data, _, h⟩ := finished h
        obtain ⟨o, _, h⟩ := passed h
        obtain ⟨tag, _, h⟩ := finished h
        obtain ⟨o', _, h⟩ := passed h
        obtain ⟨_, _, h⟩ := passed h
        simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
        rw [← h.1]; exact eq
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨s, _, h⟩ := finished h
      obtain ⟨data, _, h⟩ := finished h
      obtain ⟨o, _, h⟩ := passed h
      obtain ⟨tag, _, h⟩ := finished h
      obtain ⟨o', _, h⟩ := passed h
      obtain ⟨_, _, h⟩ := passed h
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      rw [← h.1]; exact eq
  | Err e =>
    obtain ⟨t, _, h⟩ := finished h
    obtain ⟨s, _, h⟩ := finished h
    obtain ⟨escaped, _, h⟩ := finished h
    obtain ⟨x, _, h⟩ := finished h
    obtain ⟨y, _, h⟩ := finished h
    obtain ⟨fmt, _, h⟩ := finished h
    obtain ⟨msg, _, h⟩ := finished h
    obtain ⟨text, _, h⟩ := finished h
    obtain ⟨data, _, h⟩ := finished h
    obtain ⟨o, _, h⟩ := passed h
    obtain ⟨_, _, h⟩ := passed h
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    exact h.1.symm

/-- Independent of hash semantics as well as the behavior of stdout. -/
theorem report_error_never_true [B3sumRuntime] (display : Str) (expected : blake3_servil_core.Hash)
    (e : err.Error) (args : Args) (out last : output.OutBuf) :
    check.emit_checked_result display expected (.Err e) args out ≠ ok (.Ok true, last) := by
  intro h
  have impossible : true = false := report_verdict display expected (.Err e) args out last true h
  cases impossible

/-- Characterize every Boolean return, not just the case of a short
    borrowed display string, a healthy buffer and successful writes. -/
theorem report_true_iff [rt : B3sumRuntime] (expected : blake3_servil_core.Hash)
    (cmp : ∀ found, rt.b3_hash_eq expected found = ok (decide (expected = found)))
    (display : Str) (res : core.result.Result blake3_servil_core.Hash err.Error)
    (args : Args) (out last : output.OutBuf) (b : Bool)
    (h : check.emit_checked_result display expected res args out = ok (.Ok b, last)) :
    b = true ↔ res = .Ok expected := by
  have reply := report_verdict display expected res args out last b h
  cases res with
  | Ok found =>
    have r : rt.b3_hash_eq expected found = ok b := reply
    rw [cmp, ok.injEq] at r
    rw [← r, decide_eq_true_iff, core.result.Result.Ok.injEq, eq_comm]
  | Err e => simp [show b = false from reply]

/-- When `--quiet` reports a match, `out` is unchanged. No successful
    format or write assumption, even if the buffer was already poisoned. -/
theorem quiet_accept_exact [rt : B3sumRuntime] (expected : blake3_servil_core.Hash)
    (cmp : ∀ found, rt.b3_hash_eq expected found = ok (decide (expected = found)))
    (display : Str) (res : core.result.Result blake3_servil_core.Hash err.Error)
    (args : Args) (q : args.command = .Check true) (out last : output.OutBuf) :
    check.emit_checked_result display expected res args out = ok (.Ok true, last) ↔
      res = .Ok expected ∧ (∃ s, rt.escape_terminal_text display false = ok s) ∧ last = out := by
  have match_ok (s) (esc : rt.escape_terminal_text display false = ok s) :
      check.emit_checked_result display expected (.Ok expected) args out = ok (.Ok true, out) := by
    simp only [check.emit_checked_result, output.escape_terminal_text, esc, bind_ok,
      blake3_servil_core.Hash.Insts.CoreCmpPartialEqHash.eq, cmp, decide_true, ↓reduceIte,
      args_quiet_exact, q]
  constructor
  · intro h
    have good := (report_true_iff expected cmp display res args out last true h).mp rfl
    subst res
    have h' := h
    unfold check.emit_checked_result at h'
    obtain ⟨s, esc, _⟩ := finished h'
    exact ⟨rfl, ⟨s,esc⟩, congrArg Prod.snd (ok_injective (h.symm.trans (match_ok s esc)))⟩
  · rintro ⟨rfl,⟨s,esc⟩,rfl⟩
    exact match_ok s esc

/-- No assumption on `use_pool_for`, `HostContract`, display, quiet mode,
    the buffer or successful writes. If this composition returns a Boolean
    it is the comparison to the C2SP digest for the *actual input slice*. -/
theorem hash_report_c2sp [rt : B3sumRuntime] (hb : Blake3Contract rt)
    (mode : blake3_servil_core.Mode) (input : S U8) (display : Str)
    (expected : blake3_servil_core.Hash) (args : Args) (out last : output.OutBuf) (b : Bool)
    (h : (do let found ← hash_slice_32 mode input
             check.emit_checked_result display expected (.Ok found) args out) = ok (.Ok b, last)) :
    b = true ↔ expected.val.map byte = c2spDigest mode input.val := by
  obtain ⟨found, digest, report⟩ := finished h
  have step := digest
  unfold hash_slice_32 at step
  obtain ⟨chosen, pool, _⟩ := finished step
  obtain ⟨d, same, exact_d⟩ := hash_on_choice hb mode input chosen pool
  have : found = d := ok_injective (digest.symm.trans same)
  subst d
  rw [report_true_iff expected (hb.hash_eq_exact expected) display (.Ok found) args out last b report,
    core.result.Result.Ok.injEq, ← exact_d]
  constructor
  · rintro rfl; rfl
  · intro eq
    apply Std.Array.ext
    exact (List.map_injective_iff.mpr fun (x y : U8) hxy => by
      have := congrArg u8of hxy; simpa only [u8of_byte] using this) eq.symm

end B3sumVerify
