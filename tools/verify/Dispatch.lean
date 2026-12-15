import Contract

/-! End-to-end verification of `b3sum`'s CLI option accessors (`Args::output_format`,
    `Args::len`, `Args::quiet`) and cryptographic hashing dispatch (`hash_slice_32`, `update`),
    proving that EVERY serial AND multithreaded dispatch path produces the exact C2SP `Blake3` digest. -/
open Aeneas Aeneas.Std Result b3sum_api Checked
namespace B3sumVerify

/-- **Theorem (`B3sumVerify.args_output_format_exact`):** `Args::output_format` returns the exact
    `OutputFormat` for `Hash` and `Outboard` commands, and panics on `Check` (invariant). -/
theorem args_output_format_exact [B3sumRuntime] (a : Args) :
    (∀ len seek fmt, a.command = .Hash len seek fmt → Args.output_format a = ok fmt) ∧
    (∀ q, a.command = .Check q → Args.output_format a = fail .panic) ∧
    (∀ dir fmt, a.command = .Outboard dir fmt → Args.output_format a = ok (.Text fmt)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro len seek fmt h; simp [Args.output_format, h]
  · intro q h; simp [Args.output_format, h]
  · intro dir fmt h; simp [Args.output_format, h]

/-- **Theorem (`B3sumVerify.args_len_exact`):** `Args::len` returns the configured `--length`
    for `Hash` commands and exactly `32` (`blake3::OUT_LEN`) for `Check` and `Outboard`. -/
theorem args_len_exact [B3sumRuntime] (a : Args) :
    (∀ len seek fmt, a.command = .Hash len seek fmt → Args.len a = ok len) ∧
    (∀ q, a.command = .Check q → ∃ r, Args.len a = ok r ∧ r.val = 32) ∧
    (∀ dir fmt, a.command = .Outboard dir fmt → ∃ r, Args.len a = ok r ∧ r.val = 32) := by
  have h32 : (UScalar.cast .U64 32#usize).val = 32 := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, lit]; decide
  refine ⟨?_, ?_, ?_⟩
  · intro len seek fmt h; simp [Args.len, h]
  · intro q h
    refine ⟨UScalar.cast .U64 32#usize, ?_, h32⟩
    simp [Args.len, h, blake3_servil_core.OUT_LEN]
  · intro dir fmt h
    refine ⟨UScalar.cast .U64 32#usize, ?_, h32⟩
    simp [Args.len, h, blake3_servil_core.OUT_LEN]

/-- **Theorem (`B3sumVerify.args_quiet_exact`):** `Args::quiet` returns `true` if and only if
    the command is `Command::Check true`. -/
theorem args_quiet_exact [B3sumRuntime] (a : Args) :
    Args.quiet a = ok (match a.command with | .Check true => true | _ => false) := by
  cases h : a.command with
  | Hash _ _ _ => simp [Args.quiet, h]
  | Check q => cases q <;> simp [Args.quiet, h]
  | Outboard _ _ => simp [Args.quiet, h]

/-- Either thread-pool decision suffices. No output or scheduler contract. -/
theorem hash_on_choice [rt : B3sumRuntime] (hb : Blake3Contract rt)
    (mode : blake3_servil_core.Mode) (input : S U8) (usePool : Bool)
    (hpool : rt.use_pool_for input.len = ok usePool) :
    ∃ d, hash_slice_32 mode input = ok d ∧ d.val.map byte = c2spDigest mode input.val := by
  cases usePool with
  | false =>
    obtain ⟨d, hd_ok, hd_c2sp⟩ := hb.hash_with_exact mode input
    refine ⟨d, ?_, hd_c2sp⟩
    simp only [hash_slice_32, use_pool_for, hpool, bind_ok, Bool.false_eq_true, ↓reduceIte,
               blake3_servil_core.convenience.hash_with, hd_ok]
  | true =>
    have lim : input.val.length < 2^64 := usize_lt_2_64 input.len
    obtain ⟨_, _, run, back⟩ := hb.hasher_update_mt_exact ⟨mode, []⟩ input (by simpa using lim)
    obtain ⟨d, hd_ok, hd_c2sp⟩ := hb.hasher_finalize_exact ⟨mode, input.val⟩ lim
    refine ⟨d, ?_, hd_c2sp⟩
    simp only [hash_slice_32, use_pool_for, hpool, bind_ok, ↓reduceIte, Std.lift,
               blake3_servil.wrappers.Hasher.new, hb.hasher_new_exact,
               blake3_servil.throughput.update_multithreaded, run, back,
               List.nil_append, uncurry_apply_pair, blake3_servil.wrappers.Hasher.finalize, hd_ok]

/-- Any input slice and mode, under the runtime contracts. -/
theorem hash_slice_32_c2sp [rt : B3sumRuntime]
    (hb : Blake3Contract rt) (hh : HostContract rt)
    (mode : blake3_servil_core.Mode) (input : S U8) :
    ∃ d, hash_slice_32 mode input = ok d ∧ d.val.map byte = c2spDigest mode input.val := by
  obtain ⟨b, h⟩ := hh.use_pool_total input.len
  exact hash_on_choice hb mode input b h

/-- One decision suffices. No host reporting, formatting or I/O contract. -/
theorem update_on_choice [rt : B3sumRuntime] (hb : Blake3Contract rt)
    (h : blake3_servil.wrappers.Hasher) (input : S U8)
    (room : h.data.length + input.val.length < 2^64)
    (usePool : Bool) (hpool : rt.use_pool_for input.len = ok usePool) :
    update h input = ok ⟨h.mode, h.data ++ input.val⟩ := by
  cases usePool with
  | false =>
    obtain ⟨_,_,run,back⟩ := hb.hasher_update_exact h input room
    simp only [update, use_pool_for, hpool, bind_ok, Bool.false_eq_true, ↓reduceIte,
               blake3_servil.wrappers.Hasher.update, run, back, uncurry_apply_pair]
  | true =>
    obtain ⟨_,_,run,back⟩ := hb.hasher_update_mt_exact h input room
    simp only [update, use_pool_for, hpool, bind_ok, ↓reduceIte,
               blake3_servil.throughput.update_multithreaded, run, back, uncurry_apply_pair]

/-- Either serial or multithreaded dispatch appends the full input
    without dropping, reordering or changing any byte or the mode. -/
theorem update_c2sp [rt : B3sumRuntime]
    (hb : Blake3Contract rt) (hh : HostContract rt)
    (h : blake3_servil.wrappers.Hasher) (input : S U8)
    (room : h.data.length + input.val.length < 2^64) :
    update h input = ok ⟨h.mode, h.data ++ input.val⟩ := by
  obtain ⟨usePool, hpool⟩ := hh.use_pool_total input.len
  exact update_on_choice hb h input room usePool hpool

/-- **Theorem (`B3sumVerify.streaming_update_split_c2sp`):** Streaming arbitrary chunks `c1`, `c2`
    through `b3sum::update` and finalizing yields the exact C2SP `Blake3` digest of `c1 ++ c2`,
    independent of serial vs. multithreaded dispatch decisions on each chunk! -/
theorem streaming_update_split_c2sp [rt : B3sumRuntime]
    (hb : Blake3Contract rt) (hh : HostContract rt)
    (mode : blake3_servil_core.Mode) (hint : Option U64) (c1 c2 : S U8)
    (room : c1.val.length + c2.val.length < 2^64) :
    ∃ d,
      (do let h0 ← blake3_servil.wrappers.Hasher.new mode hint
          let h1 ← update h0 c1
          let h2 ← update h1 c2
          blake3_servil.wrappers.Hasher.finalize h2) = ok d ∧
      d.val.map byte = c2spDigest mode (c1.val ++ c2.val) := by
  obtain ⟨d, hd_ok, hd_c2sp⟩ := hb.hasher_finalize_exact ⟨mode, c1.val ++ c2.val⟩
    (by simp only [List.length_append]; exact room)
  have first := update_c2sp hb hh ⟨mode, []⟩ c1 (by simp only [List.length_nil]; omega)
  have second := update_c2sp hb hh ⟨mode, c1.val⟩ c2 room
  refine ⟨d, ?_, hd_c2sp⟩
  simp only [blake3_servil.wrappers.Hasher.new, hb.hasher_new_exact, bind_ok,
             first, List.nil_append, second, blake3_servil.wrappers.Hasher.finalize, hd_ok]

/-- **Theorem (`B3sumVerify.args_is_standard_32_exact`):** `Args::is_standard_32`
    returns `true` iff `command` is `Hash` with `seek = 0 ∧ length ≤ 32`, OR `Check`, OR `Outboard`. -/
theorem args_is_standard_32_exact (a : Args) :
    Args.is_standard_32 a = ok (match a.command with
      | .Hash length seek _ => decide (seek = 0#u64) && decide (length.val ≤ 32)
      | .Check _ => true
      | .Outboard _ _ => true) := by
  have hcast : (UScalar.cast .U64 32#usize).val = 32 := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]; decide
  cases hc : a.command with
  | Hash length seek fmt =>
    simp only [Args.is_standard_32, hc, blake3_servil_core.OUT_LEN, Std.lift, bind_ok]
    by_cases hs : seek = 0#u64
    · simp only [hs, ↓reduceIte, decide_true, Bool.true_and]
      congr 1; apply decide_eq_decide.mpr
      rw [UScalar.le_equiv, hcast]
    · simp only [hs, ↓reduceIte, decide_false, Bool.false_and]
  | Check q => simp only [Args.is_standard_32, hc]
  | Outboard dir p => simp only [Args.is_standard_32, hc]

/-- **Theorem (`B3sumVerify.args_check_exact`):** `Args::check` returns `true`
    iff `command` is `Command::Check`. -/
theorem args_check_exact (a : Args) :
    Args.check a = ok (match a.command with | .Check _ => true | _ => false) := by
  cases hc : a.command <;> simp only [Args.check, hc]

/-- **Theorem (`B3sumVerify.args_seek_exact`):** `Args::seek` returns the
    configured XOF byte offset in `Hash` mode and `0` in `Check` / `Outboard` modes. -/
theorem args_seek_exact (a : Args) :
    Args.seek a = ok (match a.command with | .Hash _ seek _ => seek | _ => 0#u64) := by
  cases hc : a.command <;> simp only [Args.seek, hc]

end B3sumVerify
