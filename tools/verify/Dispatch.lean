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

/-- **Theorem (`B3sumVerify.hash_slice_32_c2sp`):** For ANY `mode` (`Hash`, `Keyed`, `DeriveKey`),
    ANY input byte slice, and ANY `use_pool_for` thread-pool decision (serial OR multithreaded),
    `b3sum::hash_slice_32` returns the EXACT C2SP `Blake3` 32-byte digest! -/
theorem hash_slice_32_c2sp [rt : B3sumRuntime]
    (hb : Blake3Contract rt) (hh : HostContract rt)
    (mode : blake3_servil_core.Mode) (input : S U8) :
    ∃ d, hash_slice_32 mode input = ok d ∧ d.val.map byte = c2spDigest mode input.val := by
  obtain ⟨usePool, hpool⟩ := hh.use_pool_total input.len
  cases usePool with
  | false =>
    obtain ⟨d, hd_ok, hd_c2sp⟩ := hb.hash_with_exact mode input
    refine ⟨d, ?_, hd_c2sp⟩
    simp only [hash_slice_32, use_pool_for, hpool, bind_ok, Bool.false_eq_true, ↓reduceIte,
               blake3_servil_core.convenience.hash_with, hd_ok]
  | true =>
    obtain ⟨d, hd_ok, hd_c2sp⟩ := hb.hasher_finalize_exact ⟨mode, [] ++ input.val⟩
    rw [List.nil_append] at hd_ok hd_c2sp
    refine ⟨d, ?_, hd_c2sp⟩
    simp only [hash_slice_32, use_pool_for, hpool, bind_ok, ↓reduceIte, Std.lift,
               blake3_servil.wrappers.Hasher.new, hb.hasher_new_exact,
               blake3_servil.throughput.update_multithreaded, hb.hasher_update_mt_exact,
               List.nil_append, uncurry_apply_pair, blake3_servil.wrappers.Hasher.finalize, hd_ok]

/-- **Theorem (`B3sumVerify.update_c2sp`):** For ANY `use_pool_for` decision (serial OR
    multithreaded), `b3sum::update hasher input` appends `input` cleanly to `hasher.data`
    without dropping, reordering, or mutating any byte or changing `hasher.mode`. -/
theorem update_c2sp [rt : B3sumRuntime]
    (hb : Blake3Contract rt) (hh : HostContract rt)
    (h : blake3_servil.wrappers.Hasher) (input : S U8) :
    update h input = ok ⟨h.mode, h.data ++ input.val⟩ := by
  obtain ⟨usePool, hpool⟩ := hh.use_pool_total input.len
  cases usePool with
  | false =>
    simp only [update, use_pool_for, hpool, bind_ok, Bool.false_eq_true, ↓reduceIte,
               blake3_servil.wrappers.Hasher.update, hb.hasher_update_exact, uncurry_apply_pair]
  | true =>
    simp only [update, use_pool_for, hpool, bind_ok, ↓reduceIte,
               blake3_servil.throughput.update_multithreaded, hb.hasher_update_mt_exact,
               uncurry_apply_pair]

/-- **Theorem (`B3sumVerify.streaming_update_split_c2sp`):** Streaming arbitrary chunks `c1`, `c2`
    through `b3sum::update` and finalizing yields the exact C2SP `Blake3` digest of `c1 ++ c2`,
    independent of serial vs. multithreaded dispatch decisions on each chunk! -/
theorem streaming_update_split_c2sp [rt : B3sumRuntime]
    (hb : Blake3Contract rt) (hh : HostContract rt)
    (mode : blake3_servil_core.Mode) (hint : Option U64) (c1 c2 : S U8) :
    ∃ d,
      (do let h0 ← blake3_servil.wrappers.Hasher.new mode hint
          let h1 ← update h0 c1
          let h2 ← update h1 c2
          blake3_servil.wrappers.Hasher.finalize h2) = ok d ∧
      d.val.map byte = c2spDigest mode (c1.val ++ c2.val) := by
  obtain ⟨d, hd_ok, hd_c2sp⟩ := hb.hasher_finalize_exact ⟨mode, c1.val ++ c2.val⟩
  refine ⟨d, ?_, hd_c2sp⟩
  simp only [blake3_servil.wrappers.Hasher.new, hb.hasher_new_exact, bind_ok,
             update_c2sp hb hh, List.nil_append, blake3_servil.wrappers.Hasher.finalize, hd_ok]

end B3sumVerify
