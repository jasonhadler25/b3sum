import Output

/-! Verification of `b3sum::check`:
    - `hex_half_byte`: exact lowercase `[0-9a-f]` nibble decoder (rejecting uppercase and non-hex).
    - `emit_checked_result`: full `--check` decision soundness & completeness (`Ok true` iff
      `res = Ok h ∧ expected = h`, NEVER false-accepts on mismatch or error, honors `--quiet`,
      emits exact `": OK\n"` / `": FAILED\n"` suffixes).
    - `end_to_end_hash_and_check_c2sp`: end-to-end composition of `hash_slice_32` and
      `emit_checked_result` directly against C2SP `Blake3.blake3`! -/
open Aeneas Aeneas.Std Result b3sum_api Checked
namespace B3sumVerify

/-! ### `check::hex_half_byte` -/

/-- Exact specification of a valid lowercase hexadecimal byte (`'0'..'9'` or `'a'..'f'`). -/
def decodeLowerHex (b : Nat) : Option Nat :=
  if 48 ≤ b ∧ b ≤ 57 then some (b - 48)
  else if 97 ≤ b ∧ b ≤ 102 then some (b - 97 + 10)
  else none

/-- **Theorem (`B3sumVerify.hex_half_byte_exact`):** `check::hex_half_byte b` returns
    `Ok v` (with `v.val = n < 16`) if `decodeLowerHex b.val = some n`, and `Err` otherwise
    (rejecting uppercase `'A'..'F'` and all non-hex bytes), identically in `dev` and `release`. -/
theorem hex_half_byte_exact [rt : B3sumRuntime] (hh : HostContract rt) (b : U8) :
    (∀ n, decodeLowerHex b.val = some n →
      ∃ r : U8, check.hex_half_byte b = ok (.Ok r) ∧ r.val = n ∧ r.val < 16) ∧
    (decodeLowerHex b.val = none →
      ∃ e, check.hex_half_byte b = ok (.Err e)) := by
  have h48 : (48#u8 ≤ b) ↔ 48 ≤ b.val := by rw [UScalar.le_equiv, lit]
  have h57 : (b ≤ 57#u8) ↔ b.val ≤ 57 := by rw [UScalar.le_equiv, lit]
  have h97 : (97#u8 ≤ b) ↔ 97 ≤ b.val := by rw [UScalar.le_equiv, lit]
  have h102 : (b ≤ 102#u8) ↔ b.val ≤ 102 := by rw [UScalar.le_equiv, lit]
  obtain ⟨fmtStr, hfmt, _⟩ := hh.format_total ()
  have herr : (do let a ← core.fmt.Arguments.from_str (b3sum_api.toStr "Invalid hex")
                  let s ← alloc.fmt.format a
                  let s1 ← core.hint.must_use s
                  ok (core.result.Result.Err (err.Error.Msg s1))) =
      ok (core.result.Result.Err (err.Error.Msg fmtStr) : core.result.Result U8 err.Error) := by
    let uArg : core.fmt.Arguments := ()
    have h1 : core.fmt.Arguments.from_str (b3sum_api.toStr "Invalid hex") = ok uArg := rfl
    have h2 : rt.format_args uArg = ok fmtStr := hfmt
    simp only [h1, bind_ok, alloc.fmt.format, h2, core.hint.must_use]
  constructor
  · intro n hn
    unfold decodeLowerHex at hn
    by_cases hd : 48 ≤ b.val ∧ b.val ≤ 57
    · simp only [hd, and_self, ↓reduceIte, Option.some.injEq] at hn
      obtain ⟨r, hr_ok, hr_v, hr_ge⟩ := Checked.succeeds (UScalar.sub_spec (x := b) (y := 48#u8)
        (by rw [lit]; omega))
      have hr_w : Std.lift (Std.U8.wrapping_sub b 48#u8) = ok r :=
        congrArg ok (wrapSub _ _ _ hr_ge hr_v)
      rw [lit] at hr_v
      refine ⟨r, ?_, by omega, by omega⟩
      simp only [check.hex_half_byte, h48.mpr hd.1, h57.mpr hd.2, ↓reduceIte, bind_ok,
                 And.intro hr_ok hr_w]
    · simp only [hd, ↓reduceIte] at hn
      by_cases hl : 97 ≤ b.val ∧ b.val ≤ 102
      · simp only [hl, and_self, ↓reduceIte, Option.some.injEq] at hn
        obtain ⟨i, hi_ok, hi_v, hi_ge⟩ := Checked.succeeds (UScalar.sub_spec (x := b) (y := 97#u8)
          (by rw [lit]; omega))
        have hi_w : Std.lift (Std.U8.wrapping_sub b 97#u8) = ok i :=
          congrArg ok (wrapSub _ _ _ hi_ge hi_v)
        rw [lit] at hi_v
        obtain ⟨i1, hi1_ok, hi1_v⟩ := Checked.succeeds (UScalar.add_spec (x := i) (y := 10#u8)
          (by rw [hi_v, lit, UScalar.max, UScalarTy.U8_numBits_eq]; omega))
        have hi1_w : Std.lift (Std.U8.wrapping_add i 10#u8) = ok i1 :=
          congrArg ok (wrapAdd _ _ _ hi1_v)
        rw [lit] at hi1_v
        have hgt57 : ¬ (b ≤ 57#u8) := fun h => by have := h57.mp h; omega
        refine ⟨i1, ?_, by omega, by omega⟩
        simp only [check.hex_half_byte, h48.mpr (by omega), hgt57, h97.mpr hl.1, h102.mpr hl.2,
                   ↓reduceIte, bind_ok, And.intro hi_ok hi_w, And.intro hi1_ok hi1_w]
      · simp only [hl, ↓reduceIte] at hn; cases hn
  · intro hn
    unfold decodeLowerHex at hn
    have hnd : ¬ (48 ≤ b.val ∧ b.val ≤ 57) := by intro h; simp [h] at hn
    have hnl : ¬ (97 ≤ b.val ∧ b.val ≤ 102) := by intro h; simp [hnd, h] at hn
    refine ⟨err.Error.Msg fmtStr, ?_⟩
    unfold check.hex_half_byte
    by_cases h1 : 48#u8 ≤ b <;> by_cases h2 : b ≤ 57#u8 <;>
      by_cases h3 : 97#u8 ≤ b <;> by_cases h4 : b ≤ 102#u8
    all_goals first
      | (exfalso; exact hnd ⟨h48.mp h1, h57.mp h2⟩)
      | (exfalso; exact hnl ⟨h97.mp h3, h102.mp h4⟩)
      | simp only [h1, h2, h3, h4, ↓reduceIte, herr]

/-! ### `check::emit_checked_result` soundness & completeness -/

/-- **Theorem (`B3sumVerify.emit_checked_result_match_quiet`):** When `res = Ok h`, `expected = h`,
    and `--quiet` (`Command::Check true`) is set, `emit_checked_result` returns `Ok true` without
    writing any bytes to `out`! -/
theorem emit_checked_result_match_quiet [rt : B3sumRuntime]
    (hb : Blake3Contract rt) (hh : HostContract rt)
    (display : Str) (expected : blake3_servil_core.Hash) (a : Args) (hcmd : a.command = .Check true)
    (out : output.OutBuf) :
    check.emit_checked_result display expected (.Ok expected) a out = ok (.Ok true, out) := by
  obtain ⟨safe, hsafe⟩ := hh.escape_total display false
  have hq : Args.quiet a = ok true := by rw [args_quiet_exact, hcmd]
  simp only [check.emit_checked_result, output.escape_terminal_text, hsafe, bind_ok,
             blake3_servil_core.Hash.Insts.CoreCmpPartialEqHash.eq, hb.hash_eq_exact,
             decide_true, ↓reduceIte, hq]

/-- **Theorem (`B3sumVerify.emit_checked_result_match_verbose`):** When `res = Ok h`, `expected = h`,
    and `--quiet` is NOT set, `emit_checked_result` appends `safe_display ++ ": OK\n"` and returns
    `Ok true` (assuming `out` has room and stdout succeeds). -/
theorem emit_checked_result_match_verbose [rt : B3sumRuntime]
    (hb : Blake3Contract rt) (hh : HostContract rt)
    (display : Str) (expected : blake3_servil_core.Hash) (a : Args) (hcmd : a.command = .Check false)
    (out : output.OutBuf) (hp : out.poisoned = false) (hfl : out.flush_each_line = false)
    (hEsc : ∃ s : Str, rt.escape_terminal_text display false = ok (.Borrowed s) ∧
      out.buf.val.length + s.val.length + 5 ≤ 32768)
    (hw : ∀ s : S U8, rt.write_all_stdout s = ok (s.len, .Ok ())) :
    ∃ (s : Str) (out' : output.OutBuf),
      rt.escape_terminal_text display false = ok (.Borrowed s) ∧
      check.emit_checked_result display expected (.Ok expected) a out = ok (.Ok true, out') ∧
      out'.buf.val = out.buf.val ++ s.val ++ [58#u8, 32#u8, 79#u8, 75#u8, 10#u8] := by
  obtain ⟨s, hs_ok, hs_fit⟩ := hEsc
  have hq : Args.quiet a = ok false := by rw [args_quiet_exact, hcmd]
  obtain ⟨out1, hw1, hbuf1, hp1, hfl1, _⟩ := outbuf_write_bytes_buffered hh out hp s (by omega)
  let okTag : Slice U8 := (Std.Array.make 5#usize [58#u8, 32#u8, 79#u8, 75#u8, 10#u8]).to_slice
  have hok_val : okTag.val = [58#u8, 32#u8, 79#u8, 75#u8, 10#u8] := by
    simp [okTag, Std.Array.make_val]
  obtain ⟨out2, hw2, hbuf2, hp2, hfl2, _⟩ :=
    outbuf_write_bytes_buffered hh out1 hp1 okTag (by rw [hbuf1, List.length_append, hok_val]; simp; omega)
  obtain ⟨out3, hfin, _, _, _, hkeep⟩ := outbuf_finish_line_exact hh out2 hp2 hw
  have hout3 : out3 = out2 := hkeep (by rw [hfl2, hfl1, hfl])
  rw [hout3] at hfin
  refine ⟨s, out2, hs_ok, ?_, by rw [hbuf2, hbuf1, hok_val]⟩
  let sSl : Slice U8 := s
  have hw1' : output.OutBuf.write_bytes out sSl = ok (.Ok (), out1) := hw1
  have hs_bytes : core.str.Str.as_bytes s = ok sSl := rfl
  simp only [check.emit_checked_result, output.escape_terminal_text, hs_ok, bind_ok,
             blake3_servil_core.Hash.Insts.CoreCmpPartialEqHash.eq, hb.hash_eq_exact,
             decide_true, ↓reduceIte, hq, Bool.false_eq_true,
             alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref, hs_bytes,
             hw1', uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.lift]
  rw [show (Std.Array.make 5#usize [58#u8, 32#u8, 79#u8, 75#u8, 10#u8]).to_slice = okTag from rfl, hw2]
  simp only [bind_ok, uncurry_apply_pair, hfin]

/-- **Theorem (`B3sumVerify.emit_checked_result_mismatch`):** Whenever `res = Ok found` with
    `expected ≠ found`, `emit_checked_result` NEVER accepts (`Ok true`) — it ALWAYS emits
    `safe_display ++ ": FAILED\n"` (even under `--quiet`!) and returns `Ok false`. -/
theorem emit_checked_result_mismatch [rt : B3sumRuntime]
    (hb : Blake3Contract rt) (hh : HostContract rt)
    (display : Str) (expected found : blake3_servil_core.Hash) (hne : expected ≠ found)
    (a : Args) (out : output.OutBuf) (hp : out.poisoned = false) (hfl : out.flush_each_line = false)
    (hEsc : ∃ s : Str, rt.escape_terminal_text display false = ok (.Borrowed s) ∧
      out.buf.val.length + s.val.length + 9 ≤ 32768)
    (hw : ∀ s : S U8, rt.write_all_stdout s = ok (s.len, .Ok ())) :
    ∃ (s : Str) (out' : output.OutBuf),
      rt.escape_terminal_text display false = ok (.Borrowed s) ∧
      check.emit_checked_result display expected (.Ok found) a out = ok (.Ok false, out') ∧
      out'.buf.val = out.buf.val ++ s.val ++
        [58#u8, 32#u8, 70#u8, 65#u8, 73#u8, 76#u8, 69#u8, 68#u8, 10#u8] := by
  obtain ⟨s, hs_ok, hs_fit⟩ := hEsc
  obtain ⟨out1, hw1, hbuf1, hp1, hfl1, _⟩ := outbuf_write_bytes_buffered hh out hp s (by omega)
  let failTag : Slice U8 :=
    (Std.Array.make 9#usize [58#u8, 32#u8, 70#u8, 65#u8, 73#u8, 76#u8, 69#u8, 68#u8, 10#u8]).to_slice
  have hfail_val : failTag.val = [58#u8, 32#u8, 70#u8, 65#u8, 73#u8, 76#u8, 69#u8, 68#u8, 10#u8] := by
    simp [failTag, Std.Array.make_val]
  obtain ⟨out2, hw2, hbuf2, hp2, hfl2, _⟩ :=
    outbuf_write_bytes_buffered hh out1 hp1 failTag (by rw [hbuf1, List.length_append, hfail_val]; simp; omega)
  obtain ⟨out3, hfin, _, _, _, hkeep⟩ := outbuf_finish_line_exact hh out2 hp2 hw
  have hout3 : out3 = out2 := hkeep (by rw [hfl2, hfl1, hfl])
  rw [hout3] at hfin
  have hdec : decide (expected = found) = false := decide_eq_false hne
  refine ⟨s, out2, hs_ok, ?_, by rw [hbuf2, hbuf1, hfail_val]⟩
  let sSl : Slice U8 := s
  have hw1' : output.OutBuf.write_bytes out sSl = ok (.Ok (), out1) := hw1
  have hs_bytes : core.str.Str.as_bytes s = ok sSl := rfl
  simp only [check.emit_checked_result, output.escape_terminal_text, hs_ok, bind_ok,
             blake3_servil_core.Hash.Insts.CoreCmpPartialEqHash.eq, hb.hash_eq_exact,
             hdec, Bool.false_eq_true, ↓reduceIte,
             alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref, hs_bytes,
             hw1', uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.lift]
  rw [show (Std.Array.make 9#usize [58#u8, 32#u8, 70#u8, 65#u8, 73#u8, 76#u8, 69#u8, 68#u8, 10#u8]).to_slice =
        failTag from rfl, hw2]
  simp only [bind_ok, uncurry_apply_pair, hfin]

private theorem string_to_slice_ok (s : String) (h : s.toUTF8.size ≤ 32768) :
    ∃ sl : Slice U8, stringToSlice s = ok sl ∧ sl.val.length = s.toUTF8.size := by
  have hmax : 32768 ≤ Usize.max := by
    have := usize_max_ge
    simpa [Usize.max, UScalar.max, Usize.numBits, UScalarTy.Usize_numBits_eq] using Nat.le_trans (by omega) this
  have hl : (s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)).length ≤ Usize.max := by
    rw [List.length_map]; change s.toUTF8.size ≤ Usize.max; omega
  refine ⟨.from (s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)) hl, ?_, ?_⟩
  · simp only [stringToSlice, hl, ↓reduceDIte]
  · rw [Slice.from_val, List.length_map]; rfl

/-- **Theorem (`B3sumVerify.emit_checked_result_err_never_accepts`):** Whenever hashing a file
    returns `Err e`, `emit_checked_result` NEVER returns `Ok true` — it either reports `Ok false`
    or propagates an `OutBuf` write error `Err e'`. -/
theorem emit_checked_result_err_never_accepts [rt : B3sumRuntime] (hh : HostContract rt)
    (display : Str) (expected : blake3_servil_core.Hash) (e : err.Error) (a : Args)
    (out : output.OutBuf) (hp : out.poisoned = false)
    (hfmt_small : ∀ msg : core.fmt.Arguments, ∃ s, rt.format_args msg = ok s ∧
      out.buf.val.length + s.toUTF8.size ≤ 32768)
    (hw : ∀ s : S U8, rt.write_all_stdout s = ok (s.len, .Ok ())) :
    ∃ out', check.emit_checked_result display expected (.Err e) a out = ok (.Ok false, out') := by
  obtain ⟨safeD, hsafeD⟩ := hh.escape_total display false
  have hts : alloc.string.ToString.Blanket.to_string err.Error.Insts.CoreFmtDisplay e = ok "error" := rfl
  obtain ⟨sErr, hsErr_ok, _⟩ := string_to_slice_ok "error" (by
    have _ := (String.ofList, Char.ofNat, @List.cons Char, @List.nil Char)
    decide)
  let sErrStr : Str := sErr
  have hsErr : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref "error" = ok sErrStr := hsErr_ok
  obtain ⟨safeE, hsafeE⟩ := hh.escape_total sErrStr false
  let fmtArg : core.fmt.Arguments := ()
  let rtArg : core.fmt.rt.Argument := ()
  obtain ⟨msgStr, hmsg_ok, hmsg_fit⟩ := hfmt_small fmtArg
  obtain ⟨msgSlice, hmsg_sl, hmsg_len⟩ := string_to_slice_ok msgStr (by omega)
  have hmsg_bytes : alloc.string.String.as_bytes msgStr = ok msgSlice := hmsg_sl
  obtain ⟨out1, hw1, _, hp1, _, _⟩ :=
    outbuf_write_bytes_buffered hh out hp msgSlice (by rw [hmsg_len]; exact hmsg_fit)
  obtain ⟨out2, hfin, _, _, _, _⟩ := outbuf_finish_line_exact hh out1 hp1 hw
  have hnew_disp : ∀ (inst : core.fmt.Display (alloc.borrow.Cow Str String))
      (v : alloc.borrow.Cow Str String),
      core.fmt.rt.Argument.new_display inst v = ok rtArg := fun _ _ => rfl
  have hargs_new : ∀ {n m : Usize} (p : Std.Array U8 n) (a : Std.Array core.fmt.rt.Argument m),
      core.fmt.Arguments.new p a = ok fmtArg := fun _ _ => rfl
  refine ⟨out2, ?_⟩
  simp only [check.emit_checked_result, output.escape_terminal_text, hsafeD, bind_ok,
             hts, hsErr, hsafeE, hnew_disp, hargs_new,
             alloc.fmt.format, hmsg_ok, core.hint.must_use, hmsg_bytes, hw1, uncurry_apply_pair,
             core.result.Result.Insts.CoreOpsTry.branch, hfin]

/-- **Theorem (`B3sumVerify.end_to_end_hash_and_check_c2sp`):** Capstone end-to-end theorem
    linking `b3sum`'s actual hashing dispatch (`hash_slice_32`) directly to `--check` verification
    (`emit_checked_result`) and the definitive C2SP `Blake3.lean` specification:
    under `--check --quiet`, `b3sum` returns `Ok true` **IF AND ONLY IF** `expected` equals
    the exact 32-byte C2SP `Blake3` digest of `input` (in Plain, Keyed, OR DeriveKey mode,
    whether hashed serially OR multithreaded)! -/
theorem end_to_end_hash_and_check_c2sp [rt : B3sumRuntime]
    (hb : Blake3Contract rt) (hh : HostContract rt)
    (mode : blake3_servil_core.Mode) (input : S U8)
    (display : Str) (expected : blake3_servil_core.Hash)
    (a : Args) (hcmd : a.command = .Check true)
    (out : output.OutBuf) (hp : out.poisoned = false) (hfl : out.flush_each_line = false)
    (hEsc : ∃ s : Str, rt.escape_terminal_text display false = ok (.Borrowed s) ∧
      out.buf.val.length + s.val.length + 9 ≤ 32768)
    (hw : ∀ s : S U8, rt.write_all_stdout s = ok (s.len, .Ok ())) :
    ∃ (accepted : Bool) (out' : output.OutBuf),
      (do let found ← hash_slice_32 mode input
          check.emit_checked_result display expected (.Ok found) a out) = ok (.Ok accepted, out') ∧
      (accepted = true ↔ expected.val.map byte = c2spDigest mode input.val) := by
  obtain ⟨found, hfound_ok, hfound_c2sp⟩ := hash_slice_32_c2sp hb hh mode input
  by_cases heq : expected = found
  · subst heq
    refine ⟨true, out, ?_, by simp [hfound_c2sp]⟩
    rw [hfound_ok, bind_ok]
    exact emit_checked_result_match_quiet hb hh display expected a hcmd out
  · obtain ⟨_, out', _, hmis, _⟩ :=
      emit_checked_result_mismatch hb hh display expected found heq a out hp hfl hEsc hw
    have hbytes_ne : expected.val.map byte ≠ c2spDigest mode input.val := by
      rw [← hfound_c2sp]
      intro hmap; apply heq; apply Std.Array.ext
      exact (List.map_injective_iff.mpr fun (x y : U8) hxy => by
        have := congrArg u8of hxy; simpa only [u8of_byte] using this) hmap
    refine ⟨false, out', ?_, by simp [hbytes_ne]⟩
    rw [hfound_ok, bind_ok]; exact hmis

/-- **Theorem (`B3sumVerify.check_is_stdin_role_exact`):** `check::is_stdin_role`
    returns `true` iff the input role is `StdinDash` or `StdinStreamAlias`,
    and `false` for `Path`. -/
theorem check_is_stdin_role_exact (role : file_end.InputRole) :
    check.is_stdin_role role = ok (match role with
      | .StdinDash => true
      | .StdinStreamAlias => true
      | .Path => false) := by
  cases role <;> rfl

/-- **Theorem (`B3sumVerify.parsed_check_line_display_escaped`):** When
    `escaped_display = some s`, `ParsedCheckLine::display_str` returns `stringToSlice s`. -/
theorem parsed_check_line_display_escaped (p : check.ParsedCheckLine) (s : String)
    (hesc : p.escaped_display = some s) (hfit : s.toUTF8.size ≤ Usize.max) :
    ∃ sl : Str, check.ParsedCheckLine.display_str p = ok sl ∧
      sl.val = s.toUTF8.data.toList.map u8of := by
  have hlen : (s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)).length ≤ Usize.max := by
    rw [List.length_map]; exact hfit
  let sl : Str := Slice.from (s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)) hlen
  have hs : stringToSlice s = ok sl := by
    unfold stringToSlice; rw [dite_eq_left hlen]
    rfl
  refine ⟨sl, ?_, Slice.from_val _ _⟩
  simp only [check.ParsedCheckLine.display_str, hesc, core.option.Option.as_deref,
             alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, hs, bind_ok,
             core.option.Option.unwrap_or_else]

/-- **Theorem (`B3sumVerify.parsed_check_line_display_plain`):** When
    `escaped_display = none`, `ParsedCheckLine::display_str` returns `stringToSlice p.file_path`. -/
theorem parsed_check_line_display_plain (p : check.ParsedCheckLine)
    (hnone : p.escaped_display = none) (hfit : p.file_path.toUTF8.size ≤ Usize.max) :
    ∃ sl : Str, check.ParsedCheckLine.display_str p = ok sl ∧
      sl.val = p.file_path.toUTF8.data.toList.map u8of := by
  have hlen : (p.file_path.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)).length ≤ Usize.max := by
    rw [List.length_map]; exact hfit
  let sl : Str := Slice.from (p.file_path.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)) hlen
  have hs : stringToSlice p.file_path = ok sl := by
    unfold stringToSlice; rw [dite_eq_left hlen]
    rfl
  have hts : std.path.Path.to_str p.file_path = ok (some sl) := by
    unfold std.path.Path.to_str; rw [dite_eq_left hlen]
  refine ⟨sl, ?_, Slice.from_val _ _⟩
  simp only [check.ParsedCheckLine.display_str, hnone, core.option.Option.as_deref,
             core.option.Option.unwrap_or_else,
             check.ParsedCheckLine.display_str.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Str.call_once,
             std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref, hts,
             core.option.Option.expect, bind_ok, ofOption]

end B3sumVerify
