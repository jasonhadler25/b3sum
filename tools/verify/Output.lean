import Dispatch

/-! Verification of `b3sum::output`:
    - `is_terminal_hazard`: exact C0/DEL/C1/Unicode-bidi control classifier.
    - `OutBuf`: accessors, permanent write/flush refusal once poisoned (zero duplicate prefix
      emission after fatal stdout failure), exact buffering, 32 KiB bypass, and line-flushing.
    - `write_hash_text`: exact C2SP lowercase ASCII hex encoding of `blake3::Hash` into `OutBuf`. -/
open Aeneas Aeneas.Std Result b3sum_api Checked
namespace B3sumVerify

/-! ### Terminal hazard classifier (`output::is_terminal_hazard`) -/

/-- Specification predicate for terminal-injection / bidirectional-override hazard code points. -/
def isHazardCodePoint (cp : Nat) : Bool :=
  cp < 0x20 || cp == 0x7f || (0x80 ≤ cp && cp ≤ 0x9f) ||
  cp == 0x061C || cp == 0x200E || cp == 0x200F ||
  (0x202A ≤ cp && cp ≤ 0x202E) || (0x2066 ≤ cp && cp ≤ 0x2069)

/-- **Theorem (`B3sumVerify.is_terminal_hazard_exact`):** `output::is_terminal_hazard` matches
    the exact C0/DEL/C1/Unicode-bidi specification for every Unicode scalar value `ch : Char`. -/
theorem is_terminal_hazard_exact [B3sumRuntime] (ch : Char) :
    output.is_terminal_hazard ch = ok (isHazardCodePoint ch.toNat) := by
  have hcp_ex : ∃ cp : U32, U32.Insts.CoreConvertFromChar.from ch = ok cp ∧ cp.val = ch.toNat :=
    ⟨⟨BitVec.ofNat 32 ch.toNat⟩, rfl, by
      change (BitVec.ofNat 32 ch.toNat).toNat = ch.toNat
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ch.val.toBitVec.isLt⟩
  obtain ⟨cp, hfrom, hcp_val⟩ := hcp_ex
  have hri : core.ops.range.RangeInclusive.new 128#u32 159#u32 = ok ⟨128#u32, 159#u32, false⟩ := rfl
  have hcont :
      core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU32
        core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 ⟨128#u32, 159#u32, false⟩ cp =
      ok (decide (128 ≤ ch.toNat) && decide (ch.toNat ≤ 159)) := by
    simp only [core.ops.range.RangeInclusive.contains, Bool.false_eq_true, ↓reduceIte,
               core.cmp.impls.PartialOrdU32.le, bind_ok, hcp_val, lit]
  unfold output.is_terminal_hazard isHazardCodePoint
  rw [hfrom, bind_ok]
  by_cases h1 : cp < 32#u32
  · have hv : ch.toNat < 32 := by have := (UScalar.lt_equiv ..).mp h1; rw [hcp_val, lit] at this; exact this
    simp [h1, hv]
  · have hv1 : ¬ ch.toNat < 32 := by
      intro hc; apply h1; exact (UScalar.lt_equiv ..).mpr (by rw [hcp_val, lit]; exact hc)
    simp only [h1, ↓reduceIte]
    by_cases h2 : cp = 127#u32
    · have hv2 : ch.toNat = 127 := by have := congrArg UScalar.val h2; rw [hcp_val, lit] at this; exact this
      simp [h2, hv2]
    · have hv2 : ch.toNat ≠ 127 := by
        intro hc; apply h2; apply UScalar.eq_of_val_eq; rw [hcp_val, lit, hc]
      simp only [h2, ↓reduceIte, hri, bind_ok, hcont]
      by_cases h3 : 128 ≤ ch.toNat ∧ ch.toNat ≤ 159
      · have hb3 : (decide (128 ≤ ch.toNat) && decide (ch.toNat ≤ 159)) = true := by simp [h3.1, h3.2]
        rw [hb3]; simp
      · have hb3 : (decide (128 ≤ ch.toNat) && decide (ch.toNat ≤ 159)) = false := by
          by_cases ha : 128 ≤ ch.toNat <;> by_cases hb : ch.toNat ≤ 159 <;> simp_all
        rw [hb3]; simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · have hv : ch.toNat = 1564 := by rw [← hcp_val]; rfl
          simp [hv]
        · have hv : ch.toNat = 8206 := by rw [← hcp_val]; rfl
          simp [hv]
        · have hv : ch.toNat = 8207 := by rw [← hcp_val]; rfl
          simp [hv]
        · rename_i hne1 hne2 hne3
          have he1 : ch.toNat ≠ 1564 := fun h => hne1 (by apply UScalar.eq_of_val_eq; rw [hcp_val, h]; rfl)
          have he2 : ch.toNat ≠ 8206 := fun h => hne2 (by apply UScalar.eq_of_val_eq; rw [hcp_val, h]; rfl)
          have he3 : ch.toNat ≠ 8207 := fun h => hne3 (by apply UScalar.eq_of_val_eq; rw [hcp_val, h]; rfl)
          have hle1 : (8234#u32 ≤ cp) ↔ 8234 ≤ ch.toNat := by rw [UScalar.le_equiv, lit, hcp_val]
          have hle2 : (cp ≤ 8238#u32) ↔ ch.toNat ≤ 8238 := by rw [UScalar.le_equiv, lit, hcp_val]
          have hle3 : (8294#u32 ≤ cp) ↔ 8294 ≤ ch.toNat := by rw [UScalar.le_equiv, lit, hcp_val]
          have hle4 : (cp ≤ 8297#u32) ↔ ch.toNat ≤ 8297 := by rw [UScalar.le_equiv, lit, hcp_val]
          simp only [hle1, hle2, hle3, hle4, hv1]
          by_cases a : 8234 ≤ ch.toNat <;> by_cases b : ch.toNat ≤ 8238 <;>
            by_cases c : 8294 ≤ ch.toNat <;> by_cases d : ch.toNat ≤ 8297 <;>
            simp [a, b, c, d, hv2, he1, he2, he3]

/-- **Theorem (`B3sumVerify.ascii_printable_safe`):** Every printable ASCII character
    (`0x20 ..= 0x7e`) is classified as non-hazardous by `output::is_terminal_hazard`. -/
theorem ascii_printable_safe [B3sumRuntime] (ch : Char)
    (hlo : 0x20 ≤ ch.toNat) (hhi : ch.toNat ≤ 0x7e) :
    output.is_terminal_hazard ch = ok false := by
  rw [is_terminal_hazard_exact]; unfold isHazardCodePoint; simp; omega

/-! ### `OutBuf` buffering, flushing, and fatal-error poisoning safety -/

/-- **Theorem (`B3sumVerify.outbuf_accessors_exact`):** `OutBuf::{wrote_any, is_line_flushed, is_poisoned}`
    return their exact struct fields. -/
theorem outbuf_accessors_exact [B3sumRuntime] (ob : output.OutBuf) :
    output.OutBuf.impl.wrote_any ob = ok ob.wrote_any ∧
    output.OutBuf.is_line_flushed ob = ok ob.flush_each_line ∧
    output.OutBuf.is_poisoned ob = ok ob.poisoned :=
  ⟨rfl, rfl, rfl⟩

/-- **Theorem (`B3sumVerify.outbuf_poisoned_refuses_flush`):** Once `OutBuf.poisoned = true`,
    `OutBuf::flush` always fails with `Err` and leaves `ob` completely unchanged (never re-emits
    buffered bytes). -/
theorem outbuf_poisoned_refuses_flush [rt : B3sumRuntime] (hh : HostContract rt)
    (ob : output.OutBuf) (hp : ob.poisoned = true) :
    ∃ e, output.OutBuf.flush ob = ok (.Err e, ob) := by
  obtain ⟨e, he⟩ := (hh.check_poison_exact ob).2 hp
  refine ⟨e, ?_⟩
  simp [output.OutBuf.flush, output.OutBuf.check_poison, he,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

/-- **Theorem (`B3sumVerify.outbuf_poisoned_refuses_write`):** Once `OutBuf.poisoned = true`,
    `OutBuf::write_bytes` always fails with `Err` and leaves `ob` completely unchanged. -/
theorem outbuf_poisoned_refuses_write [rt : B3sumRuntime] (hh : HostContract rt)
    (ob : output.OutBuf) (hp : ob.poisoned = true) (data : S U8) :
    ∃ e, output.OutBuf.write_bytes ob data = ok (.Err e, ob) := by
  obtain ⟨e, he⟩ := (hh.check_poison_exact ob).2 hp
  refine ⟨e, ?_⟩
  simp [output.OutBuf.write_bytes, output.OutBuf.check_poison, he,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

/-- **Theorem (`B3sumVerify.outbuf_flush_ok`):** On an unpoisoned `OutBuf`, if `write_all_stdout`
    succeeds, `OutBuf::flush` clears `buf`, stays unpoisoned, and records `wrote_any` iff bytes were written. -/
theorem outbuf_flush_ok [rt : B3sumRuntime] (hh : HostContract rt)
    (ob : output.OutBuf) (hp : ob.poisoned = false)
    (hw : ∀ s : S U8, rt.write_all_stdout s = ok (s.len, .Ok ())) :
    ∃ ob', output.OutBuf.flush ob = ok (.Ok (), ob') ∧
      ob'.buf.val = [] ∧ ob'.poisoned = false ∧ ob'.flush_each_line = ob.flush_each_line ∧
      ob'.wrote_any = (decide (0 < ob.buf.val.length) || ob.wrote_any) := by
  have hcp := (hh.check_poison_exact ob).1 hp
  by_cases hemp : ob.buf.val.length = 0
  · have his : alloc.vec.Vec.is_empty ob.buf = ok true := by
      simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hemp]
    have hnil : ob.buf.val = [] := List.eq_nil_of_length_eq_zero hemp
    refine ⟨ob, ?_, hnil, hp, rfl, by simp [hemp]⟩
    simp only [output.OutBuf.flush, output.OutBuf.check_poison, hcp, bind_ok,
               core.result.Result.Insts.CoreOpsTry.branch, his, ↓reduceIte]
  · have his : alloc.vec.Vec.is_empty ob.buf = ok false := by
      simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hemp]
    have hpos : (alloc.vec.Vec.deref ob.buf).len > 0#usize :=
      (UScalar.lt_equiv ..).mpr (by rw [lit, Slice.len_val]; simp [alloc.vec.Vec.deref]; omega)
    refine ⟨{ ob with buf := alloc.vec.Vec.new U8, wrote_any := true }, ?_, rfl, hp, rfl,
            by simp [show 0 < ob.buf.val.length by omega]⟩
    simp only [output.OutBuf.flush, output.OutBuf.check_poison, hcp, bind_ok,
               core.result.Result.Insts.CoreOpsTry.branch, his, Bool.false_eq_true, ↓reduceIte,
               output.write_all_stdout, hw, uncurry_apply_pair, hpos, alloc.vec.Vec.clear]

/-- **Theorem (`B3sumVerify.outbuf_flush_err_poisons`):** On a non-empty unpoisoned `OutBuf`,
    if `write_all_stdout` returns an I/O error, `OutBuf::flush` clears `buf` and latches
    `poisoned = true` so already-delivered bytes are never duplicated on later calls. -/
theorem outbuf_flush_err_poisons [rt : B3sumRuntime] (hh : HostContract rt)
    (ob : output.OutBuf) (hp : ob.poisoned = false) (hne : 0 < ob.buf.val.length)
    (w : Usize) (e : core.io.error.Error)
    (hw : rt.write_all_stdout (alloc.vec.Vec.deref ob.buf) = ok (w, .Err e)) :
    ∃ ob', output.OutBuf.flush ob = ok (.Err e, ob') ∧
      ob'.buf.val = [] ∧ ob'.poisoned = true ∧
      ob'.wrote_any = (if 0 < w.val then true else ob.wrote_any) := by
  have hcp := (hh.check_poison_exact ob).1 hp
  have his : alloc.vec.Vec.is_empty ob.buf = ok false := by
    have hne' : ob.buf.val.length ≠ 0 := by omega
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hne']
  have hgt_iff : (w > 0#usize) ↔ 0 < w.val := by
    change (0#usize < w) ↔ 0 < w.val; rw [UScalar.lt_equiv, lit]
  refine ⟨{ ob with buf := alloc.vec.Vec.new U8, poisoned := true,
                    wrote_any := if 0 < w.val then true else ob.wrote_any }, ?_, rfl, rfl, rfl⟩
  simp only [output.OutBuf.flush, output.OutBuf.check_poison, hcp, bind_ok,
             core.result.Result.Insts.CoreOpsTry.branch, his, Bool.false_eq_true, ↓reduceIte,
             output.write_all_stdout, hw, uncurry_apply_pair, hgt_iff, alloc.vec.Vec.clear]
  split <;> simp only [bind_ok]

private theorem list_clone_u8 (l : List U8) :
    List.clone core.clone.CloneU8.clone l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp [List.clone, List.mapM_with_length, liftFun1, core.clone.impls.CloneU8.clone] at ih ⊢
    rw [ih]; simp [Std.bind_tc_eq, Functor.map, bind_ok]

private theorem vec_extend_from_slice_u8 (v : alloc.vec.Vec U8) (s : S U8)
    (hfit : v.val.length + s.val.length ≤ UScalar.max .Usize) :
    ∃ v', alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok v' ∧
      v'.val = v.val ++ s.val := by
  have hle : v.length + s.length ≤ Usize.max := by
    simpa [alloc.vec.Vec.length, Slice.length, Usize.max, UScalar.max, Usize.numBits, UScalarTy.Usize_numBits_eq] using hfit
  have hle' : (v.val ++ s.val).length ≤ Usize.max := by rw [List.length_append]; exact hle
  refine ⟨alloc.vec.Vec.from (v.val ++ s.val) hle', ?_, by simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]⟩
  simp only [alloc.vec.Vec.extend_from_slice, hle, ↓reduceDIte]
  change (do let s' ← List.clone core.clone.CloneU8.clone s.val; ok _) = _
  rw [list_clone_u8, Std.bind_tc_eq, bind_ok]

private theorem out_buf_cap_val : ∃ c : Usize, output.OUT_BUF_CAP = ok c ∧ c.val = 32768 := by
  obtain ⟨c, hc_ok, hc_v⟩ := Checked.succeeds (UScalar.mul_spec (x := 32#usize) (y := 1024#usize)
    (by rw [lit, lit]; have := usize_max_ge; omega))
  rw [lit, lit] at hc_v
  exact ⟨c, by unfold output.OUT_BUF_CAP; exact hc_ok, hc_v⟩

/-- **Theorem (`B3sumVerify.outbuf_write_bytes_buffered`):** When `ob.buf.len + data.len ≤ 32768`
    on an unpoisoned `OutBuf`, `OutBuf::write_bytes` appends `data` directly to `ob.buf` without
    syscalls or poisoning, identically in `dev` and `release`. -/
theorem outbuf_write_bytes_buffered [rt : B3sumRuntime] (hh : HostContract rt)
    (ob : output.OutBuf) (hp : ob.poisoned = false) (data : S U8)
    (hfit : ob.buf.val.length + data.val.length ≤ 32768) :
    ∃ ob', output.OutBuf.write_bytes ob data = ok (.Ok (), ob') ∧
      ob'.buf.val = ob.buf.val ++ data.val ∧ ob'.poisoned = false ∧
      ob'.flush_each_line = ob.flush_each_line ∧ ob'.wrote_any = ob.wrote_any := by
  have hcp := (hh.check_poison_exact ob).1 hp
  obtain ⟨cap, hcap_ok, hcap_v⟩ := out_buf_cap_val
  have hlen1 : ob.buf.len.val = ob.buf.val.length := rfl
  have hlen2 : data.len.val = data.val.length := Slice.len_val data
  obtain ⟨sum, hsum_ok, hsum_v⟩ := Checked.succeeds (UScalar.add_spec (x := ob.buf.len) (y := data.len)
    (by rw [hlen1, hlen2]; have := usize_max_ge; omega))
  have hsum_w : Std.lift (Std.Usize.wrapping_add ob.buf.len data.len) = ok sum :=
    congrArg ok (wrapAdd _ _ _ hsum_v)
  have hnot_gt : ¬ (sum > cap) := by
    intro hgt; have := (UScalar.lt_equiv ..).mp hgt; rw [hcap_v, hsum_v, hlen1, hlen2] at this; omega
  obtain ⟨v', hv'_ok, hv'_val⟩ := vec_extend_from_slice_u8 ob.buf data
    (by have := usize_max_ge; omega)
  refine ⟨{ ob with buf := v' }, ?_, hv'_val, hp, rfl, rfl⟩
  simp only [output.OutBuf.write_bytes, output.OutBuf.check_poison, hcp, bind_ok,
             core.result.Result.Insts.CoreOpsTry.branch,
             And.intro hsum_ok hsum_w, hcap_ok, hnot_gt, ↓reduceIte, hv'_ok]

/-- **Theorem (`B3sumVerify.outbuf_finish_line_exact`):** `OutBuf::finish_line` is a no-op
    when `flush_each_line = false`, and delegates directly to `OutBuf::flush` when `true`. -/
theorem outbuf_finish_line_exact [rt : B3sumRuntime] (hh : HostContract rt)
    (ob : output.OutBuf) (hp : ob.poisoned = false)
    (hw : ∀ s : S U8, rt.write_all_stdout s = ok (s.len, .Ok ())) :
    ∃ ob', output.OutBuf.finish_line ob = ok (.Ok (), ob') ∧
      ob'.poisoned = false ∧ ob'.flush_each_line = ob.flush_each_line ∧
      (ob.flush_each_line = true → ob'.buf.val = []) ∧
      (ob.flush_each_line = false → ob' = ob) := by
  by_cases hf : ob.flush_each_line = true
  · obtain ⟨ob', hfl_ok, hnil, hp', hfe, _⟩ := outbuf_flush_ok hh ob hp hw
    refine ⟨ob', ?_, hp', hfe, fun _ => hnil, fun h => by rw [hf] at h; cases h⟩
    simp only [output.OutBuf.finish_line, hf, ↓reduceIte, hfl_ok, bind_ok, uncurry_apply_pair,
               core.result.Result.Insts.CoreOpsTry.branch]
  · have hf' : ob.flush_each_line = false := Bool.eq_false_iff.mpr hf
    refine ⟨ob, ?_, hp, rfl, (fun h => by rw [hf'] at h; cases h), fun _ => rfl⟩
    simp [output.OutBuf.finish_line, hf']

/-! ### `write_hash_text` -> C2SP lowercase ASCII hex -/

/-- **Theorem (`B3sumVerify.write_hash_text_c2sp`):** For `Command::Hash len seek fmt` with
    `len ≤ 32` and `ob.buf.len + 2 * len ≤ 32768` on an unpoisoned `OutBuf`, `output::write_hash_text`
    appends the exact lowercase ASCII hex encoding of the first `len` bytes of `hash` to `ob.buf`,
    identically in `dev` and `release`. -/
theorem write_hash_text_c2sp [rt : B3sumRuntime]
    (hb : Blake3Contract rt) (hh : HostContract rt)
    (h : blake3_servil_core.Hash) (a : Args) (len seek : U64) (fmt : args.OutputFormat)
    (hcmd : a.command = .Hash len seek fmt) (hlen : len.val ≤ 32)
    (ob : output.OutBuf) (hp : ob.poisoned = false)
    (hfit : ob.buf.val.length + 2 * len.val ≤ 32768) :
    ∃ ob', output.write_hash_text h a ob = ok (.Ok (), ob') ∧
      ob'.poisoned = false ∧
      ob'.buf.val.map byte = ob.buf.val.map byte ++ encodeHex ((h.val.map byte).take len.val) := by
  have hnb := System.Platform.numBits_eq
  have htake_try : ∃ take : Usize,
      Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from len = ok (.Ok take) ∧
      take.val = len.val := by
    refine ⟨⟨BitVec.ofNat _ len.val⟩, ?_, ?_⟩
    · simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar]
      have hle : len.val ≤ UScalar.max .Usize := by have := usize_max_ge; omega
      rw [ite_eq_left hle]
      congr 2; apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq]; change len.val % 2 ^ UScalarTy.Usize.numBits = (BitVec.ofNat _ len.val).toNat
      rw [BitVec.toNat_ofNat]
    · change (BitVec.ofNat UScalarTy.Usize.numBits len.val).toNat = len.val
      rw [BitVec.toNat_ofNat, UScalarTy.Usize_numBits_eq]
      rcases hnb with h32 | h64
      · rw [h32]; exact Nat.mod_eq_of_lt (by omega)
      · rw [h64]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨take, htake_ok, htake_v⟩ := htake_try
  obtain ⟨s, hs_ok, hs_val, hs_len⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := take } h.to_slice (by change take.val ≤ h.to_slice.length; simp [Slice.length, h.property]; omega))
  have hs_arr : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) h { «end» := take } = ok s := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice,
               Slice.index_SliceIndexRangeToUsizeSliceInst, hs_ok]
  obtain ⟨i1, hi1_ok, hi1_v⟩ := Checked.succeeds (UScalar.mul_spec (x := 2#usize) (y := take)
    (by rw [lit, htake_v]; have := usize_max_ge; omega))
  have hi1_w : Std.lift (Std.Usize.wrapping_mul 2#usize take) = ok i1 :=
    congrArg ok (wrapMulAny _ _ _ hi1_v)
  rw [lit, htake_v] at hi1_v
  let hb0 := Std.Array.repeat 64#usize 0#u8
  obtain ⟨⟨s1, back1⟩, hs1_ok, _, hs1_len, hback1⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := i1 } hb0.to_slice (by change i1.val ≤ hb0.to_slice.length; simp [Slice.length, hb0.property]; omega))
  have hs1_arr : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) hb0 { «end» := i1 } =
      ok (s1, fun o => Std.Array.from_slice hb0 (back1 o)) := by
    simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
               Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1_ok]
    exact bind_ok _ _
  have hs_len_eq : s.val.length = len.val := by change s.length = len.val; rw [hs_len]; exact htake_v
  have hs1_len_eq : s1.val.length = 2 * s.val.length := by
    change s1.length = 2 * s.val.length; rw [hs1_len, hs_len_eq]; exact hi1_v
  obtain ⟨s2, hs2_ok, hs2_len, hs2_hex⟩ := hh.encode_hex_exact s s1 hs1_len_eq
  let hb1 := Std.Array.from_slice hb0 (back1 s2)
  have hhb0_val : hb0.val = List.replicate 64 0#u8 := rfl
  have hhb1_val : hb1.val = s2.val ++ List.replicate (64 - 2 * len.val) 0#u8 := by
    have hb_eq := hback1 s2
    have hlen64 : (back1 s2).length = 64 := by
      change (back1 s2).val.length = 64
      rw [hb_eq, List.length_setSlice!, Std.Array.val_to_slice, hb0.property, lit]
    have hfrom : hb1.val = (back1 s2).val := by unfold hb1 Std.Array.from_slice; simp [hlen64]
    rw [hfrom, hb_eq, Std.Array.val_to_slice, List.setSlice!, List.take_zero, List.nil_append,
        hs2_len, hs1_len_eq, hs_len_eq, hb0.property, lit, Nat.sub_zero,
        Nat.min_eq_left (by omega), List.take_of_length_le (by rw [hs2_len, hs1_len_eq, hs_len_eq]),
        hhb0_val, List.drop_replicate, Nat.zero_add]
  obtain ⟨s3, hs3_ok, hs3_val, hs3_len⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := i1 } hb1.to_slice (by change i1.val ≤ hb1.to_slice.length; simp [Slice.length, hb1.property]; omega))
  have hs3_arr : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) hb1 { «end» := i1 } = ok s3 := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice,
               Slice.index_SliceIndexRangeToUsizeSliceInst, hs3_ok]
  have hs3_eq : s3.val = s2.val := by
    rw [hs3_val, List.slice, List.drop_zero, Std.Array.val_to_slice, hhb1_val]
    change (s2.val ++ List.replicate (64 - 2 * len.val) 0#u8).take i1.val = s2.val
    rw [hi1_v, List.take_append_of_le_length (by rw [hs2_len, hs1_len_eq, hs_len_eq]),
        List.take_of_length_le (by rw [hs2_len, hs1_len_eq, hs_len_eq])]
  obtain ⟨ob', hob'_ok, hob'_buf, hob'_p, _, _⟩ :=
    outbuf_write_bytes_buffered hh ob hp s3 (by rw [hs3_eq, hs2_len, hs1_len_eq, hs_len_eq]; exact hfit)
  have hs_take : s.val = h.val.take len.val := by
    rw [hs_val, List.slice, List.drop_zero, Std.Array.val_to_slice]
    change h.val.take take.val = _; rw [htake_v]
  refine ⟨ob', ?_, hob'_p, ?_⟩
  · unfold output.write_hash_text
    rw [(args_len_exact a).1 len seek fmt hcmd, bind_ok, htake_ok, bind_ok]
    simp only [core.result.Result.expect, bind_ok, blake3_servil_core.Hash.as_bytes,
               hb.hash_as_bytes_exact, hs_arr, And.intro hi1_ok hi1_w]
    rw [show Std.Array.repeat 64#usize 0#u8 = hb0 from rfl, hs1_arr, bind_ok]
    simp only [uncurry_apply_pair, output.encode_hex_stack, hs2_ok, bind_ok]
    rw [show Std.Array.from_slice hb0 (back1 s2) = hb1 from rfl, hs3_arr, bind_ok]
    simp only [hob'_ok, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
  · rw [hob'_buf, List.map_append, hs3_eq, hs2_hex, hs_take, List.map_take]

private theorem outbuf_flush_ok_at [rt : B3sumRuntime] (hh : HostContract rt)
    (ob : output.OutBuf) (hp : ob.poisoned = false)
    (hw : rt.write_all_stdout (alloc.vec.Vec.deref ob.buf) = ok ((alloc.vec.Vec.deref ob.buf).len, .Ok ())) :
    ∃ ob', output.OutBuf.flush ob = ok (.Ok (), ob') ∧
      ob'.buf.val = [] ∧ ob'.poisoned = false ∧
      ob'.flush_each_line = ob.flush_each_line ∧
      ob'.wrote_any = (decide (0 < ob.buf.val.length) || ob.wrote_any) := by
  have hcp := (hh.check_poison_exact ob).1 hp
  by_cases hemp : ob.buf.val.length = 0
  · have his : alloc.vec.Vec.is_empty ob.buf = ok true := by
      simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hemp]
    have hnil : ob.buf.val = [] := List.eq_nil_of_length_eq_zero hemp
    refine ⟨ob, ?_, hnil, hp, rfl, by simp [hemp]⟩
    simp only [output.OutBuf.flush, output.OutBuf.check_poison, hcp, bind_ok,
               core.result.Result.Insts.CoreOpsTry.branch, his, ↓reduceIte]
  · have his : alloc.vec.Vec.is_empty ob.buf = ok false := by
      simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hemp]
    have hpos : (alloc.vec.Vec.deref ob.buf).len > 0#usize :=
      (UScalar.lt_equiv ..).mpr (by rw [lit, Slice.len_val]; simp [alloc.vec.Vec.deref]; omega)
    refine ⟨{ ob with buf := alloc.vec.Vec.new U8, wrote_any := true }, ?_, rfl, hp, rfl,
            by simp [show 0 < ob.buf.val.length by omega]⟩
    simp only [output.OutBuf.flush, output.OutBuf.check_poison, hcp, bind_ok,
               core.result.Result.Insts.CoreOpsTry.branch, his, Bool.false_eq_true, ↓reduceIte,
               output.write_all_stdout, hw, uncurry_apply_pair, hpos, alloc.vec.Vec.clear]

/-- **Theorem (`B3sumVerify.outbuf_write_bytes_flush_and_buffer`):** When an unpoisoned
    `OutBuf` overflows `OUT_BUF_CAP` (`buf.len + data.len > 32768`) with `data.len < 32768`,
    and stdout flush succeeds, `OutBuf::write_bytes` flushes the existing buffer first and
    stores `data` as the new buffered prefix (`buf'.val = data.val`, `poisoned = false`). -/
theorem outbuf_write_bytes_flush_and_buffer [rt : B3sumRuntime] (hh : HostContract rt)
    (ob : output.OutBuf) (hp : ob.poisoned = false) (data : S U8)
    (hover : 32768 < ob.buf.val.length + data.val.length)
    (hsmall : data.val.length < 32768)
    (hfit_sum : ob.buf.val.length + data.val.length ≤ UScalar.max .Usize)
    (hw : rt.write_all_stdout (alloc.vec.Vec.deref ob.buf) = ok ((alloc.vec.Vec.deref ob.buf).len, .Ok ())) :
    ∃ ob', output.OutBuf.write_bytes ob data = ok (.Ok (), ob') ∧
      ob'.buf.val = data.val ∧ ob'.poisoned = false ∧
      ob'.flush_each_line = ob.flush_each_line ∧
      ob'.wrote_any = true := by
  have hcp := (hh.check_poison_exact ob).1 hp
  obtain ⟨cap, hcap_ok, hcap_v⟩ := out_buf_cap_val
  have hlen1 : ob.buf.len.val = ob.buf.val.length := rfl
  have hlen2 : data.len.val = data.val.length := Slice.len_val data
  obtain ⟨sum, hsum_ok, hsum_v⟩ := Checked.succeeds (UScalar.add_spec (x := ob.buf.len) (y := data.len)
    (by rw [hlen1, hlen2]; exact hfit_sum))
  have hsum_w : Std.lift (Std.Usize.wrapping_add ob.buf.len data.len) = ok sum :=
    congrArg ok (wrapAdd _ _ _ hsum_v)
  have hgt : sum > cap := (UScalar.lt_equiv ..).mpr (by rw [hcap_v, hsum_v, hlen1, hlen2]; omega)
  have hnot_ge : ¬ (data.len ≥ cap) := by
    intro hge; have := (UScalar.le_equiv ..).mp hge; rw [hcap_v, hlen2] at this; omega
  obtain ⟨ob1, hfl_ok, hob1_buf, hob1_p, hob1_fl, hob1_wa⟩ := outbuf_flush_ok_at hh ob hp hw
  have hbuf_pos : 0 < ob.buf.val.length := by omega
  have hwa1 : ob1.wrote_any = true := by rw [hob1_wa]; simp [hbuf_pos]
  obtain ⟨v', hv'_ok, hv'_val⟩ := vec_extend_from_slice_u8 ob1.buf data
    (by rw [hob1_buf]; simp; have := usize_max_ge; omega)
  refine ⟨{ ob1 with buf := v' }, ?_, by rw [hv'_val, hob1_buf, List.nil_append], hob1_p, hob1_fl, hwa1⟩
  simp only [output.OutBuf.write_bytes, output.OutBuf.check_poison, hcp, bind_ok,
             core.result.Result.Insts.CoreOpsTry.branch,
             And.intro hsum_ok hsum_w, hcap_ok, hgt, ↓reduceIte, hfl_ok, uncurry_apply_pair,
             hnot_ge, hv'_ok]

/-- **Theorem (`B3sumVerify.outbuf_write_bytes_flush_err_poisons`):** When an unpoisoned
    `OutBuf` overflows `OUT_BUF_CAP` and the pre-append `flush` fails with an I/O error `e`,
    `OutBuf::write_bytes` clears `buf`, latches `poisoned = true`, records any partial
    write in `wrote_any`, and returns `Err e`. -/
theorem outbuf_write_bytes_flush_err_poisons [rt : B3sumRuntime] (hh : HostContract rt)
    (ob : output.OutBuf) (hp : ob.poisoned = false) (data : S U8)
    (hover : 32768 < ob.buf.val.length + data.val.length)
    (hne : 0 < ob.buf.val.length)
    (hfit_sum : ob.buf.val.length + data.val.length ≤ UScalar.max .Usize)
    (w : Usize) (e : core.io.error.Error)
    (hw : rt.write_all_stdout (alloc.vec.Vec.deref ob.buf) = ok (w, .Err e)) :
    ∃ ob', output.OutBuf.write_bytes ob data = ok (.Err e, ob') ∧
      ob'.buf.val = [] ∧ ob'.poisoned = true ∧
      ob'.wrote_any = (if 0 < w.val then true else ob.wrote_any) := by
  have hcp := (hh.check_poison_exact ob).1 hp
  obtain ⟨cap, hcap_ok, hcap_v⟩ := out_buf_cap_val
  have hlen1 : ob.buf.len.val = ob.buf.val.length := rfl
  have hlen2 : data.len.val = data.val.length := Slice.len_val data
  obtain ⟨sum, hsum_ok, hsum_v⟩ := Checked.succeeds (UScalar.add_spec (x := ob.buf.len) (y := data.len)
    (by rw [hlen1, hlen2]; exact hfit_sum))
  have hsum_w : Std.lift (Std.Usize.wrapping_add ob.buf.len data.len) = ok sum :=
    congrArg ok (wrapAdd _ _ _ hsum_v)
  have hgt : sum > cap := (UScalar.lt_equiv ..).mpr (by rw [hcap_v, hsum_v, hlen1, hlen2]; omega)
  obtain ⟨ob1, hfl_ok, hob1_buf, hob1_p, hob1_wa⟩ := outbuf_flush_err_poisons hh ob hp hne w e hw
  refine ⟨ob1, ?_, hob1_buf, hob1_p, hob1_wa⟩
  simp only [output.OutBuf.write_bytes, output.OutBuf.check_poison, hcp,
             core.result.Result.Insts.CoreOpsTry.branch,
             And.intro hsum_ok hsum_w, hcap_ok, hgt, ↓reduceIte, hfl_ok, uncurry_apply_pair,
             core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
             core.convert.FromSame.from, Std.bind_tc_eq, bind_ok]

/-- **Theorem (`B3sumVerify.outbuf_write_bytes_oversized_direct_ok`):** When an unpoisoned
    `OutBuf` receives an oversized slice (`data.len ≥ 32768`) with `buf.len + data.len > 32768`,
    and both pre-flush and direct `write_all_stdout` succeed, `OutBuf::write_bytes` writes
    directly without buffering (`buf' = []`, `poisoned = false`, `wrote_any = true`). -/
theorem outbuf_write_bytes_oversized_direct_ok [rt : B3sumRuntime] (hh : HostContract rt)
    (ob : output.OutBuf) (hp : ob.poisoned = false) (data : S U8)
    (hover : 32768 < ob.buf.val.length + data.val.length)
    (hbig : 32768 ≤ data.val.length)
    (hfit_sum : ob.buf.val.length + data.val.length ≤ UScalar.max .Usize)
    (hw1 : rt.write_all_stdout (alloc.vec.Vec.deref ob.buf) = ok ((alloc.vec.Vec.deref ob.buf).len, .Ok ()))
    (hw2 : rt.write_all_stdout data = ok (data.len, .Ok ())) :
    ∃ ob', output.OutBuf.write_bytes ob data = ok (.Ok (), ob') ∧
      ob'.buf.val = [] ∧ ob'.poisoned = false ∧ ob'.wrote_any = true := by
  have hcp := (hh.check_poison_exact ob).1 hp
  obtain ⟨cap, hcap_ok, hcap_v⟩ := out_buf_cap_val
  have hlen1 : ob.buf.len.val = ob.buf.val.length := rfl
  have hlen2 : data.len.val = data.val.length := Slice.len_val data
  obtain ⟨sum, hsum_ok, hsum_v⟩ := Checked.succeeds (UScalar.add_spec (x := ob.buf.len) (y := data.len)
    (by rw [hlen1, hlen2]; exact hfit_sum))
  have hsum_w : Std.lift (Std.Usize.wrapping_add ob.buf.len data.len) = ok sum :=
    congrArg ok (wrapAdd _ _ _ hsum_v)
  have hgt : sum > cap := (UScalar.lt_equiv ..).mpr (by rw [hcap_v, hsum_v, hlen1, hlen2]; omega)
  have hge : data.len ≥ cap := (UScalar.le_equiv ..).mpr (by rw [hcap_v, hlen2]; omega)
  have hpos : data.len > 0#usize := (UScalar.lt_equiv ..).mpr (by rw [lit, hlen2]; omega)
  obtain ⟨ob1, hfl_ok, hob1_buf, hob1_p, _, _⟩ := outbuf_flush_ok_at hh ob hp hw1
  refine ⟨{ ob1 with wrote_any := true }, ?_, hob1_buf, hob1_p, rfl⟩
  simp only [output.OutBuf.write_bytes, output.OutBuf.check_poison, hcp, bind_ok,
             core.result.Result.Insts.CoreOpsTry.branch,
             And.intro hsum_ok hsum_w, hcap_ok, hgt, ↓reduceIte, hfl_ok, uncurry_apply_pair,
             hge, output.write_all_stdout, hw2, hpos, core.result.Result.is_err,
             Bool.false_eq_true]

/-- **Theorem (`B3sumVerify.outbuf_write_bytes_oversized_direct_err_poisons`):** When an
    oversized direct write (`data.len ≥ 32768`, `buf.len + data.len > 32768`) fails with
    `(w, Err e)`, `OutBuf::write_bytes` latches `poisoned = true`, leaves `buf` empty,
    records `wrote_any` iff `w > 0` (or previously written), and returns `Err e`. -/
theorem outbuf_write_bytes_oversized_direct_err_poisons [rt : B3sumRuntime] (hh : HostContract rt)
    (ob : output.OutBuf) (hp : ob.poisoned = false) (data : S U8)
    (hover : 32768 < ob.buf.val.length + data.val.length)
    (hbig : 32768 ≤ data.val.length)
    (hfit_sum : ob.buf.val.length + data.val.length ≤ UScalar.max .Usize)
    (hw1 : rt.write_all_stdout (alloc.vec.Vec.deref ob.buf) = ok ((alloc.vec.Vec.deref ob.buf).len, .Ok ()))
    (w : Usize) (e : core.io.error.Error)
    (hw2 : rt.write_all_stdout data = ok (w, .Err e)) :
    ∃ ob', output.OutBuf.write_bytes ob data = ok (.Err e, ob') ∧
      ob'.buf.val = [] ∧ ob'.poisoned = true ∧
      ob'.wrote_any = (if 0 < w.val then true else if 0 < ob.buf.val.length then true else ob.wrote_any) := by
  have hcp := (hh.check_poison_exact ob).1 hp
  obtain ⟨cap, hcap_ok, hcap_v⟩ := out_buf_cap_val
  have hlen1 : ob.buf.len.val = ob.buf.val.length := rfl
  have hlen2 : data.len.val = data.val.length := Slice.len_val data
  obtain ⟨sum, hsum_ok, hsum_v⟩ := Checked.succeeds (UScalar.add_spec (x := ob.buf.len) (y := data.len)
    (by rw [hlen1, hlen2]; exact hfit_sum))
  have hsum_w : Std.lift (Std.Usize.wrapping_add ob.buf.len data.len) = ok sum :=
    congrArg ok (wrapAdd _ _ _ hsum_v)
  have hgt : sum > cap := (UScalar.lt_equiv ..).mpr (by rw [hcap_v, hsum_v, hlen1, hlen2]; omega)
  have hge : data.len ≥ cap := (UScalar.le_equiv ..).mpr (by rw [hcap_v, hlen2]; omega)
  have hgt_iff : (w > 0#usize) ↔ 0 < w.val := by
    change (0#usize < w) ↔ 0 < w.val; rw [UScalar.lt_equiv, lit]
  obtain ⟨ob1, hfl_ok, hob1_buf, _, _, hob1_wa⟩ := outbuf_flush_ok_at hh ob hp hw1
  refine ⟨{ ob1 with wrote_any := if 0 < w.val then true else ob1.wrote_any, poisoned := true },
          ?_, hob1_buf, rfl, ?_⟩
  · simp only [output.OutBuf.write_bytes, output.OutBuf.check_poison, hcp, bind_ok,
               core.result.Result.Insts.CoreOpsTry.branch,
               And.intro hsum_ok hsum_w, hcap_ok, hgt, ↓reduceIte, hfl_ok, uncurry_apply_pair,
               hge, output.write_all_stdout, hw2, hgt_iff, core.result.Result.is_err]
    split <;> simp only [bind_ok]
  · dsimp only; rw [hob1_wa]
    by_cases h1 : 0 < w.val
    · simp [h1]
    · by_cases h2 : 0 < ob.buf.val.length <;> simp [h1, h2]

end B3sumVerify
