import B3sum.Funs
import Blake3
import Checked

/-! C2SP BLAKE3 library contract (`Blake3Contract`), OS/stdout boundary contract
    (`HostContract`), byte/hex codecs, and a constructive witness (`runtime_consistent`)
    proving all boundary contracts are jointly satisfiable. -/
open Aeneas Aeneas.Std Result b3sum_api Checked
namespace B3sumVerify

abbrev A := Aeneas.Std.Array
abbrev S := Aeneas.Std.Slice

def byte (x : U8) : UInt8 := .ofBitVec x.bv
def u8of (b : UInt8) : U8 := ⟨b.toBitVec⟩
def bytes (xs : List U8) : ByteArray := ⟨(xs.map byte).toArray⟩

@[simp] theorem byte_u8of (b : UInt8) : byte (u8of b) = b := rfl
@[simp] theorem u8of_byte (x : U8) : u8of (byte x) = x := by cases x; rfl
theorem map_byte_u8of (l : List UInt8) : (l.map u8of).map byte = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, byte_u8of, ih]

theorem usize_max_ge : 2 ^ 32 - 1 ≤ UScalar.max .Usize := by
  rw [UScalar.max, UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h
  · rw [h]
  · rw [h]; omega

theorem usize_lt_2_64 (x : Usize) : x.val < 2 ^ 64 := by
  have h := x.hBounds
  rw [UScalarTy.Usize_numBits_eq] at h
  rcases System.Platform.numBits_eq with h32 | h64
  · rw [h32] at h; omega
  · rw [h64] at h; omega

theorem wrapAdd {ty : UScalarTy} (a b c : UScalar ty) (h : c.val = a.val + b.val) :
    UScalar.wrapping_add a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_add_val_eq, ← h, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

theorem wrapMulAny {ty : UScalarTy} (a b c : UScalar ty) (h : c.val = a.val * b.val) :
    UScalar.wrapping_mul a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_mul_val_eq, ← h, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

theorem add_usize_both (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, (a + b = ok c ∧ Std.Usize.wrapping_add a b = c) ∧ c.val = a.val + b.val := by
  have h' : a.val + b.val ≤ UScalar.max .Usize := by
    rw [UScalar.max, UScalarTy.Usize_numBits_eq]
    rw [Usize.max, Usize.numBits] at h; exact h
  obtain ⟨c, hc_ok, hc_v⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) h')
  exact ⟨c, ⟨hc_ok, wrapAdd a b c hc_v⟩, hc_v⟩

theorem sub_usize_both (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c : Usize, (a - b = ok c ∧ Std.Usize.wrapping_sub a b = c) ∧ c.val = a.val - b.val := by
  obtain ⟨c, hc_ok, hc_v, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hc_ok, Checked.wrapSub a b c h hc_v⟩, hc_v⟩

theorem mul_usize_both (a b : Usize) (h : a.val * b.val ≤ Usize.max) :
    ∃ c : Usize, (a * b = ok c ∧ Std.Usize.wrapping_mul a b = c) ∧ c.val = a.val * b.val := by
  have h' : a.val * b.val ≤ UScalar.max .Usize := by
    rw [UScalar.max, UScalarTy.Usize_numBits_eq]
    rw [Usize.max, Usize.numBits] at h; exact h
  obtain ⟨c, hc_ok, hc_v⟩ := Checked.succeeds (UScalar.mul_spec (x := a) (y := b) h')
  exact ⟨c, ⟨hc_ok, wrapMulAny a b c hc_v⟩, hc_v⟩

abbrev CoreCv := blake3_servil_core.throughput.Cv
abbrev CoreLastCv := blake3_servil_core.throughput.LastCv
abbrev CoreTree := blake3_servil_core.throughput.TreeHasher

def cvWords (k : A U32 8#usize) : Vector Blake3.Word 8 :=
  ⟨(k.val.map fun w => UInt32.ofBitVec w.bv).toArray, by simp [k.property]⟩

def thKey (th : CoreTree) : Vector Blake3.Word 8 := cvWords th.key
def thFlags (th : CoreTree) : Blake3.Word := UInt32.ofBitVec (th.flags.bv.zeroExtend 32)

/-- C2SP `Blake3.parentNode` 32-byte chaining value from two 32-byte byte lists. -/
def c2spParentCvBytes (K : Vector Blake3.Word 8) (f : Blake3.Word) (l r : List UInt8) : List UInt8 :=
  (Blake3.bytesLE (Blake3.parentNode K f (Blake3.wordsLE ⟨l.toArray⟩ 0 8)
    (Blake3.wordsLE ⟨r.toArray⟩ 0 8)).cv.toList).data.toList

/-- C2SP `Blake3.output` 32-byte root digest from two 32-byte child byte lists. -/
def c2spRootBytesBytes (K : Vector Blake3.Word 8) (f : Blake3.Word) (l r : List UInt8) : List UInt8 :=
  (Blake3.output (Blake3.parentNode K f (Blake3.wordsLE ⟨l.toArray⟩ 0 8)
    (Blake3.wordsLE ⟨r.toArray⟩ 0 8)) 32).data.toList

theorem c2spParentCvBytes_length (K : Vector Blake3.Word 8) (f : Blake3.Word) (l r : List UInt8) :
    (c2spParentCvBytes K f l r).length = 32 := by
  unfold c2spParentCvBytes Blake3.bytesLE
  simp only [List.length_flatMap]
  have hsum : ∀ xs : List Blake3.Word,
      (xs.map fun w : Blake3.Word => [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8].length).sum =
      4 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons w t ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      change 4 + 4 * t.length = 4 * (t.length + 1); omega
  rw [hsum, Vector.length_toList]

theorem c2spRootBytesBytes_length (K : Vector Blake3.Word 8) (f : Blake3.Word) (l r : List UInt8) :
    (c2spRootBytesBytes K f l r).length = 32 := by
  unfold c2spRootBytesBytes Blake3.output Blake3.bytesLE
  simp only [show (32 + 63) / 64 = 1 by decide, List.range_succ, List.range_zero,
             List.nil_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
             List.append_nil, ByteArray.data_extract, Array.toList_extract,
             List.extract_eq_take_drop, List.toList_toArray, Nat.sub_zero, List.drop_zero,
             List.length_take, List.length_flatMap]
  have hsum : ∀ xs : List Blake3.Word,
      (xs.map fun w : Blake3.Word => [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8].length).sum =
      4 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons w t ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      change 4 + 4 * t.length = 4 * (t.length + 1); omega
  rw [hsum, Vector.length_toList]; decide

def placeNat (l k : Nat) : Nat := (2 * k + 1) * 2 ^ l
def ValidPlace (l k : Nat) : Prop := l ≤ 53 ∧ k < 2 ^ (53 - l)

theorem placeNat_lt_u64 {l k : Nat} (hv : ValidPlace l k) : placeNat l k < 2 ^ 64 := by
  rcases hv with ⟨hl, hk⟩
  unfold placeNat
  have h1 : 2 * k + 1 ≤ 2 ^ (54 - l) := by
    have : 2 * 2 ^ (53 - l) = 2 ^ (54 - l) := by
      rw [show 54 - l = (53 - l) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega
  have h2 : (2 * k + 1) * 2 ^ l ≤ 2 ^ (54 - l) * 2 ^ l := Nat.mul_le_mul_right _ h1
  rw [← Nat.pow_add, show 54 - l + l = 54 by omega] at h2
  exact Nat.lt_of_le_of_lt h2 (by decide)

/-- Exact C2SP `Blake3` 32-byte digest for any `blake3_servil_core::Mode` and input byte list. -/
def c2spDigest (mode : blake3_servil_core.Mode) (input : List U8) : List UInt8 :=
  match mode with
  | .Plain => (Blake3.hash (bytes input) 32).data.toList
  | .Keyed key => (Blake3.keyed_hash (bytes key.val) (bytes input) 32).data.toList
  | .DeriveKey ctx => (Blake3.derive_key ctx.toUTF8 (bytes input) 32).data.toList

theorem c2spDigest_length (mode : blake3_servil_core.Mode) (input : List U8) :
    (c2spDigest mode input).length = 32 := by
  have hlen : ∀ (K : Vector Blake3.Word 8) (f : Blake3.Word) (b : ByteArray),
      (Blake3.blake3 K f b 32).data.toList.length = 32 := by
    intro K f b
    unfold Blake3.blake3 Blake3.output Blake3.bytesLE
    simp only [show (32 + 63) / 64 = 1 by decide, List.range_succ, List.range_zero,
               List.nil_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
               List.append_nil, ByteArray.data_extract, Array.toList_extract,
               List.extract_eq_take_drop, List.toList_toArray, Nat.sub_zero, List.drop_zero,
               List.length_take, List.length_flatMap]
    have hsum : ∀ l : List Blake3.Word,
        (l.map fun w : Blake3.Word => [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8].length).sum =
        4 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons w t ih =>
        rw [List.map_cons, List.sum_cons, ih, List.length_cons]
        change 4 + 4 * t.length = 4 * (t.length + 1); omega
    rw [hsum, Vector.length_toList]; decide
  cases mode with
  | Plain => exact hlen _ _ _
  | Keyed k => exact hlen _ _ _
  | DeriveKey ctx => exact hlen _ _ _

def hexChar (n : Nat) : UInt8 :=
  if n < 10 then UInt8.ofNat (48 + n) else UInt8.ofNat (87 + n)

def encodeHex (bs : List UInt8) : List UInt8 :=
  bs.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)]

theorem encodeHex_length (bs : List UInt8) : (encodeHex bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons _ t ih => simp only [encodeHex, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega

/-- Value contract used at the `blake3-servil` boundary, not a linkage proof.
    The abstract Hasher represents a live, unpoisoned instance. Do not ask
    a real worker to accept messages past BLAKE3's cumulative byte limit. -/
structure Blake3Contract (rt : B3sumRuntime) : Prop where
  hash_with_exact : ∀ (m : blake3_servil_core.Mode) (inp : S U8),
    ∃ h, rt.b3_hash_with m inp = ok h ∧ h.val.map byte = c2spDigest m inp.val
  hasher_new_exact : ∀ (m : blake3_servil_core.Mode) (hint : Option U64),
    rt.b3_hasher_new m hint = ok ⟨m, []⟩
  hasher_update_exact : ∀ (h : blake3_servil.wrappers.Hasher) (inp : S U8),
    h.data.length + inp.val.length < 2^64 →
    ∃ h' back, rt.b3_hasher_update h inp = ok (h', back) ∧ back h' = ⟨h.mode, h.data ++ inp.val⟩
  hasher_update_mt_exact : ∀ (h : blake3_servil.wrappers.Hasher) (inp : S U8),
    h.data.length + inp.val.length < 2^64 →
    ∃ h' back, rt.b3_hasher_update_mt h inp = ok (h', back) ∧ back h' = ⟨h.mode, h.data ++ inp.val⟩
  hasher_finalize_exact : ∀ (h : blake3_servil.wrappers.Hasher), h.data.length < 2^64 →
    ∃ d, rt.b3_hasher_finalize h = ok d ∧ d.val.map byte = c2spDigest h.mode h.data
  hash_as_bytes_exact : ∀ (h : blake3_servil_core.Hash),
    rt.b3_hash_as_bytes h = ok h
  hash_eq_exact : ∀ (a b : blake3_servil_core.Hash),
    rt.b3_hash_eq a b = ok (decide (a = b))
  cv_as_bytes_exact : ∀ (c : CoreCv),
    rt.b3_cv_as_bytes c = ok c.value
  last_cv_as_bytes_exact : ∀ (c : CoreLastCv),
    rt.b3_last_cv_as_bytes c = ok c.value
  parent_cvs_exact : ∀ (th : CoreTree) (children parents : S CoreCv) (l : Nat),
    l < 53 →
    ∀ (hlen : children.val.length = 2 * parents.val.length),
    (∀ i (hi : i < children.val.length), ValidPlace l i ∧ (children.val[i]'hi).place.val = placeNat l i) →
    ∃ out : S CoreCv,
      rt.b3_tree_parent_cvs th children parents = ok out ∧
      ∃ (hout_len : out.val.length = parents.val.length),
      ∀ i (hi : i < parents.val.length),
        (out.val[i]'(by omega)).place.val = placeNat (l + 1) i ∧
        (out.val[i]'(by omega)).value.val.map byte =
          c2spParentCvBytes (thKey th) (thFlags th)
            ((children.val[2 * i]'(by omega)).value.val.map byte)
            ((children.val[2 * i + 1]'(by omega)).value.val.map byte)
  last_parent_cv_exact : ∀ (th : CoreTree) (left : CoreCv) (right : CoreLastCv) (l k : Nat),
    ValidPlace l (2 * k) →
    left.place.val = placeNat l (2 * k) →
    right.first_chunk.val = (2 * k + 1) * 2 ^ l →
    1024 * 2 ^ l + right.len.val < 2 ^ 64 →
    ∃ out : CoreLastCv,
      rt.b3_tree_last_parent_cv th left right = ok out ∧
      out.first_chunk.val = 2 * k * 2 ^ l ∧
      out.len.val = 1024 * 2 ^ l + right.len.val ∧
      out.value.val.map byte =
        c2spParentCvBytes (thKey th) (thFlags th)
          (left.value.val.map byte) (right.value.val.map byte)
  root_hash_exact : ∀ (th : CoreTree) (left : CoreCv) (right : CoreLastCv) (l : Nat) (len : U64),
    ValidPlace l 0 →
    left.place.val = placeNat l 0 →
    right.first_chunk.val = 2 ^ l →
    1024 * 2 ^ l + right.len.val = len.val →
    ∃ h : blake3_servil_core.Hash,
      rt.b3_tree_root_hash th left right len = ok h ∧
      h.val.map byte =
        c2spRootBytesBytes (thKey th) (thFlags th)
          (left.value.val.map byte) (right.value.val.map byte)

/-- **`b3sum` host / stdout / hex boundary contract (`HostContract`):**
    Characterizes the OS stdout syscall wrapper, poisoning check, terminal escaping,
    and hex encoding helpers at `b3sum`'s local boundary. -/
structure HostContract (rt : B3sumRuntime) : Prop where
  use_pool_total : ∀ n : Usize, ∃ b : Bool, rt.use_pool_for n = ok b
  check_poison_exact : ∀ ob : output.OutBuf,
    (ob.poisoned = false → rt.check_poison ob = ok (.Ok ())) ∧
    (ob.poisoned = true → ∃ e, rt.check_poison ob = ok (.Err e))
  encode_hex_exact : ∀ (src dst : S U8),
    dst.val.length = 2 * src.val.length →
    ∃ out, rt.encode_hex_stack src dst = ok out ∧
      out.val.length = dst.val.length ∧
      out.val.map byte = encodeHex (src.val.map byte)
  escape_total : ∀ (s : Str) (eb : Bool),
    ∃ c, rt.escape_terminal_text s eb = ok c
  format_total : ∀ a : core.fmt.Arguments,
    ∃ s, rt.format_args a = ok s ∧ s.toUTF8.size ≤ Usize.max

/-- Constructive witness proving `Blake3Contract ∧ HostContract` is non-vacuously satisfiable. -/
@[instance_reducible]
def exampleRuntime : B3sumRuntime where
  b3_hash_with m inp :=
    ok (.from ((c2spDigest m inp.val).map u8of) (by rw [List.length_map, c2spDigest_length]; rfl))
  b3_hasher_new m _ := ok ⟨m, []⟩
  b3_hasher_update h inp := ok (⟨h.mode, h.data ++ inp.val⟩, fun x => x)
  b3_hasher_update_mt h inp := ok (⟨h.mode, h.data ++ inp.val⟩, fun x => x)
  b3_hasher_finalize h :=
    ok (.from ((c2spDigest h.mode h.data).map u8of) (by rw [List.length_map, c2spDigest_length]; rfl))
  b3_reader_fill r buf := ok (⟨r.mode, r.data, r.pos + buf.val.length⟩, buf)
  b3_hash_as_bytes h := ok h
  b3_hash_eq a b := ok (decide (a = b))
  b3_cv_as_bytes c := ok c.value
  b3_last_cv_as_bytes c := ok c.value
  b3_tree_parent_cvs th children parents :=
    if h : children.val.length = 2 * parents.val.length then
      let mk (i : Nat) : CoreCv :=
        if hi : i < parents.val.length then
          let lcv := children.val[2 * i]'(by omega)
          let rcv := children.val[2 * i + 1]'(by omega)
          let pl := lcv.place.val + rcv.place.val
          let bs := (c2spParentCvBytes (thKey th) (thFlags th)
            (lcv.value.val.map byte) (rcv.value.val.map byte)).map u8of
          ⟨.from bs (by rw [List.length_map, c2spParentCvBytes_length]; rfl),
           UScalar.ofNatCore (pl / 2) (by
             have h1 := lcv.place.hBounds
             have h2 := rcv.place.hBounds
             rw [UScalarTy.U64_numBits_eq] at h1 h2 ⊢; omega)⟩
        else ⟨.from (List.replicate 32 0#u8) (by simp), 0#u64⟩
      let outList := (List.range parents.val.length).map mk
      ok (.from outList (by rw [List.length_map, List.length_range]; exact parents.property))
    else fail .panic
  b3_tree_last_parent_cv th left right :=
    let bs := (c2spParentCvBytes (thKey th) (thFlags th)
      (left.value.val.map byte) (right.value.val.map byte)).map u8of
    let step := 2 * right.first_chunk.val - left.place.val
    let fc := right.first_chunk.val - step
    let total := 1024 * step + right.len.val
    if htot : total < 2 ^ 64 then
      ok ⟨.from bs (by rw [List.length_map, c2spParentCvBytes_length]; rfl),
          UScalar.ofNatCore fc (by
            have hrc := right.first_chunk.hBounds
            rw [UScalarTy.U64_numBits_eq] at hrc ⊢; omega),
          UScalar.ofNatCore total (by rw [UScalarTy.U64_numBits_eq]; exact htot)⟩
    else fail .panic
  b3_tree_root_hash th left right _ :=
    let bs := (c2spRootBytesBytes (thKey th) (thFlags th)
      (left.value.val.map byte) (right.value.val.map byte)).map u8of
    ok (.from bs (by rw [List.length_map, c2spRootBytesBytes_length]; rfl))
  use_pool_for _ := ok false
  write_all_stdout s := ok (s.len, .Ok ())
  check_poison ob := if ob.poisoned then ok (.Err ⟨32⟩) else ok (.Ok ())
  escape_terminal_text s _ := ok (.Borrowed s)
  encode_hex_stack src dst :=
    if h : dst.val.length = 2 * src.val.length then
      let bs := (encodeHex (src.val.map byte)).map u8of
      have hl : bs.length = dst.val.length := by
        rw [List.length_map, encodeHex_length, List.length_map, h]
      ok (.from bs (by rw [hl]; exact dst.property))
    else fail .panic
  write_formatted_line fnInst _ _ out f := do
    let r ← fnInst.call_once f out
    ok (r, out)
  format_args _ := ok ""

/-- **Theorem (`B3sumVerify.runtime_consistent`):** The `Blake3Contract` and `HostContract`
    boundary specifications are jointly consistent (constructively witnessed). -/
theorem runtime_consistent :
    ∃ rt : B3sumRuntime, Blake3Contract rt ∧ HostContract rt := by
  refine ⟨exampleRuntime, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro m inp; refine ⟨_, rfl, ?_⟩; rw [Std.Array.from_val]; exact map_byte_u8of _
  · intro _ _; rfl
  · intro _ _ _; exact ⟨_, _, rfl, rfl⟩
  · intro _ _ _; exact ⟨_, _, rfl, rfl⟩
  · intro h _; refine ⟨_, rfl, ?_⟩; rw [Std.Array.from_val]; exact map_byte_u8of _
  · intro _; rfl
  · intro _ _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro th children parents l hl hlen hch
    refine ⟨_, by change (if h : _ then _ else _) = _; rw [dite_eq_left hlen],
            by rw [Slice.from_val, List.length_map, List.length_range], ?_⟩
    intro i hi
    simp only [Slice.from_val, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · rw [UScalar.ofNatCore_val_eq]
      have h0 := (hch (2 * i) (by omega)).2
      have h1 := (hch (2 * i + 1) (by omega)).2
      rw [h0, h1]; unfold placeNat
      rw [← Nat.add_mul, show (2 * (2 * i) + 1) + (2 * (2 * i + 1) + 1) = (2 * i + 1) * 4 by omega,
          Nat.mul_assoc, show 4 * 2 ^ l = 2 ^ (l + 1) * 2 by rw [Nat.pow_succ]; omega,
          ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
    · rw [Std.Array.from_val]; exact map_byte_u8of _
  · intro th left right l k hv hl hfc hroom
    have hstep : 2 * right.first_chunk.val - left.place.val = 2 ^ l := by
      rw [hfc, hl]; unfold placeNat
      have h1 : 2 * ((2 * k + 1) * 2 ^ l) = (4 * k + 2) * 2 ^ l := by
        rw [← Nat.mul_assoc]; congr 1; omega
      have h2 : (2 * (2 * k) + 1) * 2 ^ l = (4 * k + 1) * 2 ^ l := by congr 1; omega
      rw [h1, h2, ← Nat.sub_mul, show 4 * k + 2 - (4 * k + 1) = 1 by omega, Nat.one_mul]
    have htot : 1024 * (2 * right.first_chunk.val - left.place.val) + right.len.val < 2 ^ 64 := by
      rw [hstep]; exact hroom
    refine ⟨⟨.from ((c2spParentCvBytes (thKey th) (thFlags th)
                (left.value.val.map byte) (right.value.val.map byte)).map u8of)
              (by rw [List.length_map, c2spParentCvBytes_length]; rfl),
            UScalar.ofNatCore (right.first_chunk.val - (2 * right.first_chunk.val - left.place.val))
              (by have hrc := right.first_chunk.hBounds; rw [UScalarTy.U64_numBits_eq] at hrc ⊢; omega),
            UScalar.ofNatCore (1024 * (2 * right.first_chunk.val - left.place.val) + right.len.val)
              (by rw [UScalarTy.U64_numBits_eq]; exact htot)⟩, ?_, ?_, ?_, ?_⟩
    · change (if htot' : _ then _ else _) = _
      rw [dite_eq_left htot]
    · rw [UScalar.ofNatCore_val_eq, hstep, hfc]
      have : (2 * k + 1) * 2 ^ l = 2 * k * 2 ^ l + 2 ^ l := by rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [UScalar.ofNatCore_val_eq, hstep]
    · rw [Std.Array.from_val]; exact map_byte_u8of _
  · intro th left right _ _ _ _ _ _
    refine ⟨_, rfl, ?_⟩
    rw [Std.Array.from_val]; exact map_byte_u8of _
  · intro _; exact ⟨false, rfl⟩
  · intro ob
    refine ⟨fun h => by change (if ob.poisoned then _ else _) = _; simp [h],
            fun h => ⟨⟨32⟩, by change (if ob.poisoned then _ else _) = _; simp [h]⟩⟩
  · intro src dst h
    refine ⟨_, by change (if h : _ then _ else _) = _; rw [dite_eq_left h], ?_, ?_⟩
    · rw [Slice.from_val, List.length_map, encodeHex_length, List.length_map, h]
    · rw [Slice.from_val]; exact map_byte_u8of _
  · intro s _; exact ⟨.Borrowed s, rfl⟩
  · intro _; exact ⟨"", rfl, by change 0 ≤ Usize.max; omega⟩

end B3sumVerify
