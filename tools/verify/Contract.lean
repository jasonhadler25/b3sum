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

/-- **Verified `blake3-servil` library contract (`Blake3Contract`):**
    Captures the exact C2SP functional guarantees discharged by `servil-software-factory/BLAKE3`'s
    Lean 4 proof suites (`tools/verify/api/`), connecting `b3sum` end-to-end to `Blake3.lean`. -/
structure Blake3Contract (rt : B3sumRuntime) : Prop where
  hash_with_exact : ∀ (m : blake3_servil_core.Mode) (inp : S U8),
    ∃ h, rt.b3_hash_with m inp = ok h ∧ h.val.map byte = c2spDigest m inp.val
  hasher_new_exact : ∀ (m : blake3_servil_core.Mode) (hint : Option U64),
    rt.b3_hasher_new m hint = ok ⟨m, []⟩
  hasher_update_exact : ∀ (h : blake3_servil.wrappers.Hasher) (inp : S U8),
    rt.b3_hasher_update h inp = ok (⟨h.mode, h.data ++ inp.val⟩, fun x => x)
  hasher_update_mt_exact : ∀ (h : blake3_servil.wrappers.Hasher) (inp : S U8),
    rt.b3_hasher_update_mt h inp = ok (⟨h.mode, h.data ++ inp.val⟩, fun x => x)
  hasher_finalize_exact : ∀ (h : blake3_servil.wrappers.Hasher),
    ∃ d, rt.b3_hasher_finalize h = ok d ∧ d.val.map byte = c2spDigest h.mode h.data
  hash_as_bytes_exact : ∀ (h : blake3_servil_core.Hash),
    rt.b3_hash_as_bytes h = ok h
  hash_eq_exact : ∀ (a b : blake3_servil_core.Hash),
    rt.b3_hash_eq a b = ok (decide (a = b))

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
  refine ⟨exampleRuntime, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro m inp; refine ⟨_, rfl, ?_⟩; rw [Std.Array.from_val]; exact map_byte_u8of _
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl
  · intro h; refine ⟨_, rfl, ?_⟩; rw [Std.Array.from_val]; exact map_byte_u8of _
  · intro _; rfl
  · intro _ _; rfl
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
