import Parse.Construct
import Contract

/-! Bridge the independently extracted digit reader to the *output*
    alphabet. In particular `A` through `F` are not alternative spellings. -/
open Aeneas Aeneas.Std Result parse_api Checked
namespace B3sumVerify.Parse

theorem spelling (n : Nat) (small : n < 16) :
    (hexChar n).toNat = if n < 10 then 48 + n else 87 + n := by
  unfold hexChar
  split
  · exact Nat.mod_eq_of_lt (show 48 + n < 256 by omega)
  · exact Nat.mod_eq_of_lt (show 87 + n < 256 by omega)

private theorem unique (i j : Nat) (hi : i < 16) (hj : j < 16) :
    hexChar i = hexChar j ↔ i = j := by
  rw [← UInt8.toNat_inj,spelling i hi,spelling j hj]
  split_ifs <;> omega

theorem octet (x y : U8) : encodeHex [byte x] = encodeHex [byte y] ↔ x = y := by
  have hx : (byte x).toNat < 256 := (byte x).toBitVec.isLt
  have hy : (byte y).toNat < 256 := (byte y).toBitVec.isLt
  simp only [encodeHex,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons.injEq,
    and_true,unique _ _ (show (byte x).toNat / 16 < 16 by omega) (show (byte y).toNat / 16 < 16 by omega),
    unique _ _ (show (byte x).toNat % 16 < 16 by omega) (show (byte y).toNat % 16 < 16 by omega)]
  change (x.val / 16 = y.val / 16 ∧ x.val % 16 = y.val % 16) ↔ x = y
  rw [UScalar.eq_equiv]; omega

/-- An in-range nibble in *this* parser capture, or an actual `Err` and
    evidence that the byte cannot occur in the encoder's alphabet. -/
theorem nibble (b : U8) :
    (∃ n, check.hex_half_byte b = ok (.Ok n) ∧ n.val < 16 ∧ byte b = hexChar n.val) ∨
    (∃ e, check.hex_half_byte b = ok (.Err e) ∧ ∀ n < 16, byte b ≠ hexChar n) := by
  have val : (byte b).toNat = b.val := rfl
  by_cases num : 48 ≤ b.val ∧ b.val ≤ 57
  · obtain ⟨x,sub,v,ge⟩ := succeeds (UScalar.sub_spec (x := b) (y := 48#u8) (by rw [lit]; omega))
    have w : Std.lift (U8.wrapping_sub b 48#u8) = ok x := congrArg ok (wrapSub _ _ _ ge v)
    rw [lit] at v
    refine .inl ⟨x,?_,by omega,?_⟩
    · simp only [check.hex_half_byte,UScalar.le_equiv,lit,num.1,num.2,↓reduceIte,
        And.intro sub w,bind_ok]
    · rw [← UInt8.toNat_inj,val,spelling _ (by omega),ite_eq_left (by omega)]; omega
  by_cases lower : 97 ≤ b.val ∧ b.val ≤ 102
  · obtain ⟨x,sub,v,ge⟩ := succeeds (UScalar.sub_spec (x := b) (y := 97#u8) (by rw [lit]; omega))
    have w : Std.lift (U8.wrapping_sub b 97#u8) = ok x := congrArg ok (wrapSub _ _ _ ge v)
    rw [lit] at v
    obtain ⟨y,add,u⟩ := succeeds (UScalar.add_spec (x := x) (y := 10#u8)
      (by rw [lit,UScalar.max,UScalarTy.U8_numBits_eq]; omega))
    have z : Std.lift (U8.wrapping_add x 10#u8) = ok y := congrArg ok (wrapAdd _ _ _ u)
    rw [lit] at u
    refine .inl ⟨y,?_,by omega,?_⟩
    · simp only [check.hex_half_byte,UScalar.le_equiv,lit,show 48 ≤ b.val by omega,
        show ¬b.val ≤ 57 by omega,lower.1,lower.2,↓reduceIte,And.intro sub w,And.intro add z,bind_ok]
    · rw [← UInt8.toNat_inj,val,spelling _ (by omega),ite_eq_right (by omega)]; omega
  refine .inr ⟨.Msg "Invalid hex",?_,?_⟩
  · simp only [check.hex_half_byte,UScalar.le_equiv,lit,parse_api.core.fmt.Arguments.from_str,
      alloc.fmt.format,core.hint.must_use,bind_ok]
    split_ifs <;> first | rfl | omega
  · intro n h eq
    rw [← UInt8.toNat_inj,val,spelling _ h] at eq
    split at eq <;> omega

theorem times16 (n : U8) (hn : n.val < 16) :
    ∃ r, (16#u8 * n = ok r ∧ U8.wrapping_mul 16#u8 n = r) ∧ r.val = 16*n.val := by
  obtain ⟨r,prod,v⟩ := succeeds (UScalar.mul_spec (x := 16#u8) (y := n)
    (by rw [lit,UScalar.max,UScalarTy.U8_numBits_eq]; omega))
  exact ⟨r,⟨prod,wrapMulAny _ _ _ v⟩,v⟩

theorem combine (a b hi lo z : U8) (h : hi.val < 16) (l : lo.val < 16)
    (v : z.val = 16 * hi.val) (left : byte a = hexChar hi.val) (right : byte b = hexChar lo.val) :
    ∃ x, (z + lo = ok x ∧ U8.wrapping_add z lo = x) ∧ [byte a,byte b] = encodeHex [byte x] := by
  obtain ⟨x,add,u⟩ := succeeds (UScalar.add_spec (x := z) (y := lo)
    (by rw [UScalar.max,UScalarTy.U8_numBits_eq]; omega))
  refine ⟨x,⟨add,wrapAdd _ _ _ u⟩,?_⟩
  have eq : (byte x).toNat = x.val := rfl
  simp only [encodeHex,List.flatMap_cons,List.flatMap_nil,List.append_nil,left,right,eq,
    show x.val / 16 = hi.val by omega,show x.val % 16 = lo.val by omega]
end B3sumVerify.Parse
