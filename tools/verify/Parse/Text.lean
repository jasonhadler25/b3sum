import Parse.Response
import Parse.Nibbles

/-! The only separators used by either text format start (or end) with
    characters outside the digest alphabet. No assumption about a path
    avoiding `) = `, leading spaces, backslashes or pairs of spaces. -/
open Aeneas Aeneas.Std parse_api
namespace B3sumVerify.Parse

def glyph (x : UInt8) : Char := Char.ofNat x.toNat

def hexText (h : Digest) : String := String.ofList ((encodeHex (h.val.map byte)).map glyph)

private theorem digit_table : ∀ n : Fin 16,
    let x := hexChar n.val
    String.utf8EncodeChar (glyph x) = [x] ∧ glyph x ≠ ' ' ∧ glyph x ≠ 'B' ∧
      glyph x ≠ '\\' ∧ glyph x ≠ '\r' ∧ glyph x ≠ '\n' := by decide +kernel

private theorem digit {bs : List UInt8} {x : UInt8} (hx : x ∈ encodeHex bs) :
    String.utf8EncodeChar (glyph x) = [x] ∧ glyph x ≠ ' ' ∧ glyph x ≠ 'B' ∧
      glyph x ≠ '\\' ∧ glyph x ≠ '\r' ∧ glyph x ≠ '\n' := by
  obtain ⟨b,_,value⟩ := List.mem_flatMap.mp hx
  have bound : b.toNat < 256 := b.toBitVec.isLt
  simp only [List.mem_cons,List.not_mem_nil,or_false] at value
  rcases value with rfl | rfl
  · exact digit_table ⟨b.toNat / 16,by omega⟩
  · exact digit_table ⟨b.toNat % 16,by omega⟩

private theorem ascii (xs : List UInt8) (safe : ∀ a ∈ xs, String.utf8EncodeChar (glyph a) = [a]) :
    (xs.map glyph).flatMap String.utf8EncodeChar = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.flatMap_cons,safe x List.mem_cons_self,
      ih (fun a ha => safe a (List.mem_cons_of_mem _ ha)),List.cons_append,List.nil_append]

theorem text (h : Digest) : (hexText h).toUTF8.data.toList = encodeHex (h.val.map byte) := by
  rw [hexText,String.toUTF8_eq_toByteArray,String.toByteArray_ofList,List.utf8Encode]
  rw [List.toList_data_toByteArray]
  exact ascii _ (fun _ ha => (digit ha).1)

theorem same (s t : String) : s.toUTF8.data.toList = t.toUTF8.data.toList ↔ s = t := by
  simp only [String.toUTF8_eq_toByteArray,_root_.Array.toList_inj,← ByteArray.ext_iff,String.toByteArray_inj]

theorem reserved (h : Digest) :
    ' ' ∉ (hexText h).toList ∧ 'B' ∉ (hexText h).toList ∧ '\\' ∉ (hexText h).toList ∧
    '\r' ∉ (hexText h).toList ∧ '\n' ∉ (hexText h).toList := by
  have clean : ∀ c ∈ (hexText h).toList, c ≠ ' ' ∧ c ≠ 'B' ∧ c ≠ '\\' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
    simp only [hexText,String.toList_ofList,List.mem_map]
    rintro _ ⟨b,hb,rfl⟩; exact (digit hb).2
  exact ⟨fun e => (clean _ e).1 rfl,fun e => (clean _ e).2.1 rfl,fun e => (clean _ e).2.2.1 rfl,
    fun e => (clean _ e).2.2.2.1 rfl,fun e => (clean _ e).2.2.2.2 rfl⟩

theorem width (h : Digest) : (hexText h).toList.length = 64 := by simp [hexText,encodeHex_length]

/-- The first delimiter in the specified direction is the right one if
    none of its first characters occur before it. -/
theorem starts (p xs ys : List Char) : p.isPrefixOf? xs = some ys ↔ xs = p ++ ys := by
  induction p generalizing xs with
  | nil => simp [List.isPrefixOf?,eq_comm]
  | cons c cs ih =>
    cases xs with
    | nil => simp [List.isPrefixOf?]
    | cons a xs =>
      by_cases h : c = a
      · subst a; simp [List.isPrefixOf?,ih]
      · simp [List.isPrefixOf?,h,Ne.symm h]

theorem separate (c : Char) (p front tail : List Char) (fresh : c ∉ front) :
    splitFirst (c :: p) (front ++ (c :: p) ++ tail) = some (front,tail) := by
  induction front with
  | nil =>
    rw [List.nil_append, List.cons_append,splitFirst]
    rw [(starts (c :: p) (c :: (p ++ tail)) tail).mpr rfl]
  | cons a xs ih =>
    simp only [List.mem_cons,not_or] at fresh
    rw [List.cons_append,List.cons_append,splitFirst]
    simp only [List.isPrefixOf?,beq_iff_eq,fresh.1,↓reduceIte,ih fresh.2,Option.map_some]

theorem joined (p xs a b : List Char) (split : splitFirst p xs = some (a,b)) : xs = a ++ p ++ b := by
  induction xs generalizing a with
  | nil => simp [splitFirst] at split
  | cons c xs ih =>
    rw [splitFirst] at split
    split at split
    · rename_i tail match'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj split)
      exact (starts _ _ _).mp match'
    · cases h : splitFirst p xs with
      | none => simp [h] at split
      | some pair =>
        obtain ⟨left,right⟩ := pair
        rw [h,Option.map_some] at split
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj split)
        rw [ih left h]; rfl
end B3sumVerify.Parse
