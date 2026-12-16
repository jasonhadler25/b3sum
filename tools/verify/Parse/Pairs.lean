import Parse.Readback

/-! Connect the library's actual `ChunksExact` to the 64-byte field.
    No unpaired byte can disappear in the final remainder. -/
open Aeneas Aeneas.Std Result parse_api Checked
namespace B3sumVerify.Parse

private theorem two (n : Nat) (xs : List U8) (size : xs.length = 2*n) :
    let q := Std.List.toChunksExact 2 (by decide) xs
    q.1.length = n ∧ (∀ p ∈ q.1, p.length = 2) ∧ q.1.flatten = xs ∧ q.2 = [] := by
  induction n generalizing xs with
  | zero =>
    simp at size
    subst xs
    simp [Std.List.toChunksExact]
  | succ n ih =>
    have lt : ¬xs.length < 2 := by omega
    obtain ⟨cnt,full,eq,empty⟩ := ih (xs.drop 2) (by rw [List.length_drop]; omega)
    dsimp only
    rw [Std.List.toChunksExact, dite_eq_right lt]
    simp [cnt,eq,empty,List.length_take,Nat.min_eq_left (show 2 ≤ xs.length by omega)]
    exact full

theorem paired (s : Slice U8) (h : s.val.length = 64) :
    ∃ q, core.slice.Slice.chunks_exact s 2#usize = ok q ∧
      q.chunks.length = 32 ∧ (∀ p ∈ q.chunks, p.val.length = 2) ∧
      q.chunks.flatMap Slice.val = s.val ∧ q.remainder.val = [] := by
  obtain ⟨cnt,full,eq,empty⟩ := two 32 s.val h
  rw [core.slice.Slice.chunks_exact,dite_eq_left (by decide)]
  refine ⟨_,rfl,?_,?_,?_,?_⟩
  · simp only [List.length_map,List.length_attach]; exact cnt
  · simp only [List.mem_map]
    rintro _ ⟨⟨p,hp⟩,_,rfl⟩
    rw [Slice.from_val]; exact full p hp
  · simp only [List.flatMap_def,List.map_map,Function.comp_def,Slice.from_val,List.attach_map_subtype_val]
    exact eq
  · rw [Slice.from_val]; exact empty

/-- Test the byte length, not character count or a narrowed conversion. -/
theorem field (s : String) (h : Digest) :
    (∃ v, core.str.Str.as_bytes s = ok v ∧ v.val.length = 64 ∧
      v.val.map byte = encodeHex (h.val.map byte)) ↔
      s.toUTF8.data.toList = encodeHex (h.val.map byte) := by
  have len : (encodeHex (h.val.map byte)).length = 64 := by simp [encodeHex_length]
  change (∃ v, (if h : (s.toUTF8.data.toList.map u8of).length ≤ Usize.max then
      ok (Slice.from (s.toUTF8.data.toList.map u8of) h) else fail .panic) = ok v ∧ _) ↔ _
  split
  · simp only [Result.ok.injEq,exists_eq_left',Slice.from_val,List.length_map,map_byte_u8of]
    exact ⟨And.right,fun eq => ⟨eq ▸ len,eq⟩⟩
  · have high := usize_max_ge
    rw [UScalar.max_USize_eq] at high
    simp only [List.length_map,fail_not_ok,false_and,exists_false, false_iff] at *
    intro eq; rw [← eq] at len; omega
end B3sumVerify.Parse
