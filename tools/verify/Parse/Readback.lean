import Parse.Step

/-! The loop advances over read-only pairs. Updates to earlier output
    slots are pending until the last loan returns. Account for every
    write in its original order, not just the number of iterations. -/
open Aeneas Aeneas.Std Result parse_api
namespace B3sumVerify.Parse

def Pending (arr : Slice U8 → Digest) (back : Cursor → Cursor) (i : Nat) (front : List UInt8) : Prop :=
  ∀ z, z.fst.slice.val.length = 32 →
    (arr (back z).fst.slice).val.map byte = front ++ (z.fst.slice.val.drop i).map byte

theorem write {arr : Slice U8 → Digest} {back : Cursor → Cursor} {i : Nat} {front : List UInt8}
    (holds : Pending arr back i front) (room : i < 32) (x : U8) :
    Pending arr (fun z => back (put i x z)) (i + 1) (front ++ [byte x]) := by
  intro z len
  rw [holds (put i x z) (by simp [put,Slice.setAtNat,len])]
  simp only [put,Slice.setAtNat,Slice.from_val]
  rw [List.set_eq_take_cons_drop x (by omega),List.drop_left' (by rw [List.length_take]; omega)]
  simp

def rest (wanted front digits : List UInt8) : Prop :=
  ∃ suffix, wanted = front ++ suffix ∧ digits = encodeHex suffix

private theorem next (wanted front digits : List UInt8) (a b : U8) :
    (∃ x, [byte a,byte b] = encodeHex [byte x] ∧ rest wanted (front ++ [byte x]) digits) ↔
    rest wanted front (byte a :: byte b :: digits) := by
  constructor
  · rintro ⟨x,h,xs,eq,tail⟩
    refine ⟨byte x :: xs,by simpa using eq,?_⟩
    change [byte a,byte b] ++ digits = _
    rw [h,tail]; simp [encodeHex]
  · rintro ⟨_|⟨x,xs⟩,eq,code⟩
    · contradiction
    simp only [encodeHex,List.flatMap_cons,List.cons_append,List.nil_append,List.cons.injEq] at code
    refine ⟨u8of x,?_,xs,by simpa using eq,code.2.2⟩
    simp [encodeHex,code.1,code.2.1]

theorem walk [d : Decoder] (arr : Slice U8 → Digest) (pre : Option String) (s : String) (r : Entry)
    (dst : Slice U8) (len : dst.val.length = 32) (rem : Slice U8) (pairs : List (Slice U8))
    (i : Nat) (back : Cursor → Cursor) (front : List UInt8) (count : i + pairs.length = 32)
    (full : ∀ p ∈ pairs, p.val.length = 2) (saved : Pending arr back i front) :
    scan arr pre s (cursor dst i ⟨pairs,rem⟩) back = ok (.Ok r) ↔
      rest (r.expected_hash.val.map byte) front ((pairs.flatMap Slice.val).map byte) ∧
      names pre.isSome s r := by
  induction pairs generalizing i back front with
  | nil =>
    have eq : i = dst.val.length := by simpa [len] using count
    subst i
    refine (finish arr pre s dst ⟨[],rem⟩ back r).trans ?_
    apply and_congr_left
    intro _
    let z := cursor dst dst.val.length ⟨[],rem⟩
    have endOfInput : (arr (back z).fst.slice).val.map byte = front := by
      rw [saved z len]; simp [z,cursor]
    change r.expected_hash = arr (back z).fst.slice ↔ _
    constructor
    · rintro h
      exact ⟨[],by rw [h,endOfInput,List.append_nil],rfl⟩
    · rintro ⟨xs,h,wire⟩
      have empty := congrArg List.length wire
      simp [encodeHex_length] at empty
      subst xs
      apply Std.Array.ext
      apply List.map_injective_iff.mpr (show Function.Injective byte from fun x y e => congrArg u8of e)
      rwa [endOfInput,← List.append_nil front]
  | cons pair qs ih =>
    have sz := full pair List.mem_cons_self
    obtain ⟨a,b,eq⟩ := List.length_eq_two.mp sz
    simp only [List.length_cons] at count
    rw [one arr pre s dst i pair qs rem a b eq (by omega)]
    have tail : ∀ p ∈ qs, p.val.length = 2 := fun p h => full p (List.mem_cons_of_mem _ h)
    have run := fun x => ih (i+1) _ _ (by omega) tail (write saved (by omega) x)
    simp only [run,List.flatMap_cons,eq,List.map_cons,List.cons_append,List.nil_append,
      ← and_assoc,exists_and_right,next]

/-- All 32 returned bytes are determined by the spelling, and those
    same 64 bytes suffice to reconstruct the entire digest. -/
theorem readback [d : Decoder] (pre : Option String) (s : String) (r : Entry) (init : Digest)
    (pairs : Pairs) (count : pairs.chunks.length = 32) (full : ∀ p ∈ pairs.chunks, p.val.length = 2) :
    scan (Std.Array.from_slice init) pre s (cursor init.to_slice 0 pairs) id = ok (.Ok r) ↔
      (pairs.chunks.flatMap Slice.val).map byte = encodeHex (r.expected_hash.val.map byte) ∧
      names pre.isSome s r := by
  have start : Pending (Std.Array.from_slice init) id 0 [] := by
    intro z len
    rw [id_eq,Std.Array.from_slice_val init _ len]; rfl
  rw [walk _ _ _ _ _ (by simp) _ _ _ _ [] (by simp [count]) full start]
  simp [rest]
end B3sumVerify.Parse
