import Decode.Output

/-! Connect bytes *inside* untrusted Unicode text to the delimiter
    searched for by the checkfile reader. UTF-8 scalar counts alone do
    not establish the result. -/
open Aeneas Aeneas.Std Result
namespace B3sumVerify.Escape
open Parse

private theorem lfByte (c : Char) (found : 10 ∈ String.utf8EncodeChar c) : c = '\n' := by
  obtain ⟨i,hi,h⟩ := List.getElem_of_mem found
  have one : (String.utf8EncodeChar c)[i].IsUTF8FirstByte := by rw [h];decide
  have z := UInt8.isUTF8FirstByte_getElem_utf8EncodeChar.mp one
  subst i
  have prefixByte := List.getElem_cons_drop hi
  rw [h,List.drop_zero] at prefixByte
  obtain ⟨t,eq⟩ := front (s := String.ofList [c]) (a := "\n")
    (b := (String.utf8EncodeChar c).drop 1) (by
      rw [raw,String.toUTF8_eq_toByteArray,String.toByteArray_ofList,List.utf8Encode_singleton,
        List.toList_data_toByteArray];exact prefixByte.symm)
  have chars := congrArg String.toList eq
  simp only [String.toList_append,String.toList_ofList] at chars
  exact (List.cons.inj chars).1

private theorem noLF (s : String) (free : '\n' ∉ s.toList) : 10 ∉ raw s := by
  have flat : raw s = s.toList.flatMap String.utf8EncodeChar := by
    rw [raw,String.toUTF8_eq_toByteArray,← (show String.ofList s.toList = s from String.ofList_toList),
      String.toByteArray_ofList,List.utf8Encode,List.toList_data_toByteArray,String.toList_ofList]
  rw [flat]
  intro h
  obtain ⟨c,i,b⟩ := List.mem_flatMap.mp h
  exact free (lfByte c b ▸ i)

private theorem body (bsd : Bool) (s : String) (h : Digest) (good : valid s) :
    Line.lf ∉ (raw (wire (marker s) bsd h (text s))).map u8of := by
  have plain : '\n' ∉ (text s).toList := fun hit => Bool.noConfusion ((clean s good).2 _ hit)
  have hash := (reserved h).2.2.2.2
  have safe : '\n' ∉ (wire (marker s) bsd h (text s)).toList := by
    cases f : marker s <;> cases bsd <;> simp [wire,Parse.lead,columns,plain,hash]
  intro h
  obtain ⟨x,l,eq⟩ := List.mem_map.mp h
  have e : x = 10 := congrArg byte eq
  exact noLF _ safe (e ▸ l)

/-- Includes the marker and final LF. Hash + 2 spaces + LF costs 67
    bytes, or 77 for the BSD tag, delimiters, hash and LF. -/
def cost (bsd : Bool) (s : String) := (shownText s).utf8ByteSize + if bsd then 77 else 67

def packet (bsd : Bool) (s : String) (h : Digest) := (raw (outputLine bsd s h)).map u8of

theorem countBytes (bsd : Bool) (s : String) (h : Digest) :
    (packet bsd s h).length = cost bsd s := by
  have value : raw (hexText h) = encodeHex (h.val.map byte) := Parse.text h
  have digits : (hexText h).utf8ByteSize = 64 := by rw [← Escape.width,value,encodeHex_length];simp
  rw [packet,List.length_map,Escape.width]
  cases bsd <;>
    simp only [outputLine,wire,columns,cost,shownText,↓reduceIte,Bool.false_eq_true,String.utf8ByteSize_append,
      digits,show "BLAKE3 (".utf8ByteSize = 8 by rfl,show ") = ".utf8ByteSize = 4 by rfl,
      show "  ".utf8ByteSize = 2 by rfl,show "\n".utf8ByteSize = 1 by rfl] <;> omega

/-- No LF appears inside the rendered UTF-8 bytes. A byte reader sees
    exactly this frame, regardless of how much follows. -/
theorem boundary (bsd : Bool) (s : String) (h : Digest) (good : valid s) (tail : List U8) :
    Line.frame (packet bsd s h ++ tail) = packet bsd s h ∧
    Line.suffix (packet bsd s h ++ tail) = tail := by
  have sep := body bsd s h good
  have last : (raw "\n").map u8of = [Line.lf] := rfl
  simp only [packet,outputLine,append,List.map_append,last,List.append_assoc,List.singleton_append]
  rw [Line.frame,Line.suffix,List.idxOf_append,ite_eq_right sep,List.idxOf_cons_self,Nat.zero_add,
    List.take_length_add_append,List.drop_length_add_append,List.drop_succ_cons,List.drop_zero]
  exact ⟨rfl,rfl⟩

theorem source (bsd : Bool) (s : String) (h : Digest) :
    (outputLine bsd s h).toUTF8 = manifest_api.encoded (packet bsd s h) := by
  apply ByteArray.ext
  apply _root_.Array.toList_inj.mp
  rw [packet]
  change _ = (((raw _).map u8of).map byte).toArray.toList
  rw [map_byte_u8of,List.toList_toArray];rfl
end B3sumVerify.Escape
