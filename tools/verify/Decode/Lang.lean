import Decode.Bytes

/-! Escape language, independent of indices, matching order and integer
    representation. The parser's additional NUL and U+FFFD checks come
    *after* decoding. A backslash produced by a token is data. -/
open Aeneas Aeneas.Std Result decode_api
namespace B3sumVerify.Escape

abbrev Digit := Fin 16
def ascii (d : Digit) := hexChar d.val

def digits (xs : List Digit) := String.ofList (xs.map fun d => Char.ofNat (ascii d).toNat)

def number : List Digit → Nat
  | [] => 0
  | d :: ds => d.val * 16^ds.length + number ds

/-- The text **after** a backslash, and the single scalar it denotes. -/
inductive Token : String → Char → Prop
  | lf : Token "n" '\n'
  | cr : Token "r" '\r'
  | tab : Token "t" '\t'
  | slash : Token "\\" '\\'
  | hex (a b : Digit) (low : 16*a.val + b.val ≤ 127) :
      Token ("x" ++ digits [a,b]) (Char.ofNat (16*a.val + b.val))
  | unicode (ds : List Digit) (positive : 1 ≤ ds.length) (small : ds.length ≤ 6)
      (valid : (number ds).isValidChar) :
      Token ("u{" ++ digits ds ++ "}") (Char.ofNat (number ds))

inductive Reads : String → String → Prop
  | literal (s : String) (plain : '\\' ∉ s.toList) : Reads s s
  | more (a : String) (plain : '\\' ∉ a.toList) {t : String} {c : Char} (escape : Token t c)
      {s r : String} (tail : Reads s r) : Reads (a ++ "\\" ++ t ++ s) (a ++ String.ofList [c] ++ r)

private theorem asciiFacts : ∀ d : Digit,
    String.utf8EncodeChar (Char.ofNat (ascii d).toNat) = [ascii d] ∧
      Char.ofNat (ascii d).toNat ≠ '}' := by decide +kernel

theorem encoded (ds : List Digit) : raw (digits ds) = ds.map ascii := by
  simp only [raw,digits,String.toUTF8_eq_toByteArray,String.toByteArray_ofList,List.utf8Encode,
    List.toList_data_toByteArray]
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.map_cons,List.flatMap_cons,(asciiFacts d).1,List.singleton_append,ih]

theorem length (ds : List Digit) : (digits ds).utf8ByteSize = ds.length := by
  rw [← width,encoded,List.length_map]

theorem noBrace (ds : List Digit) : '}' ∉ (digits ds).toList := by
  simp only [digits,String.toList_ofList,List.mem_map]
  rintro ⟨d,_,eq⟩; exact (asciiFacts d).2 eq

theorem unique {a b : Digit} (eq : ascii a = ascii b) : a = b := by
  have same := congrArg UInt8.toNat eq
  rw [ascii,ascii,Parse.spelling a.val a.isLt,Parse.spelling b.val b.isLt] at same
  apply Fin.ext;split_ifs at same <;> omega

/-- Do not assume a correct hex callback in the decoder slice. -/
theorem digit (b : U8) :
    (∃ d : Digit, byte b = ascii d ∧ ∃ v, check.hex_half_byte b = ok (.Ok v) ∧ v.val = d.val) ∨
    (∃ e, check.hex_half_byte b = ok (.Err e) ∧ ∀ d : Digit, byte b ≠ ascii d) := by
  have same : check.hex_half_byte = parse_api.check.hex_half_byte := by rfl'
  rw [same]
  rcases Parse.nibble b with ⟨x,h,lt,e⟩ | ⟨err,h,bad⟩
  · exact .inl ⟨⟨x.val,lt⟩,e,x,h,rfl⟩
  · exact .inr ⟨err,h,fun d => bad d.val d.isLt⟩
end B3sumVerify.Escape
