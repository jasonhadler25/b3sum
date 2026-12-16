import Decode.Lead
open Aeneas Aeneas.Std Result ControlFlow decode_api
namespace B3sumVerify.Escape

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem nonempty {b : String} {c : Char} {xs : List Char} (eq : b.toList = c :: xs) : b ≠ "" := by
  rintro rfl;contradiction

/-- A one-letter escape and an arbitrary tail. Its output is appended
    to the accumulator, never interpreted as another escape. -/
theorem short (a b acc : String) (c decoded : Char) (free : '\\' ∉ a.toList)
    (pair : c = 'n' ∧ decoded = '\n' ∨ c = 'r' ∧ decoded = '\r' ∨ c = 't' ∧ decoded = '\t' ∨
      c = '\\' ∧ decoded = '\\')
    (fit : Fits (a ++ "\\" ++ (String.ofList [c] ++ b))) :
    read (a ++ "\\" ++ (String.ofList [c] ++ b)) acc =
      ok (cont (b,acc ++ a ++ String.ofList [decoded])) := by
  have cons : (String.ofList [c] ++ b).toList = c :: b.toList := by simp
  have one : (String.ofList [c]).utf8ByteSize = 1 := by
    rcases pair with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
  obtain ⟨i,n,p,find,size,sub,guard,frontVal,j,inc,tail⟩ := lead _ _ free fit
  obtain ⟨it,rest,chars,next⟩ := first _ _ _ cons
  have cut := after (String.ofList [c]) b 1#usize one.symm
  simp only [read,check.unescape_loop0.body,find,bind_ok,size,sub,guard.mpr (nonempty cons),↓reduceIte,
    frontVal,inc,tail,chars,next,uncurry_apply_pair,core.option.Option.unwrap,Result.ofOption,alloc.string.String.push_str]
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp +decide only [alloc.string.String.push,bind_ok,cut,↓reduceIte]

theorem unknown (a b acc : String) (c : Char) (xs : List Char) (free : '\\' ∉ a.toList)
    (fit : Fits (a ++ "\\" ++ b)) (head : b.toList = c :: xs)
    (bad : c ≠ 'n' ∧ c ≠ 'r' ∧ c ≠ 't' ∧ c ≠ '\\' ∧ c ≠ 'x' ∧ c ≠ 'u') :
    read (a ++ "\\" ++ b) acc = ok (done invalid) := by
  obtain ⟨i,n,p,find,size,sub,guard,frontVal,j,inc,tail⟩ := lead _ _ free fit
  obtain ⟨it,rest,chars,next⟩ := first _ _ _ head
  simp only [read,check.unescape_loop0.body,find,bind_ok,size,sub,guard.mpr (nonempty head),↓reduceIte,
    frontVal,inc,tail,chars,next,uncurry_apply_pair,core.option.Option.unwrap,Result.ofOption,alloc.string.String.push_str,bad]
  simp [invalid,decode_api.core.fmt.Arguments.from_str,decode_api.toStr,alloc.fmt.format,core.hint.must_use,
    parse_api.core.fmt.Arguments.from_str,parse_api.alloc.fmt.format,parse_api.core.hint.must_use,parse_api.toStr]
end B3sumVerify.Escape
