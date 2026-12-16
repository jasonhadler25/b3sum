import Parse.Pairs

/-! Factor the three Rust callbacks out of the actual entry point. The
    subsequent wire-language theorem will not mention this selector. -/
open Aeneas Aeneas.Std Result parse_api parse_api.check.parse_check_line
namespace B3sumVerify.Parse

def pop (c : Char) (s : String) : String :=
  (([c].isPrefixOf? s.toList.reverse).map fun tail => String.ofList tail.reverse).getD s

def trim (s : String) := pop (Char.ofNat 13) (pop (Char.ofNat 10) s)

def cut (s : String) := ([Char.ofNat 92].isPrefixOf? s.toList).map String.ofList

def tag (body : String) := ("BLAKE3 (".toList.isPrefixOf? body.toList).map String.ofList

def lastPair (t : String) :=
  (splitFirst ") = ".toList.reverse t.toList.reverse).map fun p =>
    (String.ofList p.2.reverse,String.ofList p.1.reverse)

def firstPair (t : String) :=
  (splitFirst "  ".toList t.toList).map fun p => (String.ofList p.1,String.ofList p.2)

def fields (s : String) : Option (String × String) :=
  let body := (cut s).getD s
  ((tag body).bind lastPair).map Prod.swap |>.or (firstPair body)

private theorem suffix (s : String) (c : Char) : ∃ o,
    core.str.Str.strip_suffix Char.Insts.CoreStrPatternPattern s c = ok o ∧
    core.option.Option.unwrap_or o s = pop c s := by
  rw [core.str.Str.strip_suffix]
  refine ⟨_,rfl,?_⟩
  unfold pop
  cases ([c].isPrefixOf? s.toList.reverse) <;> rfl

private theorem marker (s : String) :
    core.str.Str.strip_prefix Char.Insts.CoreStrPatternPattern s (Char.ofNat 92) = ok (cut s) := rfl

private theorem tagged (s : String) :
    core.str.Str.strip_prefix SharedBStr.Insts.CoreStrPatternPattern s (parse_api.toStr "BLAKE3 (") =
      ok (tag s) := rfl

private theorem last (x : Option String) :
    core.option.Option.and_then
      closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrOptionPairShared2StrShared3Str x () =
      ok (x.bind lastPair) := by
  cases x with
  | none => rfl
  | some s => exact bsd_split s

private theorem flip (x : Option (String × String)) :
    core.option.Option.map
      closure_1.Insts.CoreOpsFunctionFnOnceTuplePairShared1StrShared2StrPairShared3StrShared4Str x () =
      ok (x.map Prod.swap) := by
  rcases x with _|⟨a,b⟩
  · rfl
  · simp [core.option.Option.map,bsd_order]

private theorem fallback (x : Option (String × String)) (s : String) :
    core.option.Option.or_else
      closure_2.Insts.CoreOpsFunctionFnOnceTupleOptionPairShared1StrShared2Str x s =
      ok (x.or (firstPair s)) := by
  cases x with
  | none => exact gnu_split s
  | some _ => rfl

private theorem orDefault (o : Option String) (s : String) :
    core.option.Option.unwrap_or o s = o.getD s := by cases o <;> rfl

private theorem double : 2#usize * 32#usize = ok 64#usize ∧
    Usize.wrapping_mul 2#usize 32#usize = 64#usize := by
  obtain ⟨x,⟨call,wrap⟩,v⟩ := mul_usize_both 2#usize 32#usize (by
    have h := usize_max_ge; rw [UScalar.max_USize_eq] at h; rw [Checked.lit,Checked.lit]; omega)
  have : x = 64#usize := UScalar.eq_of_val_eq v
  rw [← this]; exact ⟨call,wrap⟩

def accepts [Decoder] (s : String) (r : Entry) : Prop :=
  s ≠ "" ∧ ∃ h path, fields s = some (h,path) ∧
    h.toUTF8.data.toList = encodeHex (r.expected_hash.val.map byte) ∧ names (cut s).isSome path r

set_option maxHeartbeats 820000 in
/-- In particular the selector is *not* allowed to fall back to the GNU
    form on an error after discovering a tagged digest field. -/
theorem selected [d : Decoder] (line : String) (r : Entry) :
    check.parse_check_line line = ok (.Ok r) ↔ accepts (trim line) r := by
  obtain ⟨lf,l,trimL⟩ := suffix line (Char.ofNat 10)
  obtain ⟨cr,c,trimC⟩ := suffix (pop (Char.ofNat 10) line) (Char.ofNat 13)
  change core.option.Option.unwrap_or cr _ = trim line at trimC
  simp only [check.parse_check_line,l,bind_ok,Std.lift,trimL,c,trimC,core.str.Str.is_empty,
    decide_eq_true_eq,accepts]
  generalize trim line = t
  split
  · simp_all [parse_api.core.fmt.Arguments.from_str,alloc.fmt.format,core.hint.must_use]
  rename_i nonempty
  simp only [nonempty,ne_eq,not_false_eq_true,true_and,marker,bind_ok,orDefault,tagged,last,flip,fallback]
  unfold fields
  generalize (((tag ((cut t).getD t)).bind lastPair).map Prod.swap).or (firstPair ((cut t).getD t)) = result
  rcases result with _|⟨h,s⟩
  · simp [parse_api.core.fmt.Arguments.from_str,alloc.fmt.format,core.hint.must_use]
  simp only [Option.some.injEq,Prod.mk.injEq,and_assoc,exists_and_left,exists_eq_left',
    uncurry_apply_pair,← field]
  cases read : core.str.Str.as_bytes h with
  | div => simp [bind_div,div_not_ok]
  | vis e k => simp [bind_vis,vis_not_ok]
  | ret bs =>
    simp only [bind_ok,output_length,double,UScalar.eq_equiv,Checked.lit,
      Result.ok.injEq,exists_eq_left']
    change (if bs.val.length = 64 then _ else _) = _ ↔ _
    split
    · rename_i len
      obtain ⟨pairs,make,count,full,flat,_⟩ := paired bs len
      have inv := readback (cut t) s r (Std.Array.repeat 32#usize 0#u8) pairs count full
      rw [flat] at inv
      simp only [len,true_and,Std.Array.to_slice_mut,uncurry_apply_pair,bind_ok,
        core.slice.Slice.iter_mut,make,actual_api.core.iter.traits.iterator.Iterator.zip.trait_default,
        core.iter.traits.collect.IntoIterator.Blanket.into_iter]
      exact inv
    · rename_i len
      simp [len,parse_api.core.fmt.Arguments.from_str,alloc.fmt.format,core.hint.must_use]
end B3sumVerify.Parse
