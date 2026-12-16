import Parse.Path
import Parse.Nibbles

/-! A valid pair advances both cursors and installs one byte in the
    pending writeback. Either invalid nibble halts before that store. -/
open Aeneas Aeneas.Std Result ControlFlow parse_api Checked
namespace B3sumVerify.Parse

private theorem view (pair : Slice U8) (a b : U8) (h : pair.val = [a,b]) :
    Slice.index_usize pair 0#usize = ok a ∧ Slice.index_usize pair 1#usize = ok b := by
  obtain ⟨x,fst,ex⟩ := Checked.succeeds (Slice.index_usize_spec pair 0#usize
    (by change 0 < pair.val.length; simp [h]))
  obtain ⟨y,snd,ey⟩ := Checked.succeeds (Slice.index_usize_spec pair 1#usize
    (by change 1 < pair.val.length; simp [h]))
  simp only [ex,h] at fst; simp only [ey,h] at snd
  exact ⟨fst,snd⟩

private theorem unique (a b x : U8) (p : U8 → Prop) (h : [byte a, byte b] = encodeHex [byte x]) :
    p x ↔ ∃ y, [byte a, byte b] = encodeHex [byte y] ∧ p y := by
  constructor
  · exact fun run => ⟨x,h,run⟩
  · rintro ⟨y,key,run⟩
    rwa [(octet x y).mp (h.symm.trans key)]

private theorem blocked (a b : U8) (no : (∀ i < 16, byte a ≠ hexChar i) ∨ (∀ i < 16, byte b ≠ hexChar i))
    (x : U8) : [byte a,byte b] ≠ encodeHex [byte x] := by
  intro h
  have sz : (byte x).toNat < 256 := (byte x).toBitVec.isLt
  simp only [encodeHex,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons.injEq,and_true] at h
  rcases no with l | r
  · exact l _ (by omega) h.1
  · exact r _ (by omega) h.2

set_option maxHeartbeats 500000 in
theorem advance [d : Decoder] (arr : Slice U8 → Digest) (pre : Option String) (s : String)
    (dst : Slice U8) (i : Nat) (pair : Slice U8) (qs : List (Slice U8)) (rem : Slice U8)
    (a b : U8) (eq : pair.val = [a,b]) (space : i < dst.val.length) (back : Cursor → Cursor) :
    let step := check.parse_check_line_loop.body arr (fun t => t.slice) (fun z => z.fst)
      pre s (cursor dst i ⟨pair::qs,rem⟩) back
    (∃ x, [byte a,byte b] = encodeHex [byte x] ∧
        step = ok (cont (cursor dst (i+1) ⟨qs,rem⟩,fun z => back (put i x z)))) ∨
      (∃ e, step = ok (done (.Err e)) ∧ ∀ x, [byte a,byte b] ≠ encodeHex [byte x]) := by
  obtain ⟨fst,snd⟩ := view pair a b eq
  have lt : i < dst.len.val := space
  simp only [check.parse_check_line_loop.body,cursor,
    actual_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.IteratorIterMut.next,lt,↓reduceDIte,
    core.slice.iter.ChunksExact.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next,
    core.slice.iter.IteratorChunksExact.next,bind_ok,uncurry_apply_pair,fst]
  rcases nibble a with ⟨hi,left,h,lh⟩ | ⟨e,left,no⟩
  · obtain ⟨z,⟨mul,mul'⟩,v⟩ := times16 hi h
    have prod : Std.lift (U8.wrapping_mul 16#u8 hi) = ok z := congrArg ok mul'
    simp only [left,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,And.intro mul prod,snd]
    rcases nibble b with ⟨lo,right,l,rl⟩ | ⟨e,right,no⟩
    · obtain ⟨x,⟨add,add'⟩,repr⟩ := combine a b hi lo z h l v lh rl
      have sum : Std.lift (U8.wrapping_add z lo) = ok x := congrArg ok add'
      refine .inl ⟨x,repr,?_⟩
      simp only [right,bind_ok,And.intro add sum,Option.map_some,put]
    · refine .inr ⟨e,?_,blocked a b (.inr no)⟩
      simp only [right,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,Std.bind_tc_eq,bind_ok]
  · refine .inr ⟨e,?_,blocked a b (.inl no)⟩
    simp only [left,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,
      Std.bind_tc_eq]

theorem one [d : Decoder] (arr : Slice U8 → Digest) (pre : Option String) (s : String)
    (dst : Slice U8) (i : Nat) (pair : Slice U8) (qs : List (Slice U8)) (rem : Slice U8)
    (a b : U8) (eq : pair.val = [a,b]) (space : i < dst.val.length) (back : Cursor → Cursor) (r : Entry) :
    scan arr pre s (cursor dst i ⟨pair::qs,rem⟩) back = ok (.Ok r) ↔
      ∃ x, [byte a, byte b] = encodeHex [byte x] ∧
        scan arr pre s (cursor dst (i+1) ⟨qs,rem⟩) (fun z => back (put i x z)) = ok (.Ok r) := by
  rw [scan,check.parse_check_line_loop,loop.eq_1]
  rcases advance arr pre s dst i pair qs rem a b eq space back with ⟨x,repr,go⟩ | ⟨e,stop,no⟩
  · simp only [go,bind_ok]
    exact unique a b x (fun t => scan arr pre s (cursor dst (i+1) ⟨qs,rem⟩)
      (fun w => back (put i t w)) = ok (.Ok r)) repr
  · simp [stop,no]
end B3sumVerify.Parse
