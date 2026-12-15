import Window

/-! Verification of `output::for_each_output_block`. The callback sees
    exact, non-overlapping C2SP windows up to the first I/O error. No
    assumption that the requested length fits in RAM, a single `usize`,
    or a multiple of the buffer size. -/
open Aeneas Aeneas.Std Result ControlFlow b3sum_api Checked
namespace B3sumVerify

private theorem fits (n : Nat) (cap : Usize) : min n cap.val ≤ Usize.max := by
  have := cap.hBounds
  rw [Usize.max,Usize.numBits]; omega

/-- Specification of the slices to present to a callback if it never fails. -/
def chunks (cap : Usize) (r : Reader) (left : Nat) : List (S U8) :=
  if 0 < left ∧ 0 < cap.val then
    let k := min left cap.val
    piece r k (fits left cap) :: chunks cap (advance r k) (left - k)
  else []
termination_by left
decreasing_by omega

theorem chunks_flatten (cap : Usize) (pos : 0 < cap.val) (r : Reader) (n : Nat) :
    (chunks cap r n).flatMap (fun s => s.val.map byte) = window r n := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    rw [chunks]
    split
    · simp only [List.flatMap_cons,piece_bytes]
      rw [ih _ (by omega),window_split r _ n (by omega)]
    · have e : n = 0 := by omega
      rw [List.flatMap_nil, List.eq_nil_of_length_eq_zero (show (window r n).length = 0 by rw [window_length,e])]

theorem chunk_sizes (cap : Usize) (r : Reader) (n : Nat) :
    ∀ s ∈ chunks cap r n, 0 < s.val.length ∧ s.val.length ≤ cap.val := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    rw [chunks]; split
    · intro s h
      rcases List.mem_cons.mp h with rfl | mem
      · rw [piece_length]; omega
      · exact ih _ (by omega) _ _ mem
    · simp

abbrev Emit (T : Type) := core.ops.function.FnMut T (S U8) (core.result.Result Unit core.io.error.Error)
abbrev Report := core.result.Result Unit err.Error

/-- Pure left-to-right callback specification. This is separate from
    the extracted loop's array borrows, integer operations and control flow. -/
def deliver {T : Type} (f : Emit T) (e : T) : List (S U8) → Result Report
  | [] => ok (.Ok ())
  | x :: rest => Std.bind (f.call_mut e x) fun (reply,e') =>
    match reply with
    | .Ok _ => deliver f e' rest
    | .Err err => ok (.Err (.Io err))

/-- `Sent f s xs t` records *successful* calls on precisely this list of
    chunks, in order, with every returned callback state threaded through. -/
inductive Sent {T : Type} (f : Emit T) : T → List (S U8) → T → Prop where
  | nil (s) : Sent f s [] s
  | cons {s s' t x rest} : f.call_mut s x = ok (.Ok (), s') → Sent f s' rest t → Sent f s (x :: rest) t

variable {T : Type}

private theorem deliver_ok (f : Emit T) (s : T) (xs : List (S U8)) :
    deliver f s xs = ok (.Ok ()) ↔ ∃ t, Sent f s xs t := by
  induction xs generalizing s with
  | nil => exact ⟨fun _ => ⟨s,.nil s⟩,fun _ => rfl⟩
  | cons x rest ih =>
    rw [deliver]
    constructor
    · intro h
      cases reply : f.call_mut s x with
      | div => rw [reply,bind_div] at h; exact False.elim (div_not_ok h)
      | vis a k => rw [reply,bind_vis] at h; exact False.elim (vis_not_ok h)
      | ret v =>
        obtain ⟨b,s'⟩ := v
        rw [reply,bind_ok] at h
        cases b with
        | Err => simp only [ok.injEq,reduceCtorEq] at h
        | Ok =>
          obtain ⟨t,success⟩ := (ih s').mp h
          exact ⟨t,.cons reply success⟩
    · rintro ⟨t,trace⟩
      cases trace with
      | cons first tail =>
        rw [first,bind_ok]
        exact (ih _).mpr ⟨t,tail⟩

private theorem deliver_append {f : Emit T} {s t : T} {xs : List (S U8)}
    (trace : Sent f s xs t) (ys : List (S U8)) : deliver f s (xs ++ ys) = deliver f t ys := by
  induction trace with
  | nil => rfl
  | cons first _ ih => rw [List.cons_append,deliver,first,bind_ok]; exact ih

/- The checked dev and wrapping release arithmetic give the same values. -/
private theorem as_u64 (n : Usize) : (UScalar.cast .U64 n).val = n.val := by
  rw [UScalar.cast_val_eq,UScalarTy.U64_numBits_eq,Nat.mod_eq_of_lt (usize_lt_2_64 n)]

private theorem take_count (n : U64) (cap : Usize) :
    ∃ (m : U64) (k : Usize), core.cmp.min core.cmp.OrdU64 n (UScalar.cast .U64 cap) = ok m ∧
      Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from m = ok (.Ok k) ∧
      k.val = min n.val cap.val := by
  have smallest (a b : U64) : ∃ m : U64, core.cmp.min core.cmp.OrdU64 a b = ok m ∧
      m.val = min a.val b.val := by
    unfold core.cmp.min core.cmp.OrdU64 core.cmp.impls.OrdU64.min
    by_cases h : b.val < a.val
    · refine ⟨b, ?_, by omega⟩; simp [h]
    · refine ⟨a, ?_, by omega⟩; simp [h]
  obtain ⟨m,hm,v⟩ := smallest n (UScalar.cast .U64 cap)
  rw [as_u64] at v
  have lt : m.val < 2 ^ UScalarTy.Usize.numBits := by have := cap.hBounds; omega
  have fits : m.val ≤ UScalar.max .Usize := by rw [UScalar.max]; omega
  refine ⟨m,UScalar.cast .Usize m,hm,?_,?_⟩
  · simp [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,core.num.tryFromUScalar,fits]
  · rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt lt,v]

private theorem writable {cap : Usize} (block : A U8 cap) (k : Usize) (h : k.val ≤ cap.val) :
    ∃ (s : S U8) (write : S U8 → A U8 cap),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) block ⟨k⟩ = ok (s,write) ∧
      s.val.length = k.val ∧ ∀ x : S U8, x.val.length = k.val →
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (write x) ⟨k⟩ = ok x := by
  obtain ⟨⟨s,back⟩,get,_,size,store⟩ := succeeds
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨k⟩ block.to_slice
      (by simp [Slice.length,block.property,h]))
  refine ⟨s,fun x => block.from_slice (back x),?_,size,?_⟩
  · simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      Slice.index_mut_SliceIndexRangeToUsizeSliceInst,get]
    exact bind_ok _ _
  · intro x len
    let b := block.from_slice (back x)
    have eq : b.val = x.val ++ block.val.drop k.val := by
      have sz : (back x).val.length = cap.val := by
        rw [store x,List.length_setSlice!,Std.Array.val_to_slice,block.property]
      rw [Std.Array.from_slice_val _ _ sz,store x,Std.Array.val_to_slice,List.setSlice!,List.take_zero,
        List.nil_append,len,block.property,Nat.sub_zero,Nat.min_eq_left h,
        List.take_of_length_le (by rw [len]),Nat.zero_add]
    obtain ⟨z,read,view,_⟩ := succeeds
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨k⟩ b.to_slice
        (by simp [Slice.length,b.property,h]))
    have same : z = x := by
      apply Slice.ext
      rw [view,List.slice,List.drop_zero,Std.Array.val_to_slice,eq]
      change (x.val ++ _).take k.val = x.val
      rw [List.take_append_of_le_length (by rw [len]),List.take_of_length_le (by rw [len])]
    simp only [core.array.Array.index, core.ops.index.IndexSlice,
      Slice.index_SliceIndexRangeToUsizeSliceInst,read,same,b]

section
variable [rt : B3sumRuntime]

/-- Exact externally visible action of a non-empty iteration. Fill only
    the requested prefix, reborrow precisely that prefix for `emit`, and
    keep its state only on success. In particular the final partial block
    never includes the stale buffer suffix. -/
theorem emit_step (hc : ReaderContract rt) (f : Emit T) (e : T)
    {cap : Usize} (block : A U8 cap) (r : Reader) (len : U64)
    (msg : r.data.length < 2^64) (room : r.pos + len.val < 2^64) (nonempty : 0 < len.val) :
    let n := min len.val cap.val
    ∃ (left : U64) (buf : A U8 cap), left.val = len.val - n ∧
      output.for_each_output_block_loop.body f r len e block =
        Std.bind (f.call_mut e (piece r n (fits len.val cap))) fun (result,next) =>
          match result with
          | .Ok _ => ok (cont (advance r n, left, next, buf))
          | .Err err => ok (done (.Err (.Io err))) := by
  intro n
  have go : len > 0#u64 := by rw [gt_iff_lt,UScalar.lt_equiv,lit]; exact nonempty
  obtain ⟨m,k,choose,cast,sz⟩ := take_count len cap
  obtain ⟨s,back,get,size,reload⟩ := writable block k (by omega)
  have size' : s.val.length = n := size.trans sz
  let data := piece r n (fits len.val cap)
  have run : blake3_servil.wrappers.OutputReader.fill r s = ok (advance r n,data) := by
    rw [blake3_servil.wrappers.OutputReader.fill,hc.fill r s msg (by omega)]
    simp only [data,size']
  have reborrow := reload data (by unfold data; rw [piece_length,sz])
  have hle : (UScalar.cast .U64 k).val ≤ len.val := by rw [as_u64]; omega
  obtain ⟨left,sub,v,_⟩ := succeeds (UScalar.sub_spec (x := len) (y := UScalar.cast .U64 k) hle)
  have wrap : Std.U64.wrapping_sub len (UScalar.cast .U64 k) = left := wrapSub _ _ _ hle v
  refine ⟨left,back data,by rw [v,as_u64,sz],?_⟩
  simp only [output.for_each_output_block_loop.body,go,↓reduceIte,Std.lift,bind_ok,choose,cast,
    core.result.Result.expect,get,uncurry_apply_pair,run,reborrow,And.intro sub wrap]
  apply congrArg (Std.bind (f.call_mut e data))
  funext ⟨result,next⟩
  cases result <;> simp only [uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    err.Error.Insts.CoreConvertFromError.from,bind_ok,bind_tc_ok]

private theorem emit_loop (hc : ReaderContract rt) (f : Emit T) (e : T)
    {cap : Usize} (pos : 0 < cap.val) (block : A U8 cap) (r : Reader) (len : U64)
    (msg : r.data.length < 2^64) (room : r.pos + len.val < 2^64) :
    output.for_each_output_block_loop f r len e block = deliver f e (chunks cap r len.val) := by
  induction hn : len.val using Nat.strong_induction_on generalizing len r block e with
  | ind n ih =>
    rw [output.for_each_output_block_loop,loop.eq_1,chunks]
    by_cases h : 0 < n
    · obtain ⟨left,buf,size,step⟩ := emit_step hc f e block r len msg room (by omega)
      rw [ite_eq_left (And.intro h pos),deliver,← hn]
      simp only [step,Std.bind_assoc]
      apply congrArg (Std.bind _)
      funext ⟨result,next⟩
      cases result
      · simp only [bind_ok]
        exact ih _ (by omega) next buf (advance r _) left msg (by simp only [advance]; omega) size
      · simp only [bind_ok]
    · have stop : ¬len > 0#u64 := by rw [gt_iff_lt,UScalar.lt_equiv,lit]; omega
      simp only [output.for_each_output_block_loop.body,stop,h,false_and,↓reduceIte,bind_ok,deliver]

/-- An empty request requires no fill and no callback law, even for a
    reader already at the last legal position. -/
theorem emit_zero (f : Emit T) (e : T) (cap : Usize) (r : Reader) :
    output.for_each_output_block cap f r 0#u64 e = ok (.Ok ()) := by
  unfold output.for_each_output_block output.for_each_output_block_loop
  rw [loop.eq_1]
  simp only [output.for_each_output_block_loop.body, gt_iff_lt, lt_self_iff_false, ↓reduceIte, bind_ok]

/-- The actual `b3sum` generic XOF loop is the callback fold over exactly
    `chunks`, for positive capacities (including 64 and 4096), all three
    modes, legal positions and lengths, and arbitrary callback behavior. -/
theorem emit_blocks_exact (hc : ReaderContract rt) (f : Emit T) (e : T)
    (cap : Usize) (pos : 0 < cap.val) (r : Reader) (len : U64)
    (msg : r.data.length < 2^64) (room : r.pos + len.val < 2^64) :
    output.for_each_output_block cap f r len e = deliver f e (chunks cap r len.val) :=
  emit_loop hc f e pos _ r len msg room

/-- A normal successful return is possible exactly along the complete
    ordered trace. Concatenating its callback bytes recovers the C2SP
    output starting at the reader position. -/
theorem emit_blocks_c2sp (hc : ReaderContract rt) (f : Emit T) (e : T)
    (cap : Usize) (pos : 0 < cap.val) (r : Reader) (len : U64)
    (msg : r.data.length < 2^64) (room : r.pos + len.val < 2^64) :
    let xs := chunks cap r len.val
    (output.for_each_output_block cap f r len e = ok (.Ok ()) ↔ ∃ stop, Sent f e xs stop) ∧
    xs.flatMap (fun s => s.val.map byte) = (xof r.mode r.data (r.pos + len.val)).drop r.pos := by
  rw [emit_blocks_exact hc f e cap pos r len msg room]
  exact ⟨deliver_ok .., chunks_flatten cap pos r len.val⟩

/-- An error after any successfully emitted prefix returns that exact
    error, irrespective of the callback's behavior on later chunks. -/
theorem emit_blocks_error (hc : ReaderContract rt) (f : Emit T) (e : T)
    (cap : Usize) (pos : 0 < cap.val) (r : Reader) (len : U64)
    (msg : r.data.length < 2^64) (room : r.pos + len.val < 2^64)
    (pre : List (S U8)) (x : S U8) (rest : List (S U8)) (s t : T) (err : core.io.error.Error)
    (at_call : chunks cap r len.val = pre ++ x :: rest) (sent : Sent f e pre s)
    (failed : f.call_mut s x = ok (.Err err,t)) :
    output.for_each_output_block cap f r len e = ok (.Err (.Io err)) := by
  rw [emit_blocks_exact hc f e cap pos r len msg room, at_call, deliver_append sent,deliver,failed,bind_ok]
end
end B3sumVerify
