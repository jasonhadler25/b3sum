import Packet

/-! What bytes does the writer report? Every offer is nonempty; even
    an over-report credits only the available bytes. An interruption
    credits nothing but can change the state of the next call. -/
open Aeneas Aeneas.Std Result b3sum_api Checked
namespace B3sumVerify.Writes

abbrev IORes := Packet.IORes
abbrev Call (R : Type) := R → S U8 → Result (IORes Usize × R)
abbrev Write (R : Type) := core.ops.function.FnMut R (S U8) (IORes Usize)
abbrev State (R : Type) := S U8 × R × Usize
abbrev Answer := Usize × IORes Unit

/-- Taking and dropping an overlarge count has the same effect as
    crediting the entire offer. No `Write` contract is needed. -/
def rest (b : S U8) (n : Usize) : S U8 :=
  .from (b.val.drop n.val) (by rw [List.length_drop]; exact Nat.le_trans (Nat.sub_le ..) b.property)

theorem rest_val (b : S U8) (n : Usize) : (rest b n).val = b.val.drop n.val :=
  Slice.from_val _ _

variable {R : Type}
section
variable [files : FileCalls]

def writeZero : Packet.Err :=
  files.makeError .WriteZero (b3sum_api.toStr "failed to write whole buffer to stdout")

/-- `data` concatenates just the prefixes credited on successful
    calls, in call order. Zero and fatal errors end the trace. -/
inductive Trace (call : Call R) : R → S U8 → List U8 → IORes Unit → Prop
  | empty {s b} (h : b.val.length = 0) : Trace call s b [] (.Ok ())
  | zero {s b t} (ne : 0 < b.val.length) (reply : call s b = ok (.Ok 0#usize,t)) :
      Trace call s b [] (.Err writeZero)
  | error {s b e t} (ne : 0 < b.val.length) (reply : call s b = ok (.Err e,t))
      (fatal : files.kind e ≠ .Interrupted) : Trace call s b [] (.Err e)
  | retry {s b e t data z} (ne : 0 < b.val.length) (reply : call s b = ok (.Err e,t))
      (again : files.kind e = .Interrupted) (more : Trace call t b data z) :
      Trace call s b data z
  | wrote {s b t n data z} (ne : 0 < b.val.length) (reply : call s b = ok (.Ok n,t))
      (progress : 0 < n.val) (more : Trace call t (rest b n) data z) :
      Trace call s b (b.val.take n.val ++ data) z

/-- The reported data are an exact prefix; no success with missing
    bytes, and no reported failure once all bytes have been credited. -/
theorem Trace.account {call : Call R} {s b data z} (path : Trace call s b data z) :
    data = b.val.take data.length ∧ data.length ≤ b.val.length ∧
    (z = .Ok () ↔ data.length = b.val.length) := by
  induction path with
  | empty h => simp [h]
  | zero h _ | error h _ _ => simp [Nat.ne_of_gt h]
  | retry _ _ _ _ ih => exact ih
  | @wrote s b t n data z _ _ _ _ ih =>
    obtain ⟨layout,fit,last⟩ := ih
    simp only [rest_val,List.length_drop] at layout fit last
    rw [List.length_append,List.length_take,last]
    refine ⟨?_,by omega,by omega⟩
    rw [List.take_add,← List.take_eq_take_min,← List.drop_eq_drop_min,← layout]

/-- Even on an error we can recover the final offered slice. The failing
    call reports zero or the same non-retryable error, not success. -/
theorem Trace.last {call : Call R} {s b data e} (path : Trace call s b data (.Err e)) :
    ∃ r tail t, b.val = data ++ tail.val ∧ 0 < tail.val.length ∧
      ((call r tail = ok (.Ok 0#usize,t) ∧ e = writeZero) ∨
       (call r tail = ok (.Err e,t) ∧ files.kind e ≠ .Interrupted)) := by
  generalize eq : core.result.Result.Err e = z at path
  induction path with
  | empty => cases eq
  | @zero s b t h reply => exact ⟨s,b,t,rfl,h,.inl ⟨reply,by cases eq; rfl⟩⟩
  | @error s b e' t h reply fatal => cases eq; exact ⟨s,b,t,rfl,h,.inr ⟨reply,fatal⟩⟩
  | retry _ _ _ _ ih => exact ih eq
  | @wrote s b t n data z _ _ _ _ ih =>
    obtain ⟨r,tail,u,layout,ne,reply⟩ := ih eq
    refine ⟨r,tail,u,?_,ne,reply⟩
    rw [List.append_assoc,← layout,rest_val,List.take_append_drop]
end

/-- Arithmetic of the extracted loop. The *specification* in `Trace`
    uses plain lists, without a machine-width accumulator or `min`. -/
def width (b : S U8) (n : Usize) := core.cmp.impls.OrdUsize.min n b.len

theorem width_val (b : S U8) (n : Usize) : (width b n).val = min n.val b.val.length := by
  unfold width; rw [core.cmp.impls.OrdUsize.min_val]; rfl

theorem advance (b : S U8) (n k : Usize) (fit : k.val + b.val.length ≤ Usize.max) :
    (Packet.next k (width b n)).val = k.val + (b.val.take n.val).length ∧
    (Packet.next k (width b n)).val + (rest b n).val.length ≤ Usize.max := by
  have bound : k.val + (width b n).val ≤ Usize.max := by rw [width_val]; omega
  rw [(Packet.advance k _ bound).2,width_val,List.length_take]
  rw [rest_val,List.length_drop]; omega

private theorem offered (b : S U8) (n : Usize) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      b ⟨width b n⟩ = ok (rest b n) := by
  have bound : (width b n).val ≤ b.val.length := by rw [width_val]; omega
  obtain ⟨c,call,view,_⟩ := succeeds
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨width b n⟩ b bound)
  have same : c = rest b n := by
    apply Slice.ext
    rw [rest_val,view,width_val,← List.drop_eq_drop_min]
  rw [Slice.index_SliceIndexRangeFromUsizeSliceInst,call,same]

variable [files : FileCalls]

def react (b : S U8) (k : Usize) (z : IORes Usize) (t : R) : ControlFlow (State R) Answer :=
  match z with
  | .Ok n => if n.val = 0 then .done (k,.Err writeZero)
    else .cont (rest b n,t,Packet.next k (width b n))
  | .Err e => if files.kind e = .Interrupted then .cont (b,t,k) else .done (k,.Err e)

theorem empty (d : Write R) (b : S U8) (s : R) (k : Usize) (h : b.val.length = 0) :
    output.write_all_with_loop.body d b s k = ok (.done (k,.Ok ())) := by
  simp only [output.write_all_with_loop.body,core.slice.Slice.is_empty,Slice.length,h,
    bind_ok,decide_eq_true_eq,↓reduceIte]

/-- One actual iteration: check both the arithmetic and the sub-slice
    operation before the loop is permitted to continue. -/
theorem request (d : Write R) (b : S U8) (s : R) (k : Usize)
    (ne : 0 < b.val.length) (fit : k.val + b.val.length ≤ Usize.max) :
    output.write_all_with_loop.body d b s k =
      Std.bind (d.call_mut s b) (fun (z,t) => ok (react b k z t)) := by
  simp only [output.write_all_with_loop.body,core.slice.Slice.is_empty,Slice.length,
    bind_ok,decide_eq_true_eq,Nat.ne_of_gt ne,↓reduceIte]
  congr 1; funext ⟨z,t⟩
  cases z with
  | Ok n =>
    have bound : k.val + (width b n).val ≤ Usize.max := by rw [width_val]; omega
    have add : k + width b n = ok (Packet.next k (width b n)) ∧
        Std.lift (Usize.wrapping_add k (width b n)) = ok (Packet.next k (width b n)) :=
      ⟨(Packet.advance k _ bound).1.1,rfl⟩
    have clamp : Std.lift (core.cmp.impls.OrdUsize.min n b.len) = ok (width b n) := rfl
    cases h : n.val <;>
      simp only [uncurry_apply_pair,h,react,Nat.succ_ne_zero,↓reduceIte,
        alloc.io.error.Error.new,bind_ok,clamp,add,offered,writeZero]
  | Err e =>
    simp only [uncurry_apply_pair,core.io.error.Error.kind,
      core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq,bind_ok,decide_eq_true_eq,react]
    split <;> rfl

end B3sumVerify.Writes
