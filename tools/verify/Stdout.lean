import WriteTrace
import Output

/-! Unix stdout at the value boundary. `FileCalls.write` sees a descriptor,
    a slice (not an address), and a separate byte count. Its replies are
    arbitrary but fixed for identical arguments in this pure model. Use
    `Writes.exact_writes` for genuinely stateful streams of replies. -/
open Aeneas Aeneas.Std Result b3sum_api Checked
namespace B3sumVerify.Stdout
open Writes

/-- The buffer after flushing `n` credited bytes and receiving `z`. -/
def after (o : output.OutBuf) (n : Nat) (z : IORes Unit) : output.OutBuf :=
  { o with buf := alloc.vec.Vec.new U8, wrote_any := decide (0 < n) || o.wrote_any,
           poisoned := match z with | .Ok _ => false | .Err _ => true }

variable [files : FileCalls]

def call : Call Unit := fun _ b =>
  Std.bind (files.write 1#i32 b b.len) fun rc =>
    if rc.val < 0 then ok (.Err files.last,()) else ok (.Ok (IScalar.hcast .Usize rc),())

abbrev writer : Write Unit :=
  output.write_all_stdout.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU8ResultUsizeError

/-- Exact `libc::write` arguments and sign check, including the error
    observation. No assumption that this call returns or succeeds. -/
theorem descriptor : writer.call_mut = call := by
  funext s b
  simp only [output.write_all_stdout.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU8ResultUsizeError.call_mut,
    core.slice.Slice.as_ptr,core.ptr.const_ptr.RawPtrConstT.cast,libc.unix.write,
    std.io.error.Error.last_os_error,Std.lift,bind_ok,call]
  congr 1; funext rc; simp

theorem nonnegative (b : S U8) (rc : Isize) (h : files.write 1#i32 b b.len = ok rc)
    (pos : 0 ≤ rc.val) : ∃ n, call () b = ok (.Ok n,()) ∧ n.val = rc.val.toNat := by
  refine ⟨IScalar.hcast .Usize rc,by simp [call,h,not_lt.mpr pos],?_⟩
  have le : rc.val ≤ (UScalar.max .Usize : Int) := by
    have hi := rc.hmax
    rw [IScalarTy.Isize_numBits_eq] at hi
    rw [UScalar.max,UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] at hi ⊢ <;> omega
  have cast := IScalar.hcast_inBounds_spec .Usize rc (by omega)
  rw [Std.lift,WP.spec_ok] at cast; omega

/-- There are no extra calls on an exhausted slice; otherwise only the
    unwritten suffix can be offered, to descriptor 1. -/
theorem exact_stdout (b : S U8) (w : Usize) (z : IORes Unit) :
    output.write_all_stdout b = ok (w,z) ↔
    ∃ data, Trace call () b data z ∧ w.val = data.length := by
  rw [← descriptor]; exact exact_writes writer () b w z

/-- The only extra hypothesis for termination with success here is
    positive progress by the lower service on nonempty suffixes. -/
def Progress (b : S U8) : Prop :=
  ∀ c : S U8, 0 < c.val.length → c.val <:+ b.val →
    ∃ rc, files.write 1#i32 c c.len = ok rc ∧ 0 < rc.val

theorem writes_all (b : S U8) (progress : Progress b) :
    output.write_all_stdout b = ok (b.len,.Ok ()) ∧ Trace call () b b.val (.Ok ()) := by
  have done : output.write_all_stdout b = ok (b.len,.Ok ()) := by
    apply completes writer () b (fun _ => True) trivial
    intro r _ c ne suffix
    obtain ⟨rc,h,pos⟩ := progress c ne suffix
    obtain ⟨n,reply,val⟩ := nonnegative c rc h pos.le
    rw [descriptor]; exact ⟨n,(),reply,by omega,trivial⟩
  obtain ⟨data,path,len⟩ := (exact_stdout b _ _).mp done
  have eq : data = b.val := by rw [path.account.1,← len]; exact List.take_length
  exact ⟨done,eq ▸ path⟩

theorem flush_as_write (o : output.OutBuf) (hp : o.poisoned = false) :
    output.OutBuf.flush o = Std.bind (output.write_all_stdout o.buf.deref)
      (fun (n,z) => ok (z,after o n.val z)) := by
  simp only [output.OutBuf.flush,check_poison_exact,hp,Bool.false_eq_true,↓reduceIte,
    core.result.Result.Insts.CoreOpsTry.branch,bind_ok,alloc.vec.Vec.is_empty,
    alloc.vec.Vec.length,decide_eq_true_eq]
  split
  · rename_i zero
    have done := (exact_stdout o.buf.deref 0#usize (.Ok ())).mpr
      ⟨[],.empty (by rw [alloc.vec.Vec.deref,Slice.from_val,zero]),rfl⟩
    have same : o.buf = alloc.vec.Vec.new U8 := by
      apply alloc.vec.Vec.ext; exact List.length_eq_zero_iff.mp zero
    rw [done,bind_ok]
    have eq : after o 0 (.Ok ()) = o := by
      cases o; simp only [after,← same,← hp]; rfl
    exact congrArg (fun p => ok (core.result.Result.Ok (),p)) eq.symm
  · congr 1; funext ⟨n,z⟩
    cases z <;> by_cases h : 0 < n.val <;> simp [h,after,alloc.vec.Vec.clear,bind_ok]

/-- A flush, including its precise `wrote_any` and poison bits, is
    characterized by the actual reports of the lower descriptor service. -/
theorem flush (o : output.OutBuf) (hp : o.poisoned = false) (z : IORes Unit) (p : output.OutBuf) :
    output.OutBuf.flush o = ok (z,p) ↔
    ∃ data, Trace call () o.buf.deref data z ∧ p = after o data.length z := by
  rw [flush_as_write o hp]
  constructor
  · intro h
    obtain ⟨⟨w,r⟩,hw,res⟩ := prior h
    have eq : (r,after o w.val r) = (z,p) := ok_injective res
    cases eq
    obtain ⟨data,path,count⟩ := (exact_stdout _ _ _).mp hw
    exact ⟨data,path,by rw [count]⟩
  · rintro ⟨data,path,rfl⟩
    have bound : data.length ≤ Usize.max := Nat.le_trans path.account.2.1 o.buf.deref.property
    let w := (Slice.from data bound).len
    have val : w.val = data.length := by unfold w; rw [Slice.len_val,Slice.length,Slice.from_val]
    have done := (exact_stdout _ w _).mpr ⟨data,path,val⟩
    rw [done,bind_ok]; simp only [val]

/-- An errored flush has a strictly short prefix. The rest of the buffer
    is discarded, and neither another flush nor any future `write_bytes`
    can replay that prefix from the returned state. -/
theorem failure (o p : output.OutBuf) (e : Packet.Err) (hp : o.poisoned = false)
    (bad : output.OutBuf.flush o = ok (.Err e,p)) :
    ∃ data, Trace call () o.buf.deref data (.Err e) ∧ data.length < o.buf.val.length ∧
      p.buf.val = [] ∧ p.poisoned = true ∧ p.wrote_any = (decide (0 < data.length) || o.wrote_any) ∧
      (∃ err, output.OutBuf.flush p = ok (.Err err,p)) ∧
      ∀ more, ∃ err, output.OutBuf.write_bytes p more = ok (.Err err,p) := by
  obtain ⟨data,path,rfl⟩ := (flush o hp _ _).mp bad
  refine ⟨data,path,?_,rfl,rfl,rfl,outbuf_poisoned_refuses_flush _ rfl,
    fun more => outbuf_poisoned_refuses_write _ rfl more⟩
  have short := Nat.lt_of_le_of_ne path.account.2.1 (fun eq => by cases path.account.2.2.mpr eq)
  rwa [alloc.vec.Vec.deref,Slice.from_val] at short

end B3sumVerify.Stdout
