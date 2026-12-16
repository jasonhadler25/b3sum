import Drain

/-! From the unmodified hash dispatcher and printer to byte receipts at
    fd 1. Includes buffer crossings, large direct writes, LF-triggered
    flushes, caller flush, zero-progress and fatal errors. -/
open Aeneas Aeneas.Std Result b3sum_api
namespace B3sumVerify.Delivery
open Layout

private theorem mark_if (old : Bool) (x : List U8) :
    mark old (x.map byte) = if 0 < x.length then true else old := by
  unfold mark; rw [List.length_map]; split <;> simp_all

variable [files : FileCalls]

private theorem advance {p o : Buf} {x : S U8} (xs : List (S U8))
    (run : output.OutBuf.write_bytes o x = ok (.Ok (),p)) :
    put (x :: xs) drain o = put xs drain p := by
  simp only [put,thenIO,run,bind_ok]

/-- Every returned full run can be accounted for. Under progress, also
    construct a return. `size` prevents overflow in the pre-append test;
    the buffer itself can fill and flush any number of times. -/
theorem collect (xs : List (S U8)) (o : Buf) (hp : o.poisoned = false)
    (cap : o.buf.val.length ≤ 32768) (size : 32768 + (flatten xs).length ≤ UScalar.max .Usize)
    (can : Possible (put xs drain o)) :
    Receipt o.wrote_any (o.buf.val.map byte ++ flatten xs) (put xs drain o) := by
  induction xs generalizing o with
  | nil =>
    rw [show flatten [] = [] from rfl,List.append_nil]; exact last o hp can
  | cons x xs ih =>
    have value : flatten (x :: xs) = x.val.map byte ++ flatten xs := rfl
    rw [value,List.length_append,List.length_map] at size
    have tail : 32768 + (flatten xs).length ≤ UScalar.max .Usize := by omega
    have fits : o.buf.val.length + x.val.length ≤ UScalar.max .Usize := by omega
    rw [value]
    by_cases room : o.buf.val.length + x.val.length ≤ 32768
    · obtain ⟨p,run,buf,ok,_,flag⟩ := outbuf_write_bytes_buffered o hp x room
      rw [advance xs run] at can ⊢
      have next := ih p ok (by rw [buf,List.length_append]; exact room) tail can
      rwa [buf,List.map_append,List.append_assoc,flag] at next
    have over := Nat.lt_of_not_ge room
    obtain ⟨w,z,old,direct⟩ := overflow o hp x over fits (first o x xs can)
    have view : o.buf.deref.val = o.buf.val := Slice.from_val _ _
    cases z with
    | Err e =>
      obtain ⟨_,path,_⟩ := (Stdout.exact_stdout _ _ _).mp old
      have ne : 0 < o.buf.val.length := by
        obtain ⟨_,fit,last⟩ := path.account
        have short := Nat.lt_of_le_of_ne fit (fun eq => by cases last.mpr eq)
        rw [view] at short; omega
      obtain ⟨p,run,clear,bad,flag⟩ := outbuf_write_bytes_flush_err_poisons o hp x over ne fits w e old
      simp only [put,thenIO,run,bind_ok]
      rw [← view]; exact stop _ old _ p clear bad flag
    | Ok _ =>
      obtain ⟨full,paid⟩ := success old
      rw [← view]; apply Receipt.prepend paid
      by_cases small : x.val.length < 32768
      · obtain ⟨p,run,buf,ok,_,flag⟩ := outbuf_write_bytes_flush_and_buffer o hp x over small fits full
        rw [advance xs run] at can ⊢
        have next := ih p ok (by rw [buf]; omega) tail can
        rw [buf,flag] at next
        rw [view,mark_if,ite_eq_left (show 0 < o.buf.val.length by omega)]; exact next
      have big := Nat.le_of_not_gt small
      obtain ⟨n,r,sent⟩ := direct rfl big
      cases r with
      | Ok _ =>
        obtain ⟨all,path⟩ := success sent
        obtain ⟨p,run,buf,ok,flag⟩ := outbuf_write_bytes_oversized_direct_ok o hp x over big fits full all
        rw [advance xs run] at can ⊢
        have next := ih p ok (by rw [buf]; simp) tail can
        apply Receipt.prepend path
        rw [mark_if,ite_eq_left (show 0 < x.val.length by omega)]
        rwa [buf,List.map_nil,List.nil_append,flag] at next
      | Err e =>
        obtain ⟨p,run,clear,bad,flag⟩ :=
          outbuf_write_bytes_oversized_direct_err_poisons o hp x over big fits full n e sent
        simp only [put,thenIO,run,bind_ok]
        rw [view,mark_if]; exact stop _ sent _ p clear bad flag

/-- This is a composition of two actual calls, not an extracted `main`:
    print one record, then flush if the printer succeeded. -/
def emit [B3sumRuntime] (h : blake3_servil_core.Hash) (p : std.path.Path) (a : Args) :=
  close (output.print_hash_output h p a)

/-- A returned error after any partial writes credits strictly fewer
    bytes. The state is empty and refuses future writes and flushes. -/
theorem fatal {expected : List UInt8} {old : Bool} {e : err.Error} {b : Buf}
    (settled : Receipt old expected (ok (.Err e,b))) :
    ∃ paid, Reports expected paid (.Err e) ∧ paid <+: expected ∧ paid.length < expected.length ∧
      b.wrote_any = mark old paid ∧ b.buf.val = [] ∧ b.poisoned = true ∧
      (∃ err, output.OutBuf.flush b = ok (.Err err,b)) ∧
      ∀ more, ∃ err, output.OutBuf.write_bytes b more = ok (.Err err,b) := by
  obtain ⟨z,p,paid,run,path,clear,bad,status⟩ := settled
  cases ok_injective run
  obtain ⟨front,full⟩ := path.account
  have strict : paid.length < expected.length := by
    by_contra no
    have eq := front.eq_of_length_le (by omega)
    cases full.mpr eq
  exact ⟨paid,path,front,strict,status,clear,bad,outbuf_poisoned_refuses_flush _ bad,
    fun more => outbuf_poisoned_refuses_write _ bad more⟩

/-- No progress premise on the successful-return postcondition either. -/
theorem successful {expected : List UInt8} {old : Bool} {b : Buf}
    (settled : Receipt old expected (ok (.Ok (),b))) :
    Reports expected expected (.Ok ()) ∧ b.buf.val = [] ∧ b.poisoned = false ∧
    b.wrote_any = mark old expected := by
  obtain ⟨z,p,paid,run,path,clear,good,status⟩ := settled
  cases ok_injective run
  have eq := path.account.2.mp rfl
  subst paid; exact ⟨path,clear,good,status⟩

def Settles (o : Buf) (msg : List UInt8) (op : Result (Reply × Buf)) : Prop :=
  let all := o.buf.val.map byte ++ msg
  (∀ z b, op = ok (z,b) → Receipt o.wrote_any all (ok (z,b))) ∧
  (Progress → ∃ b, op = ok (.Ok (),b) ∧ Reports all all (.Ok ()) ∧
    b.buf.val = [] ∧ b.poisoned = false ∧ b.wrote_any = mark o.wrote_any all)

variable [rt : B3sumRuntime]

theorem of_route {h : blake3_servil_core.Hash} {a : Args} {p : std.path.Path} {fmt : args.OutputFormat}
    {xs : List (S U8)} {msg : List UInt8} {o : Buf} (hp : o.poisoned = false)
    (cap : o.buf.val.length ≤ 32768) (size : 32768 + msg.length ≤ UScalar.max .Usize)
    (layout : flatten xs = msg) (route : output.print_hash_output h p a = put xs (endOf fmt)) :
    Settles o msg (emit h p a o) := by
  have pay (can : Possible (emit h p a o)) :
      Receipt o.wrote_any (o.buf.val.map byte ++ msg) (emit h p a o) := by
    rw [emit,route,close_put] at can ⊢
    rw [← layout]
    exact collect xs o hp cap (by rwa [layout]) can
  constructor
  · intro z b ret; exact ret ▸ pay (.inr ⟨_,ret⟩)
  · intro lower
    obtain ⟨z,b,paid,printed,path,clear,good,status⟩ := pay (.inl lower)
    obtain ⟨rfl,rfl⟩ := path.full lower
    exact ⟨b,printed,path,clear,good,status⟩

/-- C2SP, either pool decision, all four output choices, either line
    policy. Every normal return has a receipt. With positive progress
    on nonempty offers, termination and full success are guaranteed. -/
theorem hash_to_stdout (hb : Blake3Contract rt) (mode : blake3_servil_core.Mode) (input : S U8)
    (pool : Bool) (choice : rt.use_pool_for input.len = ok pool)
    (a : Args) (len : U64) (fmt : args.OutputFormat) (p : std.path.Path) (v : Name)
    (cmd : a.command = .Hash len 0#u64 fmt) (short : len.val ≤ 32)
    (shown : named fmt → Visible p v) (o : Buf) (hp : o.poisoned = false)
    (cap : o.buf.val.length ≤ 32768)
    (size : 32768 + (record fmt v ((c2spDigest mode input.val).take len.val)).length ≤ UScalar.max .Usize) :
    Args.is_standard_32 a = ok true ∧
    ∃ h, hash_slice_32 mode input = ok h ∧
      Settles o (record fmt v ((c2spDigest mode input.val).take len.val)) (emit h p a o) := by
  obtain ⟨standard,h,xs,run,layout,route⟩ := hash_record hb mode input pool choice a len fmt p v cmd short shown
  exact ⟨standard,h,run,of_route hp cap size layout route⟩

end B3sumVerify.Delivery
