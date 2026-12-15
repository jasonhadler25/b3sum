import Capped

/-! Linux-only probe. Negative-result rules quantify over an arbitrary
    last-error observation. It stays fixed through any one pure run;
    do not use this to model varying errno between consecutive failures. -/
open Aeneas Aeneas.Std Result b3sum_api file_end Checked
namespace B3sumVerify.Cache
open Input

abbrev Read (R : Type) := core.ops.function.FnMut R (Usize × I32) Isize
abbrev Answer := Reply CacheRead
abbrev State (R : Type) := Usize × R × I32
abbrev Next (R : Type) := ControlFlow (State R) Answer

variable [files : FileCalls] {R : Type} (d : Read R)

theorem full (cap : Usize) (r : R) (flags : I32) :
    cached_then_plain_loop.body d cap cap r flags = ok (.done (.Ok (.NeedMore cap))) := by
  simp only [cached_then_plain_loop.body,↓reduceIte]

/-- `EINTR` retries at the same offset and flags. `ESPIPE` requests a
    different reader; ordinary errors are only optional in the probe. -/
theorem negative (cap i : Usize) (r t : R) (flags : I32) (rc : Isize)
    (openSlot : i ≠ cap) (read : d.call_mut r (i,flags) = ok (rc,t)) (neg : rc < 0#isize) :
    cached_then_plain_loop.body d cap i r flags = ok (
      if files.kind files.last = .Interrupted then .cont (i,t,flags)
      else if files.raw files.last = some files.espipe then .done (.Ok (.NonSeekable i))
      else if flags ≠ 0#i32 then .done (.Ok (.NeedMore i)) else .done (.Err files.last)) := by
  simp only [cached_then_plain_loop.body,openSlot,read,neg,↓reduceIte,bind_ok,uncurry_apply_pair,
    std.io.error.Error.last_os_error,core.io.error.Error.raw_os_error,core.io.error.Error.kind,
    core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq,decide_eq_true_eq,
    libc.unix.linux_like.linux_l4re_shared.ESPIPE,os_code,bne_iff_ne]
  split <;> [rfl; skip]
  split <;> [rfl; skip]
  split <;> rfl

theorem blocking_error (cap i : Usize) (r t : R) (rc : Isize) (openSlot : i ≠ cap)
    (read : d.call_mut r (i,0#i32) = ok (rc,t)) (neg : rc < 0#isize)
    (fatal : files.kind files.last ≠ .Interrupted) (seek : files.raw files.last ≠ some files.espipe) :
    cached_then_plain_loop d cap i r 0#i32 = ok (.Err files.last) := by
  unfold cached_then_plain_loop; rw [loop.eq_1]
  simp only [negative d _ _ _ _ _ _ openSlot read neg,fatal,seek,ne_eq,not_true_eq_false,↓reduceIte,bind_ok]

/-- A waiting zero is EOF, a NOWAIT zero is not. -/
theorem zero (cap i : Usize) (r t : R) (flags : I32) (openSlot : i ≠ cap)
    (read : d.call_mut r (i,flags) = ok (0#isize,t)) :
    cached_then_plain_loop.body d cap i r flags = ok (
      if flags = 0#i32 then .done (.Ok (.Eof i)) else .cont (i,t,0#i32)) := by
  have none : ¬ 0#isize < 0#isize := by simp
  have cast : IScalar.hcast .Usize 0#isize = 0#usize := by
    apply UScalar.eq_of_val_eq; simp
  have lim : i.val + (0#usize).val ≤ Usize.max := by scalar_tac
  obtain ⟨n,add,value⟩ := add_usize_both i 0#usize lim
  have eq : n = i := UScalar.eq_of_val_eq (by simpa using value)
  simp only [cached_then_plain_loop.body,openSlot,read,none,↓reduceIte,bind_ok,uncurry_apply_pair,
    Std.lift,cast,add,eq]
  split <;> rfl

/-- The public helper actually starts with RWF_NOWAIT = 8 (extracted
    from libc). A zero keeps the same position, switches to waiting,
    and continues with the callback's updated state. -/
theorem wait_after_probe (cap i : Usize) (r t : R) (openSlot : i ≠ cap)
    (read : d.call_mut r (i,8#i32) = ok (0#isize,t)) :
    cached_then_plain d cap i r = cached_then_plain_loop d cap i t 0#i32 := by
  unfold cached_then_plain libc.unix.linux_like.linux.RWF_NOWAIT cached_then_plain_loop
  rw [loop.eq_1]; simp only [zero d _ _ _ _ _ openSlot read,
    show 8#i32 ≠ 0#i32 by decide,↓reduceIte,bind_ok]

/-- Nonnegative, fitting byte count. The signed cast and addition
    implement the exact advance, including release wrapping arithmetic. -/
theorem positive (cap i : Usize) (r t : R) (flags : I32) (rc : Isize)
    (openSlot : i ≠ cap) (read : d.call_mut r (i,flags) = ok (rc,t)) (pos : 0#isize < rc)
    (bounded : i.val + rc.val.toNat ≤ cap.val) :
    ∃ j, cached_then_plain_loop.body d cap i r flags = ok (.cont (j,t,0#i32)) ∧
      j.val = i.val + rc.val.toNat := by
  have h : (0 : Int) < rc.val := by simpa using pos
  have le : cap.val ≤ UScalar.max .Usize := by scalar_tac
  have cast := IScalar.hcast_inBounds_spec .Usize rc (by omega)
  rw [Std.lift,WP.spec_ok] at cast
  have val : (IScalar.hcast .Usize rc).val = rc.val.toNat := by omega
  obtain ⟨n,add,value⟩ := add_usize_both i (IScalar.hcast .Usize rc) (by
    rw [val]; exact Nat.le_trans bounded (by scalar_tac))
  have notNeg : ¬ rc < 0#isize := not_lt_of_gt pos
  have nz : rc ≠ 0#isize := ne_of_gt pos
  refine ⟨n,?_,by rwa [val] at value⟩
  simp only [cached_then_plain_loop.body,openSlot,read,notNeg,nz,↓reduceIte,
    bind_ok,uncurry_apply_pair,add,Std.lift]

end B3sumVerify.Cache
