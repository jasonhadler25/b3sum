import LinuxRead

/-! A NOWAIT zero is not an EOF observation. Follow the actual loop
    through any finite number of short reads or retries. -/
open Aeneas Aeneas.Std Result b3sum_api file_end
namespace B3sumVerify.Cache
open Input

variable {R : Type}

def Bounded (d : Read R) (cap : Usize) : Prop :=
  ∀ (i : Usize) (r : R) (flags : I32), i.val < cap.val →
    ∃ rc t, d.call_mut r (i,flags) = ok (rc,t) ∧ i.val + rc.val.toNat ≤ cap.val

variable [files : FileCalls] (d : Read R) (cap : Usize)

/-- A finite path from this state to an actual zero-count, zero-flags
    call on a non-full buffer. Each link is the extracted Rust step. -/
inductive Waiting (n : Usize) : State R → Prop where
  | observed {r t : R} (openSlot : n.val < cap.val) (call : d.call_mut r (n,0#i32) = ok (0#isize,t)) :
      Waiting n (n,r,0#i32)
  | prior {i r flags next}
      (step : cached_then_plain_loop.body d cap i r flags = ok (.cont next)) (rest : Waiting n next) :
      Waiting n (i,r,flags)

private def NextOK (i : Usize) (r : R) (flags : I32) : Next R → Prop
  | .cont (j,_,_) => i.val ≤ j.val ∧ j.val ≤ cap.val
  | .done (.Ok (.Eof n)) => n = i ∧ Waiting d cap n (i,r,flags)
  | .done _ => True

private theorem step (law : Bounded d cap) (i : Usize) (r : R) (flags : I32) (fit : i.val ≤ cap.val) :
    ∃ z, cached_then_plain_loop.body d cap i r flags = ok z ∧ NextOK d cap i r flags z := by
  by_cases eq : i = cap
  · subst i; exact ⟨_,full d _ _ _,trivial⟩
  have lt : i.val < cap.val := Nat.lt_of_le_of_ne fit (mt UScalar.eq_of_val_eq eq)
  obtain ⟨rc,t,read,bound⟩ := law i r flags lt
  rcases lt_trichotomy rc 0#isize with neg | zeroCount | pos
  · refine ⟨_,negative d _ _ _ _ _ _ eq read neg,?_⟩
    split
    · exact ⟨le_rfl,fit⟩
    split
    · trivial
    split <;> trivial
  · subst rc
    refine ⟨_,zero d _ _ _ _ _ eq read,?_⟩
    split
    · rename_i h; subst flags; exact ⟨rfl,.observed lt read⟩
    · exact ⟨le_rfl,fit⟩
  · obtain ⟨j,next,hj⟩ := positive d _ _ _ _ _ _ eq read pos bound
    exact ⟨_,next,show i.val ≤ j.val ∧ j.val ≤ cap.val by omega⟩

private def Account (i : Usize) (r : R) (flags : I32) (reply : Answer) : Prop :=
  ∀ n, reply = .Ok (.Eof n) → i.val ≤ n.val ∧ Waiting d cap n (i,r,flags)

private def Safe (f : State R → Result Answer) : Prop :=
  ∀ (i : Usize) (r : R) (flags : I32), i.val ≤ cap.val → WP.dspec (f (i,r,flags)) (Account d cap i r flags)

private theorem admissible : Lean.Order.admissible (Safe d cap) := by
  unfold Safe
  repeat' (apply Lean.Order.admissible_pi; intro)
  exact WP.dspec_func_admissible _ _

private theorem safe (law : Bounded d cap) (i : Usize) (r : R) (fit : i.val ≤ cap.val) :
    WP.dspec (cached_then_plain d cap i r) (Account d cap i r 8#i32) := by
  let body : State R → _ := fun (j,s,f) => cached_then_plain_loop.body d cap j s f
  unfold cached_then_plain libc.unix.linux_like.linux.RWF_NOWAIT
  refine Std.loop.fixpoint_induct body (Safe d cap) (admissible d cap) ?_ i r 8#i32 fit
  intro run ih k s f le
  obtain ⟨z,h,ok⟩ := step d cap law k s f le
  dsimp only [body]
  rw [h,bind_ok]
  cases z with
  | cont next =>
    obtain ⟨j,t,g⟩ := next
    apply WP.dspec_mono (ih j t g ok.2)
    intro a ans n result
    obtain ⟨lower,rest⟩ := ans n result
    exact ⟨le_trans ok.1 lower,.prior h rest⟩
  | done reply =>
    apply (WP.dspec_ok _).mpr
    intro n result; subst reply
    exact ⟨le_of_eq (congrArg UScalar.val ok.1.symm),ok.2⟩

theorem eof (law : Bounded d cap) (i : Usize) (r : R) (fit : i.val ≤ cap.val) (n : Usize)
    (result : cached_then_plain d cap i r = ok (.Ok (.Eof n))) :
    i.val ≤ n.val ∧ n.val < cap.val ∧ Waiting d cap n (i,r,8#i32) ∧
      ∃ s t, d.call_mut s (n,0#i32) = ok (0#isize,t) := by
  have post := safe d cap law i r fit
  rw [result,WP.dspec_ok] at post
  obtain ⟨le,path⟩ := post n rfl
  have actual {state} (p : Waiting d cap n state) :
      n.val < cap.val ∧ ∃ s t, d.call_mut s (n,0#i32) = ok (0#isize,t) := by
    induction p with
    | observed bound call => exact ⟨bound,_,_,call⟩
    | prior _ _ ih => exact ih
  exact ⟨le,(actual path).1,path,(actual path).2⟩

end B3sumVerify.Cache

namespace B3sumVerify.Input
variable [rt : B3sumRuntime] [files : FileCalls]

/-- The Linux sequential caller observes EOF rather than inferring it
    from a requested allocation size. Allocation itself is modeled. -/
theorem small (m : Mode) (f : File) (initial : Usize) (buf : Buffer) (eof : Bool)
    (read : files.capped f.fd .Sequential (alloc.vec.Vec.new U8) 4194304#usize = ok (.Ok eof,buf)) :
    hash_small_sequential m f initial = finish_capped m f buf.deref eof true := by
  simp only [hash_small_sequential,limit,read_sequential_capped,read_capped_with,
    std.fs.File.Insts.StdOsFdRawAsRawFd.as_raw_fd,alloc.vec.Vec.with_capacity,read,
    bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch]

end B3sumVerify.Input
