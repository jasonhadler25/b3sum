import Printer
import Stdout

/-! Receipts for a sequence of write-all calls. A receipt records the
    credited bytes, independently of whether they came from a full buffer,
    a direct oversized write, or the final flush. Each constituent trace
    is over the descriptor service, not a `write_all` oracle. -/
open Aeneas Aeneas.Std Result b3sum_api
namespace B3sumVerify.Delivery
open Layout

def mark (old : Bool) (data : List UInt8) := decide (0 < data.length) || old

theorem mark_append (old : Bool) (xs ys : List UInt8) :
    mark old (xs ++ ys) = mark (mark old xs) ys := by
  unfold mark
  rw [List.length_append]
  by_cases hx : 0 < xs.length
  · simp [hx,show 0 < xs.length + ys.length by omega]
  · simp [show xs.length = 0 by omega]

def failed : Reply → Bool
  | .Ok _ => false
  | .Err _ => true

variable [files : FileCalls]

/-- All calls are made to descriptor 1. When one fails, no receipt is
    required (or counted) for the unsubmitted remainder. -/
inductive Reports : List UInt8 → List UInt8 → Reply → Prop where
  | nil : Reports [] [] (.Ok ())
  | sent {s rest paid z} (first : Writes.Trace Stdout.call () s s.val (.Ok ()))
      (more : Reports rest paid z) : Reports (s.val.map byte ++ rest) (s.val.map byte ++ paid) z
  | stop {s data e} (first : Writes.Trace Stdout.call () s data (.Err e)) (rest : List UInt8) :
      Reports (s.val.map byte ++ rest) (data.map byte) (.Err (.Io e))

/-- In particular a successful receipt is for all and only the expected
    bytes. On error it is for a *strict* prefix of the expected bytes. -/
theorem Reports.account {expected paid z} (path : Reports expected paid z) :
    paid <+: expected ∧ (z = .Ok () ↔ paid = expected) := by
  induction path with
  | nil => exact ⟨List.prefix_refl _,iff_of_true rfl rfl⟩
  | sent _ _ ih =>
    obtain ⟨⟨tail,eq⟩,ok⟩ := ih
    exact ⟨⟨tail,by rw [List.append_assoc,eq]⟩,by simpa using ok⟩
  | @stop s data e path rest =>
    obtain ⟨layout,fit,last⟩ := path.account
    refine ⟨⟨(s.val.drop data.length).map byte ++ rest,?_⟩,iff_of_false (by simp) ?_⟩
    · have all := List.take_append_drop data.length s.val
      rw [← layout] at all
      rw [← List.append_assoc,← List.map_append,all]
    · intro h
      have len := congrArg List.length h
      rw [List.length_append,List.length_map,List.length_map] at len
      cases last.mpr (by omega)

/-- Lower progress is needed only for the unconditional success result.
    This complete trace theorem also handles errors and zero progress. -/
def Progress : Prop := ∀ b, Stdout.Progress b

theorem Reports.full {expected paid z} (path : Reports expected paid z) (service : Progress) :
    z = .Ok () ∧ paid = expected := by
  have success : z = .Ok () := by
    induction path with
    | nil => rfl
    | sent _ _ ih => exact ih
    | @stop s data e path _ =>
      have full := (Stdout.writes_all s (service s)).1
      have le := Nat.le_trans path.account.2.1 s.property
      let n := (Slice.from data le).len
      have count : n.val = data.length := by unfold n; rw [Slice.len_val,Slice.length,Slice.from_val]
      have bad := (Stdout.exact_stdout s n (.Err e)).mpr ⟨data,path,count⟩
      cases congrArg Prod.snd (ok_injective (full.symm.trans bad))
  exact ⟨success,path.account.2.mp success⟩

/-- `Possible` supports two uses of the same induction: read back an
    arbitrary returned result, or prove the computation returns under
    positive progress. It imposes no global liveness for the former. -/
def Possible {α : Type} (x : Result α) : Prop := Progress ∨ ∃ y, x = ok y

theorem Possible.first {α β : Type} {x : Result α} {f : α → Result β}
    (h : Possible (Std.bind x f)) : Possible x := by
  rcases h with good | ⟨a,ret⟩
  · exact .inl good
  obtain ⟨v,run,_⟩ := Checked.prior ret; exact .inr ⟨v,run⟩

def Receipt (old : Bool) (expected : List UInt8) (x : Result (Reply × Buf)) : Prop :=
  ∃ z p paid, x = ok (z,p) ∧ Reports expected paid z ∧ p.buf.val = [] ∧
    p.poisoned = failed z ∧ p.wrote_any = mark old paid

theorem Receipt.prepend {s : S U8} {old expected x}
    (sent : Writes.Trace Stdout.call () s s.val (.Ok ()))
    (tail : Receipt (mark old (s.val.map byte)) expected x) :
    Receipt old (s.val.map byte ++ expected) x := by
  obtain ⟨z,p,paid,run,more,clear,hp,wrote⟩ := tail
  exact ⟨z,p,_,run,.sent sent more,clear,hp,by rw [mark_append,wrote]⟩

/-- A previously reported success is never turned into a second
    `write` of the same bytes when the caller does a final flush. -/
def drain : Step := fun o => thenIO (output.OutBuf.flush o) done

def close (f : Step) := thenDigest f drain

private theorem empty_flush (o : Buf) (hp : o.poisoned = false) (empty : o.buf.val = []) :
    output.OutBuf.flush o = ok (.Ok (),o) := by
  simp [output.OutBuf.flush,check_poison_exact,hp,core.result.Result.Insts.CoreOpsTry.branch,
    alloc.vec.Vec.is_empty,alloc.vec.Vec.length,empty]

private theorem twice : close drain = drain := by
  funext o
  unfold close thenDigest drain thenIO
  cases h : output.OutBuf.flush o with
  | div => simp only [bind_div]
  | vis i k =>
    cases i; simp only [bind_vis]; congr 1; funext x; cases x
  | ret a =>
    obtain ⟨r,p⟩ := a
    cases r with
    | Err _ => simp only [bind_ok]
    | Ok _ =>
      have good : o.poisoned = false := by
        cases he : o.poisoned with
        | false => rfl
        | true =>
          obtain ⟨_,bad⟩ := outbuf_poisoned_refuses_flush o he
          cases ok_injective (h.symm.trans bad)
      obtain ⟨data,_,rfl⟩ := (Stdout.flush o good _ _).mp h
      have cleared := empty_flush (Stdout.after o data.length (.Ok ())) rfl rfl
      simp only [bind_ok,done,cleared]

private theorem end_close (fmt : args.OutputFormat) : close (endOf fmt) = drain := by
  funext o
  cases fmt with
  | Raw => simp only [endOf,close,thenDigest,done,bind_ok]
  | Text t =>
    cases flag : o.flush_each_line with
    | false => simp only [endOf,close,thenDigest,finish,output.OutBuf.finish_line,flag,
                 Bool.false_eq_true,↓reduceIte,thenIO,bind_ok,done]
    | true =>
      have eq : output.OutBuf.finish_line o = output.OutBuf.flush o := by
        simp only [output.OutBuf.finish_line,flag,↓reduceIte]
        apply Eq.trans _ (Std.bind_pure (output.OutBuf.flush o))
        apply congrArg (Std.bind _); funext ⟨r,p⟩
        cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,Std.bind_tc_eq]
      have step : endOf (.Text t) o = drain o := by simp only [endOf,finish,eq,drain]
      refine Eq.trans ?_ (congrFun twice o)
      unfold close thenDigest; rw [step]

/-- Whether a text line flushes immediately or only at the caller's
    request, the same result is obtained, including on fatal errors. -/
theorem close_put (xs : List (S U8)) (fmt : args.OutputFormat) :
    close (put xs (endOf fmt)) = put xs drain := by
  induction xs with
  | nil => exact end_close fmt
  | cons x xs ih =>
    funext o
    simp only [put,close,thenDigest,thenIO,Std.bind_assoc]
    apply congrArg (Std.bind _); funext ⟨r,p⟩
    cases r with
    | Ok _ => exact congrFun ih p
    | Err _ => exact bind_ok _ _

end B3sumVerify.Delivery
