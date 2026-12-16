import Writes

/-! Exact normal returns, including errors, of the translated least
    fixed point. No fuel, fixed schedule, count bound or assumption
    that a writer terminates. A finite trace also suffices to run it. -/
open Aeneas Aeneas.Std Result b3sum_api Checked
namespace B3sumVerify.Writes

theorem prior {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : Std.bind x f = ok y) : ∃ v, x = ok v ∧ f v = ok y := by
  cases x with
  | ret a => exact ⟨a,rfl,by rwa [bind_ok] at run⟩
  | vis e k => rw [bind_vis] at run; exact absurd run vis_not_ok
  | div => rw [bind_div] at run; exact absurd run div_not_ok

section
unseal Result
private theorem admissible (P : Answer → Prop) :
    Lean.Order.admissible (fun x : Result Answer => ∀ a, x = ok a → P a) := by
  intro c hc all a run
  exact all (ok a) (Data.Coinductive.ITree.csup_ret_mem hc run) a rfl
end

variable [files : FileCalls] {R : Type} (d : Write R)

private def Post (v : State R) (a : Answer) : Prop :=
  v.2.2.val + v.1.val.length ≤ Usize.max →
  ∃ data, Trace d.call_mut v.2.1 v.1 data a.2 ∧ a.1.val = v.2.2.val + data.length

private theorem readback (b : S U8) (s : R) (k : Usize) (a : Answer)
    (ret : output.write_all_with_loop d b s k = ok a) : Post d (b,s,k) a := by
  let step : State R → _ := fun (bytes,r,w) => output.write_all_with_loop.body d bytes r w
  let inv := fun (f : State R → Result Answer) => ∀ v a, f v = ok a → Post d v a
  have adm : Lean.Order.admissible inv := Lean.Order.admissible_pi_apply _ fun _ => admissible _
  refine Std.loop.fixpoint_induct step inv adm ?_ (b,s,k) a ret
  rintro run ih ⟨b,s,k⟩ a h fit
  dsimp only [step] at h
  change k.val + b.val.length ≤ Usize.max at fit
  by_cases no : b.val.length = 0
  · rw [empty d b s k no,bind_ok] at h
    have same : (k,core.result.Result.Ok ()) = a := ok_injective h
    subst a; exact ⟨[],.empty no,rfl⟩
  have ne := Nat.pos_of_ne_zero no
  rw [request d b s k ne fit,Std.bind_assoc] at h
  obtain ⟨⟨z,t⟩,call,more⟩ := prior h
  simp only [bind_ok] at more
  cases z with
  | Ok n =>
    by_cases hn : n.val = 0
    · have eq : n = 0#usize := UScalar.eq_of_val_eq hn
      subst n
      simp only [react,lit,↓reduceIte] at more
      have same : (k,core.result.Result.Err writeZero) = a := ok_injective more
      subst a; exact ⟨[],.zero ne call,rfl⟩
    · simp only [react,hn,↓reduceIte] at more
      obtain ⟨add,fit'⟩ := advance b n k fit
      obtain ⟨data,trace,count⟩ := ih (rest b n,t,Packet.next k (width b n)) a more fit'
      refine ⟨b.val.take n.val ++ data,.wrote ne call (Nat.pos_of_ne_zero hn) trace,?_⟩
      simp only [List.length_append,← Nat.add_assoc,← add]; exact count
  | Err e =>
    by_cases again : files.kind e = .Interrupted
    · simp only [react,again,↓reduceIte] at more
      obtain ⟨data,trace,count⟩ := ih (b,t,k) a more fit
      exact ⟨data,.retry ne call again trace,count⟩
    · simp only [react,again,↓reduceIte] at more
      have same : (k,core.result.Result.Err e) = a := ok_injective more
      subst a; exact ⟨[],.error ne call again,rfl⟩

private theorem replay {s b data z} (path : Trace d.call_mut s b data z) (w : Usize) :
    ∀ k : Usize, k.val + b.val.length ≤ Usize.max → w.val = k.val + data.length →
      output.write_all_with_loop d b s k = ok (w,z) := by
  induction path with
  | empty h =>
    intro k _ count
    have eq : w = k := UScalar.eq_of_val_eq count
    unfold output.write_all_with_loop; rw [loop.eq_1]; simp only [empty d _ _ k h,bind_ok,eq]
  | zero ne reply =>
    intro k fit count
    have eq : w = k := UScalar.eq_of_val_eq count
    unfold output.write_all_with_loop; rw [loop.eq_1]
    simp only [request d _ _ k ne fit,reply,bind_ok,react,lit,↓reduceIte,eq]
  | error ne reply fatal =>
    intro k fit count
    have eq : w = k := UScalar.eq_of_val_eq count
    unfold output.write_all_with_loop; rw [loop.eq_1]
    simp only [request d _ _ k ne fit,reply,bind_ok,react,fatal,↓reduceIte,eq]
  | retry ne reply again _ ih =>
    intro k fit count
    unfold output.write_all_with_loop; rw [loop.eq_1]
    simp only [request d _ _ k ne fit,reply,bind_ok,react,again,↓reduceIte]
    exact ih k fit count
  | @wrote s b t n data z ne reply pos _ ih =>
    intro k fit count
    unfold output.write_all_with_loop; rw [loop.eq_1]
    simp only [request d _ _ k ne fit,reply,bind_ok,react,Nat.ne_of_gt pos,↓reduceIte]
    obtain ⟨add,fit'⟩ := advance b n k fit
    apply ih _ fit'; rw [add,Nat.add_assoc,← List.length_append]; exact count

/-- A complete finite account is both necessary and sufficient. Includes
    stateful callbacks that change their reply after any interruption. -/
theorem exact_writes (s : R) (b : S U8) (w : Usize) (z : IORes Unit) :
    output.write_all_with d b s = ok (w,z) ↔
    ∃ data, Trace d.call_mut s b data z ∧ w.val = data.length := by
  constructor
  · intro run
    have post := readback d b s 0#usize (w,z) run (by
      change (0#usize).val + b.val.length ≤ _; rw [lit,Nat.zero_add]; exact b.property)
    simpa only [lit,Nat.zero_add] using post
  · rintro ⟨data,path,count⟩
    exact replay d path w 0#usize (by rw [lit,Nat.zero_add]; exact b.property)
      (by rw [lit,Nat.zero_add]; exact count)

/-- Count and success are fixed by the offered bytes and the actual
    credited prefixes, not by trusting a `write_all` service. -/
theorem returned (s : R) (b : S U8) (w : Usize) (z : IORes Unit)
    (ret : output.write_all_with d b s = ok (w,z)) :
    Trace d.call_mut s b (b.val.take w.val) z ∧ w.val ≤ b.val.length ∧
    (z = .Ok () ↔ w.val = b.val.length) := by
  obtain ⟨data,path,count⟩ := (exact_writes d s b w z).mp ret
  obtain ⟨layout,fit,last⟩ := path.account
  rw [count,← layout]; exact ⟨path,fit,last⟩

/-- A progress contract needed only on nonempty suffixes suffices for
    termination and success, even without a bound on the reply count. -/
theorem completes (s : R) (b : S U8) (live : R → Prop) (good : live s)
    (progress : ∀ r, live r → ∀ c : S U8, 0 < c.val.length → c.val <:+ b.val →
      ∃ n t, d.call_mut r c = ok (.Ok n,t) ∧ 0 < n.val ∧ live t) :
    output.write_all_with d b s = ok (b.len,.Ok ()) := by
  have build : ∀ (i : Nat) (r : R) (c : S U8), live r → c.val.length = i → c.val <:+ b.val →
      Trace d.call_mut r c c.val (.Ok ()) := by
    intro i; induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro r c hr hi suffix
      by_cases no : c.val.length = 0
      · have eq := List.length_eq_zero_iff.mp no
        rw [eq]; exact .empty no
      have pos := Nat.pos_of_ne_zero no
      obtain ⟨n,t,call,hn,ht⟩ := progress r hr c pos suffix
      have lt : (rest c n).val.length < i := by rw [rest_val,List.length_drop]; omega
      have sub : (rest c n).val <:+ b.val := by
        rw [rest_val]; exact (List.drop_suffix ..).trans suffix
      have path := Trace.wrote pos call hn (ih _ lt t (rest c n) ht rfl sub)
      rw [rest_val,List.take_append_drop] at path
      exact path
  exact (exact_writes d s b b.len (.Ok ())).mpr ⟨b.val,build _ s b good rfl (List.suffix_refl _),rfl⟩

end B3sumVerify.Writes
