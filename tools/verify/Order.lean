import Contract

/-! Verification of `b3sum::OrderedCollector`:
    Proves that parallel multi-file workers delivering `(index, item)` results in ANY
    completion order have their results drained strictly in CLI argument order `0, 1, 2, …`,
    and that a fatal `emit` return (`false`) halts immediately, invokes `on_stop`, and
    latches `stopped = true`. -/
open Aeneas Aeneas.Std Result ControlFlow b3sum_api Checked
namespace B3sumVerify

/-- Helper: `Vec.index_mut` at `i < v.val.length` reads `v.val[i]` and updates slot `i`. -/
private theorem vec_index_mut_exact {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    ∃ (back : T → alloc.vec.Vec T),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i =
        ok (v.val[i.val]'hi, back) ∧
      ∀ x : T, (back x).val = v.val.set i.val x ∧ (back x).val.length = v.val.length := by
  obtain ⟨⟨e, back⟩, hok, he, hback⟩ := Checked.succeeds
    (alloc.vec.Vec.index_mut_usize_spec v i hi)
  have heq : e = v.val[i.val]'hi := he
  subst heq; subst hback
  refine ⟨v.set i, ?_, ?_⟩
  · rw [alloc.vec.Vec.index_mut_slice_index]; exact hok
  · intro x; refine ⟨by simp [alloc.vec.Vec.set], by simp [alloc.vec.Vec.set]⟩

/-- Helper: a single loop step of `OrderedCollector::insert_and_drain` when slot `i` is `none`. -/
private theorem drain_step_none {T T1 T2 : Type}
    (fnEmit : core.ops.function.FnMut T1 (Usize × T) Bool)
    (fnStop : core.ops.function.FnOnce T2 Unit Unit)
    (b : Bool) (onStop : T2) (v : alloc.vec.Vec (Option T)) (i : Usize) (emit : T1)
    (hi : i.val < v.val.length) (hnone : v.val[i.val]'hi = none) :
    ∃ v1,
      OrderedCollector.insert_and_drain_loop.body fnEmit fnStop b onStop v i emit =
        ok (done (!b, v1, i, b, emit)) ∧
      v1.val = v.val := by
  have hlt : i < v.len := (UScalar.lt_equiv ..).mpr hi
  obtain ⟨back, hidx, hback⟩ := vec_index_mut_exact v i hi
  have hset : (back none).val = v.val := by
    rw [(hback none).1, ← hnone, List.set_getElem_self]
  refine ⟨back none, ?_, hset⟩
  simp only [OrderedCollector.insert_and_drain_loop.body, hlt, ↓reduceIte, hidx, bind_ok,
             uncurry_apply_pair, hnone, core.option.Option.take]
  cases b <;> rfl

/-- Helper: a single loop step of `OrderedCollector::insert_and_drain` when `i ≥ v.len`. -/
private theorem drain_step_end {T T1 T2 : Type}
    (fnEmit : core.ops.function.FnMut T1 (Usize × T) Bool)
    (fnStop : core.ops.function.FnOnce T2 Unit Unit)
    (b : Bool) (onStop : T2) (v : alloc.vec.Vec (Option T)) (i : Usize) (emit : T1)
    (hge : v.val.length ≤ i.val) :
    OrderedCollector.insert_and_drain_loop.body fnEmit fnStop b onStop v i emit =
      ok (done (!b, v, i, b, emit)) := by
  have hlen : v.len.val = v.val.length := rfl
  have hnlt : ¬ (i < v.len) := fun h => by have := (UScalar.lt_equiv ..).mp h; omega
  simp only [OrderedCollector.insert_and_drain_loop.body, hnlt, ↓reduceIte]
  cases b <;> rfl

/-- Helper: a single loop step when slot `i` holds `some ready` and `emit` returns `true`. -/
private theorem drain_step_some_cont {T T1 T2 : Type}
    (fnEmit : core.ops.function.FnMut T1 (Usize × T) Bool)
    (fnStop : core.ops.function.FnOnce T2 Unit Unit)
    (b : Bool) (onStop : T2) (v : alloc.vec.Vec (Option T)) (i : Usize) (emit emit1 : T1)
    (ready : T) (hi : i.val < v.val.length) (hsome : v.val[i.val]'hi = some ready)
    (hemit : fnEmit.call_mut emit (i, ready) = ok (true, emit1)) :
    ∃ v1 i2,
      OrderedCollector.insert_and_drain_loop.body fnEmit fnStop b onStop v i emit =
        ok (cont (v1, i2, emit1)) ∧
      v1.val = v.val.set i.val none ∧ i2.val = i.val + 1 := by
  have hlt : i < v.len := (UScalar.lt_equiv ..).mpr hi
  obtain ⟨back, hidx, hback⟩ := vec_index_mut_exact v i hi
  have hi_lt_max : i.val + 1 ≤ UScalar.max .Usize := by
    have := v.len.hBounds
    change v.val.length < 2 ^ UScalarTy.Usize.numBits at this
    rw [UScalar.max]; omega
  obtain ⟨i2, hi2_ok, hi2_v⟩ := Checked.succeeds (UScalar.add_spec (x := i) (y := 1#usize)
    (by rw [lit]; exact hi_lt_max))
  have hi2_w : Std.lift (Std.Usize.wrapping_add i 1#usize) = ok i2 :=
    congrArg ok (wrapAdd _ _ _ hi2_v)
  rw [lit] at hi2_v
  refine ⟨back none, i2, ?_, (hback none).1, hi2_v⟩
  simp only [OrderedCollector.insert_and_drain_loop.body, hlt, ↓reduceIte, hidx, bind_ok,
             uncurry_apply_pair, hsome, core.option.Option.take, hemit,
             And.intro hi2_ok hi2_w]

/-- Helper: a single loop step when slot `i` holds `some ready` and `emit` returns `false` (stop). -/
private theorem drain_step_some_stop {T T1 T2 : Type}
    (fnEmit : core.ops.function.FnMut T1 (Usize × T) Bool)
    (fnStop : core.ops.function.FnOnce T2 Unit Unit)
    (b : Bool) (onStop : T2) (v : alloc.vec.Vec (Option T)) (i : Usize) (emit emit1 : T1)
    (ready : T) (hi : i.val < v.val.length) (hsome : v.val[i.val]'hi = some ready)
    (hemit : fnEmit.call_mut emit (i, ready) = ok (false, emit1))
    (hstop : fnStop.call_once onStop () = ok ()) :
    ∃ v1,
      OrderedCollector.insert_and_drain_loop.body fnEmit fnStop b onStop v i emit =
        ok (done (false, v1, i, true, emit1)) ∧
      v1.val = v.val.set i.val none := by
  have hlt : i < v.len := (UScalar.lt_equiv ..).mpr hi
  obtain ⟨back, hidx, hback⟩ := vec_index_mut_exact v i hi
  refine ⟨back none, ?_, (hback none).1⟩
  simp only [OrderedCollector.insert_and_drain_loop.body, hlt, ↓reduceIte, hidx, bind_ok,
             uncurry_apply_pair, hsome, core.option.Option.take, hemit, Bool.false_eq_true,
             hstop]

/-- **Theorem (`B3sumVerify.ordered_collector_drain_ordered`):** Inductive specification of
    `OrderedCollector::insert_and_drain_loop` — drains the exact maximal contiguous ready
    prefix starting at `i` in strict ascending CLI index order `i, i + 1, …, i + k - 1`,
    leaving all drained slots `none` and preserving all later slots untouched, identically
    in `dev` and `release`. -/
theorem ordered_collector_drain_ordered {T T2 : Type}
    (fnStop : core.ops.function.FnOnce T2 Unit Unit)
    (logFn : core.ops.function.FnMut (List (Nat × T)) (Usize × T) Bool)
    (hlog : ∀ (acc : List (Nat × T)) (idx : Usize) (x : T),
      logFn.call_mut acc (idx, x) = ok (true, acc ++ [(idx.val, x)]))
    (b : Bool) (onStop : T2) (k : Nat) :
    ∀ (v : alloc.vec.Vec (Option T)) (i : Usize) (acc : List (Nat × T))
      (items : List T) (hlen : items.length = k) (hle : i.val + k ≤ v.val.length),
      (∀ d (hd : d < k), v.val[i.val + d]'(by omega) = some (items[d]'(by omega))) →
      (∀ (hk_lt : i.val + k < v.val.length), v.val[i.val + k]'hk_lt = none) →
      ∃ v' i',
        OrderedCollector.insert_and_drain_loop logFn fnStop v i b acc onStop =
          ok (!b, v', i', b, acc ++ (List.range k).zipWith (fun d x => (i.val + d, x)) items) ∧
        i'.val = i.val + k ∧
        ∃ hvlen : v'.val.length = v.val.length,
        (∀ j (hj : j < v'.val.length),
          v'.val[j]'hj = if i.val ≤ j ∧ j < i.val + k then none else v.val[j]'(by omega)) := by
  induction k with
  | zero =>
    intro v i acc items hlen hle _ hstop_slot
    have hnil : items = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp only [Nat.add_zero, List.range_zero, List.zipWith_nil_left, List.append_nil]
    by_cases hlt : i.val < v.val.length
    · obtain ⟨v1, hbody, hv1⟩ := drain_step_none logFn fnStop b onStop v i acc hlt (hstop_slot hlt)
      refine ⟨v1, i, ?_, rfl, by rw [hv1], fun j hj => by
        rw [ite_eq_right (by omega)]; simp only [hv1]⟩
      rw [OrderedCollector.insert_and_drain_loop, loop.eq_1]; dsimp only; rw [hbody, bind_ok]
    · have hbody := drain_step_end logFn fnStop b onStop v i acc (by omega)
      refine ⟨v, i, ?_, rfl, rfl, fun j hj => by rw [ite_eq_right (by omega)]⟩
      rw [OrderedCollector.insert_and_drain_loop, loop.eq_1]; dsimp only; rw [hbody, bind_ok]
  | succ k ih =>
    intro v i acc items hlen hle hready hstop_slot
    cases items with
    | nil => simp at hlen
    | cons x xs =>
      have hxs_len : xs.length = k := by simpa using hlen
      have hi_lt : i.val < v.val.length := by omega
      have h0 : v.val[i.val]'hi_lt = some x := by simpa using hready 0 (by omega)
      obtain ⟨v1, i2, hstep, hv1_val, hi2_v⟩ :=
        drain_step_some_cont logFn fnStop b onStop v i acc (acc ++ [(i.val, x)]) x hi_lt h0 (hlog acc i x)
      have hv1_len : v1.val.length = v.val.length := by rw [hv1_val, List.length_set]
      obtain ⟨v', i', hloop, hi'_v, hv'_len, hv'_get⟩ := ih v1 i2 (acc ++ [(i.val, x)]) xs hxs_len
        (by omega)
        (fun d hd => by
          have hne : i.val ≠ i2.val + d := by omega
          simp only [hv1_val, List.getElem_set_ne hne]
          have := hready (d + 1) (by omega)
          simpa [hi2_v, Nat.add_assoc, Nat.add_comm 1 d] using this)
        (fun hlt => by
          have hne : i.val ≠ i2.val + k := by omega
          simp only [hv1_val, List.getElem_set_ne hne]
          have := hstop_slot (by omega)
          simpa [hi2_v, Nat.add_assoc, Nat.add_comm 1 k] using this)
      refine ⟨v', i', ?_, by omega, by omega, ?_⟩
      · rw [OrderedCollector.insert_and_drain_loop, loop.eq_1]; dsimp only; rw [hstep, bind_ok]
        have hzip :
            acc ++ [(i.val, x)] ++ (List.range k).zipWith (fun d y => (i2.val + d, y)) xs =
            acc ++ (List.range (k + 1)).zipWith (fun d y => (i.val + d, y)) (x :: xs) := by
          rw [List.append_assoc, List.range_succ_eq_map, List.zipWith_cons_cons,
              List.zipWith_map_left, Nat.add_zero, List.singleton_append]
          congr 2
          apply List.ext_getElem (by simp)
          intro j hj _; simp [hi2_v]; omega
        rw [← hzip]; exact hloop
      · intro j hj
        rw [hv'_get j hj]
        by_cases hji : j = i.val
        · subst hji
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          simp [hv1_val]
        · by_cases hrange : i2.val ≤ j ∧ j < i2.val + k
          · rw [ite_eq_left hrange, ite_eq_left (by omega)]
          · rw [ite_eq_right hrange, ite_eq_right (by omega)]
            simp [hv1_val, List.getElem_set_ne (Ne.symm hji)]

/-- **Theorem (`B3sumVerify.ordered_collector_insert_and_drain_exact`):** Inserting an item at
    `index` into `OrderedCollector` when `emitted` now has `k` contiguous ready items drains
    those exact `k` items in ascending CLI index order `emitted, emitted + 1, …, emitted + k - 1`
    and advances `self.emitted` by `k`! -/
theorem ordered_collector_insert_and_drain_exact {T T2 : Type}
    (fnStop : core.ops.function.FnOnce T2 Unit Unit)
    (logFn : core.ops.function.FnMut (List (Nat × T)) (Usize × T) Bool)
    (hlog : ∀ (acc : List (Nat × T)) (idx : Usize) (x : T),
      logFn.call_mut acc (idx, x) = ok (true, acc ++ [(idx.val, x)]))
    (c : OrderedCollector T) (index : Usize) (item : T) (acc : List (Nat × T)) (onStop : T2)
    (hidx : index.val < c.results.val.length)
    (k : Nat) (items : List T) (hlen : items.length = k)
    (hle : c.emitted.val + k ≤ c.results.val.length)
    (hready : ∀ d (hd : d < k),
      (c.results.val.set index.val (some item))[c.emitted.val + d]'(by rw [List.length_set]; omega) =
        some (items[d]'(by omega)))
    (hstop_slot : ∀ (hlt : c.emitted.val + k < c.results.val.length),
      (c.results.val.set index.val (some item))[c.emitted.val + k]'(by rw [List.length_set]; omega) = none) :
    ∃ c',
      OrderedCollector.insert_and_drain logFn fnStop c index item acc onStop =
        ok (!c.stopped, c', acc ++ (List.range k).zipWith (fun d x => (c.emitted.val + d, x)) items) ∧
      c'.emitted.val = c.emitted.val + k ∧
      c'.stopped = c.stopped ∧
      c'.results.val.length = c.results.val.length := by
  obtain ⟨back, him, hback⟩ := vec_index_mut_exact c.results index hidx
  let v0 := back (some item)
  have hv0_val : v0.val = c.results.val.set index.val (some item) := (hback (some item)).1
  have hv0_len : v0.val.length = c.results.val.length := (hback (some item)).2
  obtain ⟨v', i', hloop, hi'_v, hv'_len, _⟩ :=
    ordered_collector_drain_ordered fnStop logFn hlog c.stopped onStop k v0 c.emitted acc items hlen
      (by omega)
      (fun d hd => by simp only [hv0_val]; exact hready d hd)
      (fun hlt => by simp only [hv0_val]; exact hstop_slot (by omega))
  refine ⟨{ results := v', emitted := i', stopped := c.stopped }, ?_, hi'_v, rfl,
          by change v'.val.length = c.results.val.length; omega⟩
  simp only [OrderedCollector.insert_and_drain, him, bind_ok, uncurry_apply_pair]
  rw [show back (some item) = v0 from rfl, hloop, bind_ok]
  rfl

/-- **Theorem (`B3sumVerify.ordered_collector_stops_on_false`):** When the next ready item at
    `c.emitted` causes `emit` to return `false`, `OrderedCollector::insert_and_drain` invokes
    `on_stop`, sets `stopped = true`, returns `false`, and does NOT advance `emitted` past it. -/
theorem ordered_collector_stops_on_false {T T1 T2 : Type}
    (fnEmit : core.ops.function.FnMut T1 (Usize × T) Bool)
    (fnStop : core.ops.function.FnOnce T2 Unit Unit)
    (c : OrderedCollector T) (item : T) (emit emit1 : T1) (onStop : T2)
    (hidx : c.emitted.val < c.results.val.length)
    (hemit : fnEmit.call_mut emit (c.emitted, item) = ok (false, emit1))
    (hstop : fnStop.call_once onStop () = ok ()) :
    ∃ c',
      OrderedCollector.insert_and_drain fnEmit fnStop c c.emitted item emit onStop =
        ok (false, c', emit1) ∧
      c'.stopped = true ∧ c'.emitted = c.emitted := by
  obtain ⟨back, him, hback⟩ := vec_index_mut_exact c.results c.emitted hidx
  let v0 := back (some item)
  have hv0_val : v0.val = c.results.val.set c.emitted.val (some item) := (hback (some item)).1
  have hv0_len : v0.val.length = c.results.val.length := (hback (some item)).2
  have hslot : v0.val[c.emitted.val]'(by omega) = some item := by
    simp [hv0_val, List.getElem_set_self]
  obtain ⟨v1, hbody, _⟩ :=
    drain_step_some_stop fnEmit fnStop c.stopped onStop v0 c.emitted emit emit1 item (by omega) hslot hemit hstop
  refine ⟨{ results := v1, emitted := c.emitted, stopped := true }, ?_, rfl, rfl⟩
  simp only [OrderedCollector.insert_and_drain, him, bind_ok, uncurry_apply_pair]
  rw [show back (some item) = v0 from rfl, OrderedCollector.insert_and_drain_loop, loop.eq_1]
  dsimp only; rw [hbody, bind_ok, bind_ok]
  rfl

end B3sumVerify
