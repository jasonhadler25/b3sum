import Manifest.Step

/-! A finite conversation with the actual buffered reader. Neither the
    limit nor the accumulator figures in which bytes it must consume. -/
open Aeneas Aeneas.Std Result manifest_api Checked
open manifest_api.check
namespace B3sumVerify.Line

inductive Stop where
  | newline
  | eof
  | failure (e : Err)

def Stop.signal : Stop → Answer
  | .newline | .eof => .Ok none
  | .failure e => .Err e

abbrev Parts := List (List U8)
variable [svc : Services] {R : Type}

/-- Successful fills contribute exactly the prefix up to the first LF,
    inclusive, or the whole nonempty offer when it has no LF. Only those
    prefixes get a consume call. Even errors have a reader writeback. -/
inductive History (d : Reader R) : R → R → Parts → Stop → Prop
  | eof {r t s} (fill : d.fill_buf r = ok (.Ok s,t)) (no : s.val.length = 0) :
      History d r t [] .eof
  | failure {r t e} (fill : d.fill_buf r = ok (.Err e,t)) (bad : svc.kind e ≠ .Interrupted) :
      History d r t [] (.failure e)
  | retry {r t e z parts why} (fill : d.fill_buf r = ok (.Err e,t)) (yes : svc.kind e = .Interrupted)
      (more : History d t z parts why) : History d r z parts why
  | next {r t u s n z parts why} (fill : d.fill_buf r = ok (.Ok s,t)) (pos : 0 < s.val.length)
      (cut : Cut s n false) (take : d.consume t n = ok u) (more : History d u z parts why) :
      History d r z (s.val.take n.val :: parts) why
  | last {r t u s n} (fill : d.fill_buf r = ok (.Ok s,t)) (pos : 0 < s.val.length)
      (cut : Cut s n true) (take : d.consume t n = ok u) :
      History d r u [s.val.take n.val] .newline

variable {d : Reader R}

private def Post (d : Reader R) (m : Usize) (v : State R) (a : Done R) : Prop :=
  v.2.1.val.length ≤ m.val → ∃ parts why, History d v.1 a.2.1 parts why

/-- The least fixed point can return only after such a finite history.
    No bound on the number of interruptions or on the length of a line. -/
theorem history (m : Usize) (r : R) (v : Buffer) (large : Bool) (a : Done R)
    (fit : v.val.length ≤ m.val) (ret : read_check_line_bounded_loop d r v m large = ok a) :
    ∃ parts why, History d r a.2.1 parts why := by
  let step : State R → _ := fun (s,b,g) => read_check_line_bounded_loop.body d m s b g
  let inv := fun (f : State R → Result (Done R)) => ∀ x y, f x = ok y → Post d m x y
  have adm : Lean.Order.admissible inv := Lean.Order.admissible_pi_apply _ fun _ => admissible_ok _
  refine Std.loop.fixpoint_induct step inv adm ?_ (r,v,large) a ret fit
  rintro run ih ⟨r,v,g⟩ a h fit
  dsimp only [step] at h
  have asked := h
  rw [read_check_line_bounded_loop.body,Std.bind_assoc] at asked
  obtain ⟨⟨z,t⟩,fill,_⟩ := prior asked
  cases z with
  | Err e =>
    rw [error m v g fill,bind_ok] at h
    by_cases yes : svc.kind e = .Interrupted
    · rw [ite_eq_left yes] at h
      obtain ⟨parts,why,more⟩ := ih (t,v,g) a h fit
      exact ⟨_,_,.retry fill yes more⟩
    · rw [ite_eq_right yes] at h
      have eq : (core.result.Result.Err e,t,v,g) = a := ok_injective h
      subst a
      exact ⟨_,_,.failure fill yes⟩
  | Ok s =>
    by_cases no : s.val.length = 0
    · rw [empty m v g fill no,bind_ok] at h
      have eq : (core.result.Result.Ok none,t,v,g) = a := ok_injective h
      subst a
      exact ⟨_,_,.eof fill no⟩
    have pos := Nat.pos_of_ne_zero no
    obtain ⟨n,last,cut⟩ := Cut.exists s
    obtain ⟨b,room,_,eq⟩ := request m v g fill pos cut fit
    rw [eq,Std.bind_assoc] at h
    obtain ⟨u,take,rest⟩ := prior h
    cases last
    · simp only [bind_ok,route,Bool.false_eq_true,↓reduceIte] at rest
      obtain ⟨pieces,why,more⟩ := ih (u,b,over m v g n) a rest room
      exact ⟨_,_,.next fill pos cut take more⟩
    · simp only [bind_ok,route,↓reduceIte] at rest
      have same : (core.result.Result.Ok none,u,b,over m v g n) = a := ok_injective rest
      subst a
      exact ⟨_,_,.last fill pos cut take⟩

end B3sumVerify.Line
