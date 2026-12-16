import Manifest.Trace

/-! Converse: any finite history suffices. Count every consumed byte for
    classification, not just those kept in the bounded vector. -/
open Aeneas Aeneas.Std Result manifest_api Checked
open manifest_api.check
namespace B3sumVerify.Line

def keep (budget : Nat) : Parts → List U8
  | [] => []
  | x :: xs => if x.length ≤ budget then x ++ keep (budget - x.length) xs else []

/-- The largest initial sequence of complete consumed portions that fits.
    The first discarded portion might itself be larger than the entire
    budget. In particular this is not a promise to fill up to the limit. -/
theorem storage (budget : Nat) (parts : Parts) :
    ∃ saved rest : Parts, parts = saved ++ rest ∧ keep budget parts = saved.flatten ∧
      saved.flatten.length ≤ budget ∧
      ∀ x xs, rest = x :: xs → budget < saved.flatten.length + x.length := by
  induction parts generalizing budget with
  | nil => exact ⟨[],[],rfl,rfl,Nat.zero_le _,by simp⟩
  | cons x xs ih =>
    by_cases fits : x.length ≤ budget
    · obtain ⟨a,b,split,kept,len,stop⟩ := ih (budget - x.length)
      refine ⟨x::a,b,congrArg (x :: ·) split,?_,?_,?_⟩
      · rw [keep,ite_eq_left fits,kept,List.flatten_cons]
      · rw [List.flatten_cons,List.length_append]; omega
      · intro y ys eq; have := stop y ys eq
        rw [List.flatten_cons,List.length_append]; omega
    · refine ⟨[],x::xs,rfl,?_,Nat.zero_le _,?_⟩
      · rw [keep,ite_eq_right fits]; rfl
      · intro y ys eq; cases eq; simp only [List.flatten_nil,List.length_nil,Nat.zero_add]; omega

theorem whole {budget : Nat} {parts : Parts} (fits : parts.flatten.length ≤ budget) :
    keep budget parts = parts.flatten := by
  induction parts generalizing budget with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons,List.length_append] at fits
    rw [keep,ite_eq_left (by omega),List.flatten_cons,ih (by omega)]

def saved (m : Usize) (v : Buffer) (large : Bool) (ps : Parts) : List U8 :=
  if large then v.val else v.val ++ keep (m.val - v.val.length) ps

def spilled (m : Usize) (v : Buffer) (large : Bool) (ps : Parts) : Bool :=
  large || decide (m.val < v.val.length + ps.flatten.length)

private theorem start (m : Usize) (v : Buffer) (large : Bool) (fit : v.val.length ≤ m.val) :
    saved m v large [] = v.val ∧ spilled m v large [] = large := by
  simp [saved,keep,spilled,Nat.not_lt.mpr fit]

private theorem accumulate {m : Usize} {v u : Buffer} {g : Bool} {s : Bytes} {n : Usize}
    (bound : n.val ≤ s.val.length) (fit : v.val.length ≤ m.val)
    (step : u.val = if over m v g n then v.val else v.val ++ s.val.take n.val) (ps : Parts) :
    saved m v g (s.val.take n.val :: ps) = saved m u (over m v g n) ps ∧
    spilled m v g (s.val.take n.val :: ps) = spilled m u (over m v g n) ps := by
  have l : (s.val.take n.val).length = n.val := by rw [List.length_take,Nat.min_eq_left bound]
  cases g
  · by_cases room : v.val.length + n.val ≤ m.val
    · have flag : over m v false n = false := by simp [over,Nat.not_lt.mpr room]
      rw [flag,ite_eq_right (by decide)] at step
      simp only [saved,spilled,flag,Bool.false_eq_true,↓reduceIte,step,keep,l,List.length_append,
        List.flatten_cons,ite_eq_left (show n.val ≤ m.val - v.val.length by omega),List.append_assoc,
        Nat.sub_add_eq,Nat.add_assoc,and_self]
    · have flag : over m v false n = true := by simp [over,Nat.lt_of_not_le room]
      have full : m.val < v.val.length + (n.val + ps.flatten.length) := by omega
      rw [flag,ite_eq_left rfl] at step
      simp only [saved,spilled,flag,Bool.false_eq_true,↓reduceIte,step,keep,l,List.length_append,
        List.flatten_cons,ite_eq_right (show ¬n.val ≤ m.val - v.val.length by omega),List.append_nil,
        full,decide_true,Bool.false_or,Bool.true_or,and_self]
  · simp [over] at step
    simp [saved,spilled,over,step]

variable [svc : Services] {R : Type} {d : Reader R}

private theorem done {m v g r} {a : Done R}
    (step : read_check_line_bounded_loop.body d m r v g = ok (.done a)) :
    read_check_line_bounded_loop d r v m g = ok a := by
  unfold read_check_line_bounded_loop; rw [loop.eq_1]; simp only [step,bind_ok]

private theorem resume {m v g r u w h}
    (step : read_check_line_bounded_loop.body d m r v g = ok (.cont (u,w,h))) :
    read_check_line_bounded_loop d r v m g = read_check_line_bounded_loop d u w m h := by
  unfold read_check_line_bounded_loop; rw [loop.eq_1]; simp only [step,bind_ok]

theorem replay {r t parts why} (path : History d r t parts why)
    (m : Usize) (v : Buffer) (g : Bool) (fit : v.val.length ≤ m.val) :
    ∃ u : Buffer, read_check_line_bounded_loop d r v m g = ok (why.signal,t,u,spilled m v g parts) ∧
      u.val = saved m v g parts := by
  induction path generalizing v g with
  | eof fill no =>
    obtain ⟨val,flag⟩ := start m v g fit
    exact ⟨v,by rw [flag]; exact done (empty m v g fill no),val.symm⟩
  | failure fill bad =>
    obtain ⟨val,flag⟩ := start m v g fit
    refine ⟨v,?_,val.symm⟩
    rw [flag]; apply done; rw [error m v g fill,ite_eq_right bad]; rfl
  | retry fill yes _ ih =>
    have step := error m v g fill
    rw [ite_eq_left yes] at step
    rw [resume step]; exact ih v g fit
  | @next r t u s n z ps why fill pos cut take _ ih =>
    obtain ⟨b,room,stored,run⟩ := request m v g fill pos cut fit
    obtain ⟨bytes,flag⟩ := accumulate cut.bounds.1 fit stored ps
    simp only [take,bind_ok,route,Bool.false_eq_true,↓reduceIte] at run
    rw [resume run,bytes,flag]; exact ih b _ room
  | last fill pos cut take =>
    obtain ⟨b,room,stored,run⟩ := request m v g fill pos cut fit
    obtain ⟨bytes,flag⟩ := accumulate cut.bounds.1 fit stored []
    simp only [take,bind_ok,route,↓reduceIte] at run
    rw [bytes,flag,(start m b _ room).1,(start m b _ room).2]
    exact ⟨b,done run,rfl⟩

end B3sumVerify.Line
