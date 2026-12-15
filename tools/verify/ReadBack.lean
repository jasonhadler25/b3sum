import Fill

/-! Converse: a finite account of the reads is sufficient, not just
    necessary. No global reader law or bound on the number of retries
    is needed to execute such a path. -/
open Aeneas Aeneas.Std Result b3sum_api
namespace B3sumVerify.Packet

variable [files : FileCalls] {R : Type} {d : Read R} {low : Nat}

private theorem read_step {r t : R} {s w : S U8} {z : IORes Usize}
    (b : S U8) (k : Usize) (fit : k.val ≤ b.val.length) (space : b.val.drop k.val = s.val)
    (bound : floorSize files.minimum.val b.val.length = low)
    (room : Room low s.val.length) (len : w.val.length = s.val.length)
    (call : d.read r s = ok (z,t,w)) (result : ∀ n, z = .Ok n → n.val ≤ s.val.length) :
    ∃ c : S U8,
      fill_loop.body d files.minimum r b k = ok (react k z t c) ∧
      c.val.length = b.val.length ∧ c.val = b.val.take k.val ++ w.val ∧
      c.val.take k.val = b.val.take k.val ∧ c.val.drop k.val = w.val := by
  obtain ⟨q,back,view,eq,write⟩ := offer b k fit
  have same : q = s := by apply Slice.ext; rw [eq,space]
  subst q
  have size : s.val.length = b.val.length - k.val := by rw [← space,List.length_drop]
  have first : (b.val.take k.val).length = k.val := by rw [List.length_take,Nat.min_eq_left fit]
  have stored := write w len
  refine ⟨back w,request d _ _ _ _ (by rwa [bound,← size]) _ _ view _ _ _ call ?_,?_,stored,?_,?_⟩
  · intro n e; have := result n e; omega
  · rw [stored,List.length_append,first]; omega
  · rw [stored,List.take_left' first]
  · rw [stored,List.drop_left' first]

private theorem finish {r : R} {b : S U8} {k : Usize} {a : Reply R}
    (step : fill_loop.body d files.minimum r b k = ok (.done a)) :
    fill_loop d r b files.minimum k = ok a := by
  unfold fill_loop; rw [loop.eq_1]; simp only [step,bind_ok]

private theorem continue_at {r t : R} {b c : S U8} {k n : Usize}
    (step : fill_loop.body d files.minimum r b k = ok (.cont (t,c,n))) :
    fill_loop d r b files.minimum k = fill_loop d t c files.minimum n := by
  unfold fill_loop; rw [loop.eq_1]; simp only [step,bind_ok]

private theorem replay {r space t data tail stop} (path : Reads d low r space t data tail stop)
    (n : Usize) (out : S U8) :
    ∀ (b : S U8) (k : Usize), k.val ≤ b.val.length → b.val.drop k.val = space →
      floorSize files.minimum.val b.val.length = low →
      n.val = k.val + data.length → out.val = b.val.take k.val ++ data ++ tail →
      fill_loop d r b files.minimum k = ok (stop.answer n,t,out) := by
  induction path with
  | pause no =>
    intro b k fit rem bound total layout
    have hk : n = k := UScalar.eq_of_val_eq total
    have same : out = b := by
      apply Slice.ext; rw [layout,List.append_nil,← rem,List.take_append_drop]
    rw [hk,same]; apply finish; apply pause
    rw [bound,← List.length_drop,rem]; exact no
  | eof room len call =>
    intro b k fit rem bound total layout
    obtain ⟨c,step,_,stored,_⟩ := read_step b k fit rem bound room len call (by
      intro n h; cases h; exact Nat.zero_le _)
    have hk : n = k := UScalar.eq_of_val_eq total
    have same : out = c := by apply Slice.ext; rw [layout,List.append_nil,stored]
    rw [hk,same]; apply finish
    simpa only [react,Checked.lit,↓reduceIte,Stop.answer] using step
  | error room len call no =>
    intro b k fit rem bound total layout
    obtain ⟨c,step,_,stored,_⟩ := read_step b k fit rem bound room len call (by intro n h; cases h)
    have same : out = c := by apply Slice.ext; rw [layout,List.append_nil,stored]
    rw [same]; apply finish
    simpa only [react,no,↓reduceIte,Stop.answer] using step
  | retry room len call yes _ ih =>
    intro b k fit rem bound total layout
    obtain ⟨c,step,l,_,saved,rest⟩ := read_step b k fit rem bound room len call (by intro n h; cases h)
    simp only [react,yes,↓reduceIte] at step
    rw [continue_at step]
    exact ih c k (by rwa [l]) rest (by rwa [l]) total (by rwa [saved])
  | @bytes r r' s w count _ _ _ _ room len call pos enough _ ih =>
    intro b k fit rem bound total layout
    obtain ⟨c,step,l,_,saved,rest⟩ := read_step b k fit rem bound room len call (by
      intro n h; cases h; exact enough)
    simp only [react,Nat.ne_of_gt pos,↓reduceIte] at step
    rw [continue_at step]
    have size : s.val.length = b.val.length - k.val := by rw [← rem,List.length_drop]
    have lim : k.val + count.val ≤ b.val.length := by omega
    have v := (advance k count (Nat.le_trans lim b.property)).2
    apply ih c (next k count) (by rwa [l,v]) _ (by rwa [l])
    · rw [List.length_append,List.length_take,Nat.min_eq_left (by omega)] at total
      omega
    · rw [v,List.take_add,saved,rest,layout,List.append_assoc (b.val.take k.val)]
      simp only [List.append_assoc]
    · rw [v,← List.drop_drop,rest]

/-- Exact reader, data, EOF flag and post-buffer for any finite account. -/
theorem of_reads {r t : R} {b : S U8} {data tail stop}
    (path : Reads d (floorSize files.minimum.val b.val.length) r b.val t data tail stop) (n : Usize) (out : S U8) (count : n.val = data.length)
    (layout : out.val = data ++ tail) : fill d r b = ok (stop.answer n,t,out) := by
  rw [fill,min_packet_read_len,bind_ok]
  apply replay path n out b 0#usize (Nat.zero_le _) (List.drop_zero) rfl
  · simpa only [Checked.lit,Nat.zero_add] using count
  · simpa only [Checked.lit,List.take_zero,List.nil_append] using layout

/-- No assumed chunk boundaries. This iff also identifies precisely
    which buffer and reader the caller gets back on fatal errors. -/
theorem exact_reads (live : R → Prop) (r : R) (b : S U8) (good : live r)
    (law : Honors d live (floorSize files.minimum.val b.val.length)) (z : IORes (Usize × Bool))
    (t : R) (out : S U8) :
    fill d r b = ok (z,t,out) ↔
    ∃ (data tail : List U8) (why : Stop) (n : Usize),
      Reads d (floorSize files.minimum.val b.val.length) r b.val t data tail why ∧
      out.val = data ++ tail ∧ n.val = data.length ∧ z = why.answer n := by
  constructor
  · intro ret
    have post := safe d live r b good law
    rw [ret,WP.dspec_ok] at post
    simpa only [Post,Checked.lit,List.drop_zero,List.take_zero,List.nil_append,Nat.zero_add] using post
  · rintro ⟨data,tail,why,n,path,layout,count,rfl⟩
    exact of_reads path n out count layout

/-- An empty destination does not even ask the supplied reader. -/
theorem empty (d : Read R) (r : R) (b : S U8) (zero : b.val.length = 0) :
    fill d r b = ok (.Ok (0#usize,false),r,b) := by
  rw [fill,min_packet_read_len,bind_ok]
  apply finish; apply pause
  simp [Room,zero]

/-- State and suffix may both change on interruption. For example the
    next real read can observe EOF. No assumption about future replies. -/
theorem retry_eof (r t u : R) (a b c : S U8) (e : Err) (nz : 0 < a.val.length)
    (interrupted : files.kind e = .Interrupted) (first : d.read r a = ok (.Err e,t,b))
    (second : d.read t b = ok (.Ok 0#usize,u,c))
    (l : b.val.length = a.val.length) (l' : c.val.length = b.val.length) :
    fill d r a = ok (.Ok (0#usize,true),u,c) := by
  have room : Room (floorSize files.minimum.val a.val.length) a.val.length := by
    unfold Room floorSize; split <;> omega
  have hist := Reads.retry room l first interrupted (Reads.eof (by rwa [l]) l' second)
  exact of_reads hist 0#usize c rfl rfl

/-- A first short reply leaving less than a packet stops the operation
    rather than issuing an undersized second request. Includes a reader
    which changes bytes outside its reported prefix. -/
theorem packet_tail (r t : R) (b out : S U8) (n : Usize)
    (first : d.read r b = ok (.Ok n,t,out)) (extent : out.val.length = b.val.length)
    (pos : 0 < n.val) (fit : n.val ≤ b.val.length)
    (ample : files.minimum.val ≤ b.val.length)
    (short : b.val.length - n.val < files.minimum.val) :
    fill d r b = ok (.Ok (n,false),t,out) := by
  have room : Room (floorSize files.minimum.val b.val.length) b.val.length := by
    rw [Room,floorSize,ite_eq_left ample]; omega
  have no : ¬ Room (floorSize files.minimum.val b.val.length) (out.val.drop n.val).length := by
    rw [Room,floorSize,ite_eq_left ample,List.length_drop,extent]; omega
  have hist := Reads.bytes room extent first pos fit (.pause no)
  exact of_reads hist n out (by rw [List.append_nil,List.length_take,extent,Nat.min_eq_left fit])
    (by rw [List.append_nil,List.take_append_drop])

end B3sumVerify.Packet
