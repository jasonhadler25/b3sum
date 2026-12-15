import ReadTrace

/-! Partial correctness for arbitrary reader state machines. We use the
    actual partial fixpoint: an infinite stream of interruptions need
    not terminate. A returned answer has a finite, checked read history. -/
open Aeneas Aeneas.Std Result b3sum_api Checked
namespace B3sumVerify.Packet

variable {R : Type}

private theorem writeback (b w c : S U8) (k : Usize) (fit : k.val ≤ b.val.length)
    (copied : c.val = b.val.take k.val ++ w.val) (n : Nat) :
    c.val.take (k.val + n) = b.val.take k.val ++ w.val.take n ∧
    c.val.drop (k.val + n) = w.val.drop n := by
  have a : (b.val.take k.val).length = k.val := by rw [List.length_take, Nat.min_eq_left fit]
  have first : c.val.take k.val = b.val.take k.val := by rw [copied,List.take_left' a]
  have rest : c.val.drop k.val = w.val := by rw [copied,List.drop_left' a]
  rw [List.take_add,first,rest,← List.drop_drop,rest]; exact ⟨rfl,rfl⟩

variable [files : FileCalls] (d : Read R) (live : R → Prop) (low : Nat)

private def Safe (f : State R → Result (Reply R)) : Prop :=
  ∀ (r : R) (b : S U8) (k : Usize), live r → k.val ≤ b.val.length →
    floorSize files.minimum.val b.val.length = low →
    WP.dspec (f (r,b,k)) (Post d low r b k)

private theorem admissible : Lean.Order.admissible (Safe d live low) := by
  unfold Safe
  repeat' (apply Lean.Order.admissible_pi; intro)
  exact WP.dspec_func_admissible _ _

theorem safe_loop (law : Honors d live low) (reader : R) (buffer : S U8) (pos : Usize)
    (hr : live reader) (hk : pos.val ≤ buffer.val.length)
    (hl : floorSize files.minimum.val buffer.val.length = low) :
    WP.dspec (fill_loop d reader buffer files.minimum pos) (Post d low reader buffer pos) := by
  let body : State R → _ := fun (r,b,k) => fill_loop.body d files.minimum r b k
  refine Std.loop.fixpoint_induct body (Safe d live low) (admissible d live low) ?_
    reader buffer pos hr hk hl
  intro run ih r b k good fit lowEq
  dsimp only [body]
  by_cases can : Room low (b.val.length - k.val)
  · obtain ⟨s,back,view,slice,write⟩ := offer b k fit
    have len : s.val.length = b.val.length - k.val := by rw [slice,List.length_drop]
    have room : Room low s.val.length := by rwa [len]
    obtain ⟨z,t,w,read,good',ext,count⟩ := law r good s room
    have within (n : Usize) (h : z = .Ok n) : k.val + n.val ≤ b.val.length := by
      have := count n h; omega
    have req := request d files.minimum r b k (by rwa [lowEq]) s back view z t w read within
    have saved := write w ext
    have length : (back w).val.length = b.val.length := by
      rw [saved,List.length_append,List.length_take]; omega
    have low' : floorSize files.minimum.val (back w).val.length = low := by rwa [length]
    simp only [req,bind_ok]
    cases z with
    | Ok n =>
      by_cases zero : n.val = 0
      · have eq : n = 0#usize := UScalar.eq_of_val_eq zero
        subst n
        simp only [react,lit,↓reduceIte,WP.dspec_ok]
        refine ⟨[],w.val,.eof,k,?_,?_,rfl,rfl⟩
        · rw [← slice]; exact .eof room ext read
        · simpa only [List.append_nil] using saved
      · have h := within n rfl
        have v := (advance k n (Nat.le_trans h b.property)).2
        have fit' : (next k n).val ≤ (back w).val.length := by omega
        simp only [react,zero,↓reduceIte]
        apply WP.dspec_mono (ih t (back w) (next k n) good' fit' low')
        rintro out ⟨data,tail,stop,N,hist,bytes,total,result⟩
        have pieces := writeback b w (back w) k fit saved n.val
        rw [v,pieces.2] at hist
        rw [v,pieces.1] at bytes
        refine ⟨w.val.take n.val ++ data,tail,stop,N,?_,?_,?_,result⟩
        · rw [← slice]; exact .bytes room ext read (Nat.pos_of_ne_zero zero) (count n rfl) hist
        · simpa only [List.append_assoc] using bytes
        · rw [List.length_append,List.length_take]; omega
    | Err e =>
      by_cases again : files.kind e = .Interrupted
      · simp only [react,again,↓reduceIte]
        apply WP.dspec_mono (ih t (back w) k good' (by rwa [length]) low')
        rintro out ⟨data,tail,stop,N,hist,bytes,total,result⟩
        have pieces := writeback b w (back w) k fit saved 0
        simp only [Nat.add_zero,List.take_zero,List.append_nil,List.drop_zero] at pieces
        rw [pieces.2] at hist
        rw [pieces.1] at bytes
        refine ⟨data,tail,stop,N,?_,bytes,total,result⟩
        rw [← slice]; exact .retry room ext read again hist
      · simp only [react,again,↓reduceIte,WP.dspec_ok]
        refine ⟨[],w.val,.error e,k,?_,?_,rfl,rfl⟩
        · rw [← slice]; exact .error room ext read again
        · simpa only [List.append_nil] using saved
  · have stop := pause d files.minimum r b k (by rwa [lowEq])
    simp only [stop,bind_ok,WP.dspec_ok]
    exact ⟨[],b.val.drop k.val,.pause,k,.pause (by rwa [List.length_drop]),
      by simp only [List.append_nil,List.take_append_drop],rfl,rfl⟩

/-- No panic and a precise postcondition if the call returns. No
    termination premise, no preselected trace and no fixed error offsets. -/
theorem safe (r : R) (b : S U8) (good : live r)
    (law : Honors d live (floorSize files.minimum.val b.val.length)) :
    WP.dspec (fill d r b) (Post d (floorSize files.minimum.val b.val.length) r b 0#usize) := by
  rw [fill,min_packet_read_len,bind_ok]
  exact safe_loop d live _ law r b 0#usize good (Nat.zero_le _) rfl

/-- For a successful return, the exact bytes reported are the concatenated
    successful reads. EOF iff there is still room for a further request:
    neither a full buffer nor stopping short for the next packet is EOF. -/
theorem success (r : R) (b : S U8) (good : live r)
    (law : Honors d live (floorSize files.minimum.val b.val.length))
    (n : Usize) (eof : Bool) (t : R) (out : S U8)
    (returned : fill d r b = ok (.Ok (n,eof),t,out)) :
    let limit := floorSize files.minimum.val b.val.length
    out.val.length = b.val.length ∧ n.val ≤ b.val.length ∧
    Reads d limit r b.val t (out.val.take n.val) (out.val.drop n.val) (if eof then .eof else .pause) ∧
    (eof = true ↔ Room limit (b.val.length - n.val)) := by
  intro limit
  have post := safe d live r b good law
  rw [returned,WP.dspec_ok] at post
  obtain ⟨data,tail,stop,N,hist,layout,count,answer⟩ := post
  simp only [lit,List.take_zero,List.nil_append,List.drop_zero,Nat.zero_add] at hist layout count
  change core.result.Result.Ok (n,eof) = _ at answer
  have len := hist.account.1
  have eq : n = N ∧ stop = (if eof then .eof else .pause) := by
    cases stop <;> cases eof <;> simp [Stop.answer] at answer <;> exact ⟨answer,rfl⟩
  obtain ⟨rfl,rfl⟩ := eq
  have last := hist.account.2
  have contents : out.val = data ++ tail := layout
  have read : b.val.length - n.val = tail.length := by change data.length + tail.length = _ at len; omega
  rw [contents,List.length_append,count,List.take_left,List.drop_left]
  refine ⟨len,by omega,hist,?_⟩
  rw [← count,read]
  cases eof with
  | false => exact iff_of_false (by decide) last
  | true => exact iff_of_true rfl last.1

/-- In particular a claimed EOF has a last read on at least `minimum`
    bytes if the initial capacity was that large. The reply is `Ok(0)`. -/
theorem eof_observed (r : R) (b : S U8) (good : live r)
    (law : Honors d live (floorSize files.minimum.val b.val.length))
    (n : Usize) (t : R) (out : S U8) (returned : fill d r b = ok (.Ok (n,true),t,out)) :
    n.val < b.val.length ∧ ∃ before s w, d.read before s = ok (.Ok 0#usize,t,w) ∧
      n.val + s.val.length = b.val.length ∧ w.val = out.val.drop n.val ∧
      (files.minimum.val ≤ b.val.length → files.minimum.val ≤ s.val.length) := by
  obtain ⟨len,le,reads,space⟩ := success d live r b good law n true t out returned
  have pos := (space.mp rfl).1
  obtain ⟨_,before,s,w,call,width,tail⟩ := reads.account.2
  rw [List.length_drop,len] at width
  refine ⟨by omega,before,s,w,call,by omega,tail,?_⟩
  intro ample
  rw [width]; simpa [floorSize,ample] using (space.mp rfl).2

theorem error_observed (r : R) (b : S U8) (good : live r)
    (law : Honors d live (floorSize files.minimum.val b.val.length))
    (e : Err) (t : R) (out : S U8) (returned : fill d r b = ok (.Err e,t,out)) :
    files.kind e ≠ .Interrupted ∧ ∃ before s w, d.read before s = ok (.Err e,t,w) ∧
      Room (floorSize files.minimum.val b.val.length) s.val.length := by
  have post := safe d live r b good law
  rw [returned,WP.dspec_ok] at post
  obtain ⟨_,_,stop,_,hist,_,_,answer⟩ := post
  change core.result.Result.Err e = _ at answer
  cases stop with
  | pause | eof => contradiction
  | error err =>
    have eq : e = err := core.result.Result.Err.inj answer
    subst err
    obtain ⟨no,space,before,s,w,call,width,_⟩ := hist.account.2
    exact ⟨no,before,s,w,call,by rwa [width]⟩

end B3sumVerify.Packet
