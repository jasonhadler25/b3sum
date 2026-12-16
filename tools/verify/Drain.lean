import Receipt

/-! Inversion at the two places where the buffer can force a call to
    `write_all_stdout`. Do not assume any syscall returns normally just
    because it is *mentioned* by an untaken branch. -/
open Aeneas Aeneas.Std Result b3sum_api Checked
namespace B3sumVerify.Delivery
open Layout
variable [files : FileCalls]

private theorem response (s : S U8) (possible : Possible (output.write_all_stdout s)) :
    ∃ n z, output.write_all_stdout s = ok (n,z) := by
  rcases possible with good | ⟨⟨n,z⟩,run⟩
  · exact ⟨_,_,(Stdout.writes_all s (good s)).1⟩
  · exact ⟨n,z,run⟩

theorem first (o : Buf) (s : S U8) (xs : List (S U8))
    (can : Possible (put (s :: xs) drain o)) : Possible (output.OutBuf.write_bytes o s) := by
  simp only [put,thenIO] at can; exact can.first

/-- Overflow needs a pre-flush. A large request needs an additional
    direct write only if that flush succeeds. -/
theorem overflow (o : Buf) (hp : o.poisoned = false) (s : S U8)
    (over : 32768 < o.buf.val.length + s.val.length)
    (fits : o.buf.val.length + s.val.length ≤ UScalar.max .Usize)
    (can : Possible (output.OutBuf.write_bytes o s)) :
    ∃ w z, output.write_all_stdout o.buf.deref = ok (w,z) ∧
      (z = .Ok () → 32768 ≤ s.val.length → ∃ n r, output.write_all_stdout s = ok (n,r)) := by
  rcases can with good | ⟨a,run⟩
  · exact ⟨_,_,(Stdout.writes_all _ (good _)).1,fun _ _ => response _ (.inl good)⟩
  obtain ⟨cap,size,value⟩ := out_buf_cap_val
  obtain ⟨sum,add,val⟩ := succeeds
    (UScalar.add_spec (x := o.buf.len) (y := s.len) fits)
  have wrapped : Std.lift (Usize.wrapping_add o.buf.len s.len) = ok sum :=
    congrArg ok (wrapAdd _ _ _ val)
  have gt : sum > cap := (UScalar.lt_equiv ..).mpr (by rw [value,val]; exact over)
  simp only [output.OutBuf.write_bytes,check_poison_exact,hp,Bool.false_eq_true,↓reduceIte,
    core.result.Result.Insts.CoreOpsTry.branch,And.intro add wrapped,size,gt,bind_ok,
    Stdout.flush_as_write o hp,Std.bind_assoc] at run
  obtain ⟨⟨w,z⟩,req,more⟩ := Checked.prior run
  refine ⟨w,z,req,?_⟩
  intro success big
  have ge : s.len ≥ cap := (UScalar.le_equiv ..).mpr (by rw [value]; exact big)
  simp only [success,bind_ok,uncurry_apply_pair,ge,↓reduceIte] at more
  obtain ⟨⟨n,r⟩,sent,_⟩ := Checked.prior more
  exact ⟨n,r,sent⟩

theorem success {s : S U8} {w : Usize} (ok : output.write_all_stdout s = Result.ok (w,.Ok ())) :
    output.write_all_stdout s = Result.ok (s.len,.Ok ()) ∧
    Writes.Trace Stdout.call () s s.val (.Ok ()) := by
  obtain ⟨data,path,count⟩ := (Stdout.exact_stdout _ _ _).mp ok
  have all := path.account.2.2.mp rfl
  have layout : data = s.val := by rw [path.account.1,all,List.take_length]
  have eq : w = s.len := UScalar.eq_of_val_eq (count.trans all)
  exact ⟨by rwa [eq] at ok,layout ▸ path⟩

/-- No later request on an error; only the prefix already credited by
    the failed call counts for `wrote_any`. -/
theorem stop {s : S U8} {w : Usize} {e : Packet.Err} (tail : List UInt8)
    (failed : output.write_all_stdout s = ok (w,.Err e)) (old : Bool) (p : Buf)
    (clear : p.buf.val = []) (bad : p.poisoned = true)
    (status : p.wrote_any = if 0 < w.val then true else old) :
    Receipt old (s.val.map byte ++ tail) (ok (.Err (.Io e),p)) := by
  obtain ⟨data,path,count⟩ := (Stdout.exact_stdout _ _ _).mp failed
  refine ⟨_,_,_,rfl,.stop path tail,clear,bad,?_⟩
  rw [mark,List.length_map,← count,status]
  split <;> simp_all only [decide_true,decide_false,Bool.true_or,Bool.false_or]

/-- The final flush (also for an empty buffer). -/
theorem last (o : Buf) (hp : o.poisoned = false) (can : Possible (drain o)) :
    Receipt o.wrote_any (o.buf.val.map byte) (drain o) := by
  simp only [drain,thenIO,Stdout.flush_as_write o hp,Std.bind_assoc] at can
  obtain ⟨n,z,write⟩ := response o.buf.deref can.first
  have run := Stdout.flush_as_write o hp
  rw [write,bind_ok] at run
  have view : o.buf.deref.val = o.buf.val := Slice.from_val _ _
  cases z with
  | Ok _ =>
    obtain ⟨full,path⟩ := success write
    have eq := congrArg Prod.fst (ok_injective (write.symm.trans full))
    change n = o.buf.deref.len at eq
    simp only [drain,thenIO,run,bind_ok,done]
    rw [← view,← List.append_nil (o.buf.deref.val.map byte)]
    refine ⟨_,_,_,rfl,.sent path .nil,rfl,rfl,?_⟩
    simp only [Stdout.after,mark,List.append_nil,List.length_map,eq]; rfl
  | Err e =>
    simp only [drain,thenIO,run,bind_ok]
    rw [← view,← List.append_nil (o.buf.deref.val.map byte)]
    apply stop [] write _ _ rfl rfl
    simp only [Stdout.after]; split <;> simp_all only [decide_true,decide_false,Bool.true_or,Bool.false_or]

end B3sumVerify.Delivery
