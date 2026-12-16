import Delivery
import FileResult

/-! Use the positioned-file result, not just an in-memory digest, as
    the printer's input. The file and the display label are parameters:
    no assertion that a path names that file or that a manifest is trusted. -/
open Aeneas Aeneas.Std Result b3sum_api file_end
namespace B3sumVerify.Input

/-- Capped file entry point → printer → caller flush. On promotion, the
    output record must include the counted suffix in the digest, not just
    the capped prefix. `Suffix` exposes the exact input-service premise. -/
theorem printed [rt : B3sumRuntime] [files : FileCalls] (hb : Blake3Contract rt)
    (m : Mode) (f : File) (buf endBuf : Buffer) (eof seq pool : Bool) (more : List U8) (after : File)
    (read : pread_rest_capped f buf 4194304#usize = ok (.Ok (eof,seq),f,endBuf))
    (choose : rt.use_pool_for endBuf.deref.len = ok pool)
    (suffix : Suffix m f endBuf eof seq more after)
    (fit : endBuf.deref.val.length + more.length < 2^64)
    (a : Args) (len : U64) (fmt : args.OutputFormat) (p : std.path.Path) (v : Layout.Name)
    (cmd : a.command = .Hash len 0#u64 fmt) (short : len.val ≤ 32)
    (shown : Layout.named fmt → Layout.Visible p v) (o : output.OutBuf) (hp : o.poisoned = false)
    (cap : o.buf.val.length ≤ 32768)
    (size : 32768 + (Layout.record fmt v ((c2spDigest m (endBuf.deref.val ++ more)).take len.val)).length
      ≤ UScalar.max .Usize) :
    ∃ answer, finish_positioned_hash m f buf = ok (.Ok answer,after,endBuf) ∧
      Correct m (endBuf.deref.val ++ more) seq answer ∧
      Delivery.Settles o (Layout.record fmt v ((c2spDigest m (endBuf.deref.val ++ more)).take len.val))
        (Delivery.emit answer.hash p a o) := by
  obtain ⟨answer,run,c⟩ := finish hb m f buf endBuf eof seq pool more after read choose suffix fit
  obtain ⟨xs,eq,route⟩ := Layout.print hb.hash_as_bytes_exact answer.hash a len _ fmt p v cmd short shown
  rw [c.1] at eq
  exact ⟨answer,run,c,Delivery.of_route hp cap size eq route⟩

/-- Joint consistency, including actual short writes. Supply a displayed
    label, a promoted tail, and a service crediting just ONE byte per
    nonempty offer. The printer has to realize the entire expected record,
    even across capacity boundaries. No oracle for any b3sum output call. -/
theorem printable (m : Mode) (f : File) (buf : Buffer) (extra : S U8)
    (fit : buf.deref.val.length + extra.val.length < 2^64)
    (a : Args) (len : U64) (fmt : args.OutputFormat) (p : std.path.Path) (label : Str)
    (cmd : a.command = .Hash len 0#u64 fmt) (short : len.val ≤ 32)
    (o : output.OutBuf) (hp : o.poisoned = false) (cap : o.buf.val.length ≤ 32768)
    (size : 32768 + (Layout.record fmt ⟨label,false⟩
      ((c2spDigest m (buf.deref.val ++ extra.val)).take len.val)).length ≤ UScalar.max .Usize) :
    let all := o.buf.val.map byte ++ Layout.record fmt ⟨label,false⟩
      ((c2spDigest m (buf.deref.val ++ extra.val)).take len.val)
    ∃ (lib : B3sumRuntime) (answer : HashRead) (b : output.OutBuf), Blake3Contract lib ∧
      @finish_positioned_hash lib (replies extra) m f buf = ok (.Ok answer,f,buf) ∧
      @Delivery.emit (replies extra) lib answer.hash p a o = ok (.Ok (),b) ∧
      @Delivery.Reports (replies extra) all all (.Ok ()) ∧ b.buf.val = [] ∧ b.poisoned = false := by
  intro all
  obtain ⟨rt,hb,hh⟩ := runtime_consistent
  let lib : B3sumRuntime := { rt with
    path_display := fun _ => ok (.Borrowed label)
    escape_terminal_text := fun s _ => ok (.Borrowed s) }
  have law : Blake3Contract lib :=
    ⟨hb.hash_with_exact,hb.hasher_new_exact,hb.hasher_update_exact,hb.hasher_update_mt_exact,
      hb.hasher_finalize_exact,hb.hash_as_bytes_exact,hb.hash_eq_exact,hb.cv_as_bytes_exact,
      hb.last_cv_as_bytes_exact,hb.parent_cvs_exact,hb.last_parent_cv_exact,hb.root_hash_exact⟩
  have visible : @Layout.Visible lib p ⟨label,false⟩ :=
    ⟨.Borrowed label,label,.Borrowed label,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨pool,choose⟩ := hh.use_pool_total buf.deref.len
  let io := replies extra
  have read := @positioned io f buf buf 4194304#usize false rfl
  have suffix : @Suffix io m f buf false false extra.val f := by
    refine ⟨_,Input.size extra,rfl,_,rfl⟩
  have progress : @Delivery.Progress io := by
    intro _ c ne _
    have nz : c.len.val ≠ 0 := Nat.ne_of_gt ne
    refine ⟨1#isize,?_,by simp⟩
    change ok (if c.len.val = 0 then 0#isize else 1#isize) = _
    rw [ite_eq_right nz]
  obtain ⟨answer,run,_,_,pay⟩ := @printed lib io law m f buf buf false false pool extra.val f
    read choose suffix fit a len fmt p ⟨label,false⟩ cmd short (fun _ => visible) o hp cap size
  obtain ⟨b,emit,trace,clear,good,_⟩ := pay progress
  exact ⟨lib,answer,b,law,run,emit,trace,clear,good⟩

end B3sumVerify.Input
