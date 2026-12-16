import Promote

/-! The byte-level postcondition of a capped file operation. `finish`
    uses the extracted positioned-file entry point. `reported` is an
    explicit composition with `emit_checked_result`, not an extraction
    of path selection, the batch dispatcher, or the exit code. -/
open Aeneas Aeneas.Std Result b3sum_api file_end
namespace B3sumVerify.Input

variable [rt : B3sumRuntime] [files : FileCalls]

omit rt in
/-- The `Read` adapter retains its borrowed descriptor and returns the
    count/error, offset and bytes exactly as supplied by `pread_at`. -/
theorem pread (r : PreadReader) (buf out : S U8) (z : Reply Usize) (offset : U64)
    (call : files.pread r.fd r.offset buf = ok (z,offset,out)) :
    PreadReader.Insts.AllocIoReadRead.read r buf = ok (z,⟨r.fd,offset⟩,out) := by
  simp only [PreadReader.Insts.AllocIoReadRead.read,pread_at,call,bind_ok,uncurry_apply_pair]

/-- EOF means there is no more input to hash. Without EOF we need the
    reply of the counted streaming service (not a final digest). -/
def Suffix (m : Mode) (f : File) (buf : Buffer) (eof seq : Bool) (more : List U8) (after : File) : Prop :=
  if eof then more = [] ∧ after = f else
    ∃ n : U64, n.val = more.length ∧
      More f seq (UScalar.cast .U64 buf.deref.len) ⟨m,buf.deref.val⟩ (.Ok n) ⟨m,buf.deref.val ++ more⟩ after

/-- Both EOF and capped promotion; no assumption about the length in
    metadata, the output buffer, formatting, or a particular pool choice. -/
theorem finish (hb : Blake3Contract rt) (m : Mode) (f : File) (buf endBuf : Buffer)
    (eof seq pool : Bool) (more : List U8) (after : File)
    (read : pread_rest_capped f buf 4194304#usize = ok (.Ok (eof,seq),f,endBuf))
    (choose : rt.use_pool_for endBuf.deref.len = ok pool)
    (suffix : Suffix m f endBuf eof seq more after)
    (fit : endBuf.deref.val.length + more.length < 2^64) :
    ∃ a, finish_positioned_hash m f buf = ok (.Ok a,after,endBuf) ∧
      Correct m (endBuf.deref.val ++ more) seq a := by
  cases eof with
  | true =>
    have ends : more = [] ∧ after = f := suffix
    rw [ends.1,ends.2,List.append_nil]
    obtain ⟨a,done,c⟩ := memory hb m f endBuf.deref seq pool choose
    exact ⟨a,after_read m f buf endBuf true seq read _ _ done,c⟩
  | false =>
    simp only [Suffix,Bool.false_eq_true,↓reduceIte] at suffix
    obtain ⟨n,count,rest⟩ := suffix
    obtain ⟨a,done,c⟩ := promoted hb m f endBuf.deref seq pool choose more n after count fit rest
    exact ⟨a,after_read m f buf endBuf false seq read _ _ done,c⟩

/-- Pass the returned digest, or the converted I/O error, to the actual
    reporting function. This helper does not select or open a path. -/
noncomputable def report (m : Mode) (f : File) (buf : Buffer) (display : Str)
    (expected : Digest) (args : Args) (out : output.OutBuf) := do
  let (res,_,_) ← finish_positioned_hash m f buf
  match res with
  | .Ok a => check.emit_checked_result display expected (.Ok a.hash) args out
  | .Err e => do
    let reason ← err.Error.Insts.CoreConvertFromError.from e
    check.emit_checked_result display expected (.Err reason) args out

/-- An error after a positioned read accumulated any bytes cannot turn
    into an accepted prefix, even with an unreliable reporting backend. -/
theorem partial_never_matches (m : Mode) (f : File) (buf endBuf : Buffer) (e : Err)
    (read : files.capped f.fd .Positioned buf 4194304#usize = ok (.Err e,endBuf))
    (someBytes : endBuf.val ≠ []) (display : Str) (expected : Digest) (args : Args)
    (out last : output.OutBuf) :
    report m f buf display expected args out ≠ ok (.Ok true,last) := by
  have failed := read_error m f buf endBuf e (partial_error _ _ _ _ _ read someBytes)
  simp only [report,failed,bind_tc_ok,err.Error.Insts.CoreConvertFromError.from]
  exact report_error_never_true _ _ _ _ _ _

/-- For this composition a returned `true` checks *all* the bytes,
    including the counted suffix, and `false` is exactly a mismatch. -/
theorem reported (hb : Blake3Contract rt) (m : Mode) (f : File) (buf endBuf : Buffer)
    (eof seq pool : Bool) (more : List U8) (after : File)
    (read : pread_rest_capped f buf 4194304#usize = ok (.Ok (eof,seq),f,endBuf))
    (choose : rt.use_pool_for endBuf.deref.len = ok pool)
    (suffix : Suffix m f endBuf eof seq more after)
    (fit : endBuf.deref.val.length + more.length < 2^64)
    (display : Str) (expected : Digest) (args : Args) (out last : output.OutBuf) (b : Bool)
    (ret : report m f buf display expected args out = ok (.Ok b,last)) :
    b = true ↔ expected.val.map byte = c2spDigest m (endBuf.deref.val ++ more) := by
  obtain ⟨a,done,c⟩ := finish hb m f buf endBuf eof seq pool more after read choose suffix fit
  simp only [report,done,bind_tc_ok] at ret
  rw [report_true_iff expected (hb.hash_eq_exact expected) display (.Ok a.hash) args out last b ret,
    core.result.Result.Ok.injEq,← c.1]
  constructor
  · intro eq; rw [eq]
  · intro eq
    apply Std.Array.ext
    exact (List.map_injective_iff.mpr fun (x y : U8) hxy => by
      have := congrArg u8of hxy; simpa only [u8of_byte] using this) eq.symm

/-- A consistency witness for the positioned success premises. This is
    not a `read(2)` or scheduler implementation. It supplies just the
    returned prefix, counted bytes and incremental state; the hash and
    metadata still have to be computed by the extracted functions. On
    stdout report one byte at a time for every nonempty offer. -/
@[instance_reducible] def replies (extra : S U8) : FileCalls where
  minimum := 4096#usize
  kind _ := .Other
  raw _ := none
  espipe := 29#i32
  last := ⟨0⟩
  makeError _ _ := ⟨1⟩
  write _ _ n := ok (if n.val = 0 then 0#isize else 1#isize)
  read _ _ := fail .panic
  pread _ _ _ := fail .panic
  capped _ _ buf _ := ok (.Ok false,buf)
  counted _ h r := ok (.Ok (UScalar.cast .U64 extra.len),⟨h.mode,h.data ++ extra.val⟩,r)

omit rt files in
theorem possible (m : Mode) (f : File) (buf : Buffer) (extra : S U8)
    (fit : buf.deref.val.length + extra.val.length < 2^64) :
    ∃ (lib : B3sumRuntime) (io : FileCalls) (a : HashRead), Blake3Contract lib ∧
      @finish_positioned_hash lib io m f buf = ok (.Ok a,f,buf) ∧
      Correct m (buf.deref.val ++ extra.val) false a := by
  obtain ⟨lib,hb,hh⟩ := runtime_consistent
  obtain ⟨pool,h⟩ := hh.use_pool_total buf.deref.len
  let io := replies extra
  have read := @positioned io f buf buf 4194304#usize false rfl
  have suffix : @Suffix io m f buf false false extra.val f := by
    refine ⟨_,size extra,rfl,_,rfl⟩
  obtain ⟨a,ok,c⟩ := @finish lib io hb m f buf buf false false pool extra.val f read h suffix fit
  exact ⟨lib,io,a,hb,ok,c⟩

end B3sumVerify.Input
