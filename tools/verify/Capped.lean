import Contract

/-! Positioned vs sequential input. `read_capped_with` is the boundary
    to file reads; the choice of whether to retry is *not* assumed.
    In particular it tests the buffer returned by that call, not the
    empty/nonempty status on entry. -/
open Aeneas Aeneas.Std Result b3sum_api file_end Checked
namespace B3sumVerify.Input

abbrev File := std.fs.File
abbrev Buffer := alloc.vec.Vec U8
abbrev Err := core.io.error.Error
abbrev Reply (T : Type) := core.result.Result T Err
abbrev Mode := blake3_servil_core.Mode
abbrev Hasher := blake3_servil.wrappers.Hasher
abbrev Digest := blake3_servil_core.Hash

theorem limit : SMALL_MEM_CAP = ok 4194304#usize := by
  unfold SMALL_MEM_CAP
  obtain ⟨n,call,v,_⟩ := succeeds (UScalar.ShiftLeft_IScalar_spec 4#usize 20#i32 _
    (by decide) (by rw [UScalarTy.Usize_numBits_eq]; rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide) rfl)
  rw [call]
  apply congrArg ok; apply UScalar.eq_of_val_eq
  rw [v,lit,lit,UScalar.size,UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem os_code (code : Option I32) (espipe : I32) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqI32 code (some espipe) =
      ok (decide (code = some espipe)) := by
  cases code <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    liftFun2,core.cmp.impls.PartialEqI32.eq]

variable [files : FileCalls]

theorem positioned (f : File) (buf endBuf : Buffer) (cap : Usize) (eof : Bool)
    (read : files.capped f.fd .Positioned buf cap = ok (.Ok eof,endBuf)) :
    pread_rest_capped f buf cap = ok (.Ok (eof,false),f,endBuf) := by
  simp only [pread_rest_capped,std.fs.File.Insts.StdOsFdRawAsRawFd.as_raw_fd,
    read_capped_with,read,bind_ok,uncurry_apply_pair]

def markSequential : Reply Bool → Reply (Bool × Bool)
  | .Ok eof => .Ok (eof,true)
  | .Err err => .Err err

/-- Only ESPIPE *and* no accumulated bytes can trigger a sequential
    fallback. Otherwise the exact error and updated buffer survive. -/
theorem fallback (f : File) (buf endBuf : Buffer) (cap : Usize) (e : Err)
    (read : files.capped f.fd .Positioned buf cap = ok (.Err e,endBuf)) :
    pread_rest_capped f buf cap =
      if files.raw e = some files.espipe ∧ endBuf.val = [] then (do
        let (ans,b) ← files.capped f.fd .Sequential endBuf cap
        ok (markSequential ans,f,b))
      else ok (.Err e,f,endBuf) := by
  have tags : libc.unix.bsd.apple.ESPIPE = ok files.espipe ∧
      libc.unix.linux_like.linux_l4re_shared.ESPIPE = ok files.espipe := ⟨rfl,rfl⟩
  simp only [pread_rest_capped,std.fs.File.Insts.StdOsFdRawAsRawFd.as_raw_fd,read_capped_with,
    read,bind_ok,uncurry_apply_pair,core.io.error.Error.raw_os_error,tags,os_code,
    decide_eq_true_eq,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,List.length_eq_zero_iff]
  by_cases tag : files.raw e = some files.espipe
  · by_cases empty : endBuf.val = []
    · simp only [tag,empty,and_self,↓reduceIte,read_sequential_capped,
        std.fs.File.Insts.StdOsFdRawAsRawFd.as_raw_fd,read_capped_with,bind_ok,Std.bind_assoc]
      congr 1; funext pair; obtain ⟨ans,b⟩ := pair
      cases ans <;> simp [markSequential,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · simp only [tag,empty,↓reduceIte,and_false]
  · simp only [tag,↓reduceIte,false_and]

/-- An error *after* obtaining any bytes, even ESPIPE, is not retried. -/
theorem partial_error (f : File) (buf endBuf : Buffer) (cap : Usize) (e : Err)
    (read : files.capped f.fd .Positioned buf cap = ok (.Err e,endBuf)) (nonempty : endBuf.val ≠ []) :
    pread_rest_capped f buf cap = ok (.Err e,f,endBuf) := by
  rw [fallback _ _ _ _ _ read,ite_eq_right (fun h => nonempty h.2)]

variable [rt : B3sumRuntime]

theorem read_error (mode : Mode) (f : File) (buf endBuf : Buffer) (e : Err)
    (read : pread_rest_capped f buf 4194304#usize = ok (.Err e,f,endBuf)) :
    finish_positioned_hash mode f buf = ok (.Err e,f,endBuf) := by
  simp only [finish_positioned_hash,limit,read,bind_ok,uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from,bind_tc_ok]

/-- After the 4 MiB probe, forward the entire returned buffer and
    both status bits to the finishing code. -/
theorem after_read (mode : Mode) (f : File) (buf endBuf : Buffer) (eof seq : Bool)
    (read : pread_rest_capped f buf 4194304#usize = ok (.Ok (eof,seq),f,endBuf))
    (ans : Reply HashRead) (file : File)
    (done : finish_capped mode f endBuf.deref eof seq = ok (ans,file)) :
    finish_positioned_hash mode f buf = ok (ans,file,endBuf) := by
  simp only [finish_positioned_hash,limit,read,bind_ok,uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch,done]

end B3sumVerify.Input
