import Capped
import Verdict

/-! A cap is not EOF. Check how b3sum promotes the buffered bytes into
    an incremental hash, starts the second reader and accounts for the
    extra bytes. The internals of `update_from_counted` are not assumed
    to be extracted; its exact reply is an explicit argument below. -/
open Aeneas Aeneas.Std Result b3sum_api file_end Checked
namespace B3sumVerify.Input

private theorem room (x : S U8) : x.val.length < 2^64 := usize_lt_2_64 x.len

theorem size (x : S U8) : (UScalar.cast .U64 x.len).val = x.val.length := by
  rw [UScalar.cast_val_eq,UScalarTy.U64_numBits_eq,Nat.mod_eq_of_lt (usize_lt_2_64 _)]
  rfl

private theorem addCount (x : S U8) (n : U64) (h : x.val.length + n.val < 2^64) :
    let first := UScalar.cast .U64 x.len
    ∃ total : U64, (first + n = ok total ∧ U64.wrapping_add first n = total) ∧
      total.val = x.val.length + n.val := by
  intro first
  have len : first.val = x.val.length := size x
  obtain ⟨sum,call,value⟩ := succeeds (UScalar.add_spec (x := first) (y := n)
    (by rw [len,UScalar.max,UScalarTy.U64_numBits_eq]; omega))
  exact ⟨sum,⟨call,wrapAdd first n sum value⟩,by rwa [len] at value⟩

/-- Digest, exact count and the bit describing the selected reader.
    `cursor_moved` does not assert what an OS cursor actually did. -/
def Correct (mode : Mode) (input : List U8) (sequential : Bool) (answer : HashRead) : Prop :=
  answer.hash.val.map byte = c2spDigest mode input ∧
  answer.bytes_hashed.val = input.length ∧ answer.cursor_moved = sequential

variable [rt : B3sumRuntime] [files : FileCalls]

/-- The only presumed observation of the tail reader. On the positioned
    path the `PreadReader` must be fed the same descriptor and **exactly**
    the prefix length. The sequential path takes the file itself. -/
def More (f : File) (seq : Bool) (offset : U64) (start : Hasher)
    (reply : Reply U64) (final : Hasher) (after : File) : Prop :=
  if seq then files.counted std.fs.File.Insts.AllocIoReadRead start f = ok (reply,final,after)
  else after = f ∧ ∃ next,
    files.counted file_end.PreadReader.Insts.AllocIoReadRead start ⟨⟨f.fd⟩,offset⟩ = ok (reply,final,next)

/-- At EOF, hash the buffer directly and leave the file token alone. -/
theorem memory (hb : Blake3Contract rt) (mode : Mode) (f : File) (x : S U8) (seq pool : Bool)
    (choose : rt.use_pool_for x.len = ok pool) :
    ∃ a, finish_capped mode f x true seq = ok (.Ok a,f) ∧ Correct mode x.val seq a := by
  obtain ⟨v,call,digest⟩ := hash_on_choice hb mode x pool choose
  refine ⟨⟨v,UScalar.cast .U64 x.len,seq⟩,?_,digest,size x,rfl⟩
  simp only [finish_capped,↓reduceIte,call,bind_ok,Std.lift]

/-- On an error while reading more bytes, neither a finalization nor a
    digest of the buffered prefix is substituted for the actual error.
    This needs no BLAKE3 or host correctness contract. -/
theorem more_error (mode : Mode) (f : File) (x : S U8) (seq : Bool)
    (first fed final : Hasher) (e : Err) (after : File)
    (start : rt.b3_hasher_new mode none = ok first) (updateOk : update first x = ok fed)
    (read : More f seq (UScalar.cast .U64 x.len) fed (.Err e) final after) :
    finish_capped mode f x false seq = ok (.Err e,after) := by
  simp only [finish_capped,Bool.false_eq_true,↓reduceIte,finish_hash_streaming_from_prefix,
    blake3_servil.wrappers.Hasher.new,start,updateOk,bind_ok,update_from_counted]
  cases seq with
  | true =>
    simp only [More,↓reduceIte] at read
    simp only [↓reduceIte,Mut0R.Insts.AllocIoReadRead,Mut0R.Insts.AllocIoReadRead.read,
      read,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_ok]
  | false =>
    obtain ⟨rfl,_,call⟩ := (show _ ∧ _ from read)
    simp only [Bool.false_eq_true,↓reduceIte,Mut0T.Insts.StdOsFdOwnedAsFd.as_fd,
      std.fs.File.Insts.StdOsFdOwnedAsFd.as_fd,Std.lift,PreadReader.new,
      Mut0R.Insts.AllocIoReadRead,Mut0R.Insts.AllocIoReadRead.read,
      call,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_ok]

/-- Return the hash of `buffer ++ tail` and the sum in mathematical
    integers in both Cargo profiles. The tail update must preserve mode,
    append exactly those bytes and report their number, and the cumulative
    length must be in BLAKE3's domain. -/
theorem promoted (hb : Blake3Contract rt) (mode : Mode) (f : File) (x : S U8)
    (seq pool : Bool) (choose : rt.use_pool_for x.len = ok pool)
    (tail : List U8) (n : U64) (after : File) (count : n.val = tail.length)
    (fit : x.val.length + tail.length < 2^64)
    (read : More f seq (UScalar.cast .U64 x.len) ⟨mode,x.val⟩ (.Ok n) ⟨mode,x.val ++ tail⟩ after) :
    ∃ a, finish_capped mode f x false seq = ok (.Ok a,after) ∧ Correct mode (x.val ++ tail) seq a := by
  have feed : update ⟨mode,[]⟩ x = ok ⟨mode,x.val⟩ :=
    update_on_choice hb _ _ (by simpa only [List.length_nil,Nat.zero_add] using room x) pool choose
  obtain ⟨v,final,digest⟩ := hb.hasher_finalize_exact ⟨mode,x.val ++ tail⟩
    (by simpa only [List.length_append] using fit)
  obtain ⟨total,sum,bytes⟩ := addCount x n (by rwa [count])
  refine ⟨⟨v,total,seq⟩,?_,digest,by simpa only [List.length_append,count] using bytes,rfl⟩
  simp only [finish_capped,Bool.false_eq_true,↓reduceIte,finish_hash_streaming_from_prefix,
    blake3_servil.wrappers.Hasher.new,hb.hasher_new_exact,feed,bind_ok,update_from_counted]
  cases seq with
  | true =>
    simp only [More,↓reduceIte] at read
    simp only [↓reduceIte,Mut0R.Insts.AllocIoReadRead,Mut0R.Insts.AllocIoReadRead.read,
      read,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
      blake3_servil.wrappers.Hasher.finalize,final,sum,Std.lift]
  | false =>
    obtain ⟨rfl,_,call⟩ := (show _ ∧ _ from read)
    simp only [Bool.false_eq_true,↓reduceIte,Mut0T.Insts.StdOsFdOwnedAsFd.as_fd,
      std.fs.File.Insts.StdOsFdOwnedAsFd.as_fd,Std.lift,PreadReader.new,
      Mut0R.Insts.AllocIoReadRead,Mut0R.Insts.AllocIoReadRead.read,
      call,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
      blake3_servil.wrappers.Hasher.finalize,final,sum]

end B3sumVerify.Input
