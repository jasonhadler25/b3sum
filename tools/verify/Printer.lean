import Output

/-! The actual `print_hash_output` and its capturing closure. No success
    hypothesis on stdout, and no path hypothesis for unnamed output.
    The standard (non-XOF) route is for length ≤ 32 and seek zero. -/
open Aeneas Aeneas.Std Result b3sum_api Checked
namespace B3sumVerify.Layout

variable [files : FileCalls]

def endOf : args.OutputFormat → Step
  | .Raw => done
  | .Text _ => finish

/-- If all requests fit, they merely append, keeping the current flags
    through the very last byte. `k` can still flush or fail afterwards. -/
theorem buffered (xs : List (S U8)) (k : Step) (o : Buf) (hp : o.poisoned = false)
    (space : o.buf.val.length + (flatten xs).length ≤ 32768) :
    ∃ p, put xs k o = k p ∧ p.buf.val.map byte = o.buf.val.map byte ++ flatten xs ∧
      p.poisoned = false ∧ p.flush_each_line = o.flush_each_line ∧ p.wrote_any = o.wrote_any := by
  induction xs generalizing o with
  | nil => exact ⟨o,rfl,by simp [flatten],hp,rfl,rfl⟩
  | cons x xs ih =>
    have value : flatten (x :: xs) = x.val.map byte ++ flatten xs := rfl
    rw [value,List.length_append,List.length_map] at space
    obtain ⟨b,run,buf,good,flag,wrote⟩ := outbuf_write_bytes_buffered o hp x (by omega)
    obtain ⟨p,next,layout,ok,keep,same⟩ := ih b good (by rw [buf,List.length_append]; omega)
    refine ⟨p,?_,?_,ok,keep.trans flag,same.trans wrote⟩
    · simp only [put,thenIO,run,bind_ok,next]
    · rw [layout,buf,List.map_append,value,List.append_assoc]

variable [rt : B3sumRuntime]

/-- The actual captured operands are the supplied hash and arguments;
    both the result (including errors) and the buffer are passed on. -/
theorem captured (h : blake3_servil_core.Hash) (a : Args) :
    output.print_hash_output.closure.Insts.CoreOpsFunctionFnOnceTupleMut5OutBufResultTupleError.call_once
      (h,a) = output.write_hash_text h a := by
  funext o
  unfold output.print_hash_output.closure.Insts.CoreOpsFunctionFnOnceTupleMut5OutBufResultTupleError.call_once
  rfl

/-- Exact writes and first-error behavior via the actual `OutBuf` calls,
    not a promise that they succeed. The digest is raw or passed through
    the actual callback, hex loop, and chosen line formatter. -/
theorem print (access : ∀ x, rt.b3_hash_as_bytes x = ok x) (h : blake3_servil_core.Hash)
    (a : Args) (len seek : U64) (fmt : args.OutputFormat) (p : std.path.Path) (v : Name)
    (cmd : a.command = .Hash len seek fmt) (short : len.val ≤ 32)
    (shown : named fmt → Visible p v) :
    ∃ xs, flatten xs = record fmt v ((h.val.map byte).take len.val) ∧
      output.print_hash_output h p a = put xs (endOf fmt) := by
  obtain ⟨n,s,convert,_,range,view,_⟩ := digest_range h len short
  have size := (args_len_exact a).1 _ _ _ cmd
  have choose := (args_output_format_exact a).1 _ _ _ cmd
  cases fmt with
  | Raw =>
    refine ⟨[s],?_,?_⟩
    · simp [flatten,record,view,List.map_take]
    · funext o
      simp only [output.print_hash_output,size,convert,choose,core.result.Result.expect,
        blake3_servil_core.Hash.as_bytes,access,range,bind_ok,put,endOf,thenIO]
      apply congrArg (Std.bind _); funext ⟨z,b⟩
      cases z <;> simp [core.result.Result.map_err,P.Insts.CoreOpsFunctionFnOnceTupleTU.call_once,
        err.Error.Insts.CoreConvertFromError.from,Std.bind_tc_eq,done]
  | Text t =>
    obtain ⟨hex,value,_,body⟩ := hex_request access h a len seek _ cmd short
    refine ⟨before t v ++ hex :: following t v,layout _ _ _ _ value,?_⟩
    funext o
    simp only [output.print_hash_output,size,convert,choose,core.result.Result.expect,bind_ok]
    refine (formatted
      output.print_hash_output.closure.Insts.CoreOpsFunctionFnOnceTupleMut5OutBufResultTupleError
      (h,a) p t v shown o).trans ?_
    change put (before t v) (thenDigest
      (output.print_hash_output.closure.Insts.CoreOpsFunctionFnOnceTupleMut5OutBufResultTupleError.call_once (h,a))
      (put (following t v) finish)) o = _
    erw [captured,body,plug]; rfl

/-- Composing the extracted choice, hash and printer. `xs` describes
    calls into `write_bytes`, not a claim about the file system or OS. -/
theorem hash_record (hb : Blake3Contract rt) (mode : blake3_servil_core.Mode) (input : S U8)
    (pool : Bool) (choice : rt.use_pool_for input.len = ok pool)
    (a : Args) (len : U64) (fmt : args.OutputFormat) (p : std.path.Path) (v : Name)
    (cmd : a.command = .Hash len 0#u64 fmt) (short : len.val ≤ 32)
    (shown : named fmt → Visible p v) :
    Args.is_standard_32 a = ok true ∧
    ∃ h xs, hash_slice_32 mode input = ok h ∧
      flatten xs = record fmt v ((c2spDigest mode input.val).take len.val) ∧
      output.print_hash_output h p a = put xs (endOf fmt) := by
  obtain ⟨h,run,digest⟩ := hash_on_choice hb mode input pool choice
  obtain ⟨xs,layout,route⟩ := print hb.hash_as_bytes_exact h a len _ fmt p v cmd short shown
  refine ⟨?_,h,xs,run,by rwa [digest] at layout,route⟩
  simp [args_is_standard_32_exact,cmd,short]

/-- For a buffered run with room, printing leaves *exactly* the record
    queued after all earlier bytes, without relying on any write reply. -/
theorem queued (hb : Blake3Contract rt) (mode : blake3_servil_core.Mode) (input : S U8)
    (pool : Bool) (choice : rt.use_pool_for input.len = ok pool)
    (a : Args) (len : U64) (fmt : args.OutputFormat) (p : std.path.Path) (v : Name)
    (cmd : a.command = .Hash len 0#u64 fmt) (short : len.val ≤ 32)
    (shown : named fmt → Visible p v) (o : Buf) (hp : o.poisoned = false) (off : o.flush_each_line = false)
    (space : o.buf.val.length + (record fmt v ((c2spDigest mode input.val).take len.val)).length ≤ 32768) :
    ∃ h b, hash_slice_32 mode input = ok h ∧ output.print_hash_output h p a o = ok (.Ok (),b) ∧
      b.buf.val.map byte = o.buf.val.map byte ++ record fmt v ((c2spDigest mode input.val).take len.val) ∧
      b.poisoned = false ∧ b.flush_each_line = false ∧ b.wrote_any = o.wrote_any := by
  obtain ⟨_,h,xs,run,layout,route⟩ := hash_record hb mode input pool choice a len fmt p v cmd short shown
  obtain ⟨b,eq,buf,good,flag,same⟩ := buffered xs (endOf fmt) o hp (by rwa [layout])
  refine ⟨h,b,run,?_,by rwa [layout] at buf,good,flag.trans off,same⟩
  rw [route,eq]; cases fmt <;> simp [endOf,finish,thenIO,done,output.OutBuf.finish_line,flag,off]

end B3sumVerify.Layout
