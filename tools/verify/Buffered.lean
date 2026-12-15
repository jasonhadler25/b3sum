import Emission
import Output

/-! Composition with a concrete callback: the extracted `OutBuf::write_bytes`
    itself. This is a Lean instantiation of the generic loop. It is not an
    extraction of the capturing closure in `write_raw_output` or a claim
    that buffered data has reached the OS. -/
open Aeneas Aeneas.Std Result b3sum_api
namespace B3sumVerify

variable [rt : B3sumRuntime]

def bufferSink : Emit output.OutBuf where
  FnOnceInst := ⟨fun o x => Std.bind (output.OutBuf.write_bytes o x) fun p => ok p.1⟩
  call_mut := output.OutBuf.write_bytes

private theorem buffer_trace (hh : HostContract rt) (o : output.OutBuf) (live : o.poisoned = false)
    (xs : List (S U8)) (space : o.buf.val.length + (xs.flatMap (fun x => x.val.map byte)).length ≤ 32768) :
    ∃ last, Sent bufferSink o xs last ∧ last.poisoned = false ∧ last.wrote_any = o.wrote_any ∧
      last.buf.val.map byte = o.buf.val.map byte ++ xs.flatMap (fun x => x.val.map byte) := by
  induction xs generalizing o with
  | nil => exact ⟨o,.nil o,live,rfl,by simp⟩
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map] at space
    obtain ⟨next,ok,buf,hp,_,written⟩ := outbuf_write_bytes_buffered hh o live x (by omega)
    obtain ⟨last,sent,good,same,bytes⟩ := ih next hp (by rw [buf,List.length_append]; omega)
    exact ⟨last,.cons ok sent,good,same.trans written,by rw [bytes,buf,List.map_append,
      List.append_assoc,List.flatMap_cons]⟩

/-- For requests that fit, a 4096-byte raw callback loop leaves exactly the
    requested digest window in the buffer, after all pre-existing bytes. -/
theorem emit_buffered_c2sp (hc : ReaderContract rt) (hh : HostContract rt)
    (o : output.OutBuf) (live : o.poisoned = false) (r : Reader) (len : U64)
    (space : o.buf.val.length + len.val ≤ 32768)
    (msg : r.data.length < 2^64) (room : r.pos + len.val < 2^64) :
    output.for_each_output_block 4096#usize bufferSink r len o = ok (.Ok ()) ∧
    ∃ last, Sent bufferSink o (chunks 4096#usize r len.val) last ∧
      last.poisoned = false ∧ last.wrote_any = o.wrote_any ∧
      last.buf.val.map byte = o.buf.val.map byte ++ (xof r.mode r.data (r.pos + len.val)).drop r.pos := by
  have pos : 0 < 4096#usize.val := by decide
  have flat := chunks_flatten 4096#usize pos r len.val
  obtain ⟨last,trace,good,written,bytes⟩ := buffer_trace hh o live (chunks 4096#usize r len.val)
    (by rw [flat,window_length]; exact space)
  rw [flat] at bytes
  exact ⟨(emit_blocks_c2sp hc bufferSink o 4096#usize pos r len msg room).1.mpr ⟨last,trace⟩,
    last,trace,good,written,bytes⟩

/-- A poisoned sink refuses even the first nonempty block; the loop
    reports the I/O error instead of producing a success result. -/
theorem emit_poisoned (hc : ReaderContract rt) (hh : HostContract rt)
    (o : output.OutBuf) (bad : o.poisoned = true) (r : Reader) (len : U64)
    (msg : r.data.length < 2^64) (room : r.pos + len.val < 2^64) (positive : 0 < len.val) :
    ∃ error, output.for_each_output_block 4096#usize bufferSink r len o = ok (.Err (.Io error)) := by
  have pos : 0 < 4096#usize.val := by decide
  let x := piece r (min len.val 4096#usize.val) (by
    have bound := (4096#usize).hBounds; rw [Usize.max,Usize.numBits]; omega)
  obtain ⟨err,failed⟩ := outbuf_poisoned_refuses_write hh o bad x
  let k := min len.val 4096#usize.val
  let rest := chunks 4096#usize (advance r k) (len.val - k)
  refine ⟨err,emit_blocks_error hc bufferSink o 4096#usize pos r len msg room [] x rest o o err ?_ (.nil o) failed⟩
  rw [chunks, ite_eq_left (And.intro positive pos)]
  rfl

end B3sumVerify
