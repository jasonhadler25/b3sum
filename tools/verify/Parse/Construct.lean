import Api.Funs
import Parse.FlowCheck
import Parse.Funs

/-! Do not assume the byte count or the effect of `hash_bytes.into()`.
    These are the locked crate's own definitions in the same profile. -/
open Aeneas Aeneas.Std Result parse_api
namespace B3sumVerify.Parse

theorem output_length : blake3_servil_core.OUT_LEN = ok 32#usize := by
  unfold blake3_servil_core.OUT_LEN actual_api.OUT_LEN
  rfl

theorem constructed (h : Std.Array U8 32#usize) : core.convert.IntoFrom.into
    blake3_servil_core.Hash.Insts.CoreConvertFromArrayU832 h = ok h := by
  simp only [core.convert.IntoFrom.into,blake3_servil_core.Hash.Insts.CoreConvertFromArrayU832.from,
    actual_api.Hash.Insts.CoreConvertFromArrayU832.from,actual_api.Hash.from_bytes]
end B3sumVerify.Parse
