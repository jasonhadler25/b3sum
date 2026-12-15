module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

/-! External types for `b3sum` Lean 4 verification (`B3sum.TypesExternal`).
    All external `blake3-servil` functions remain abstract in `B3sumRuntime`;
    these definitions supply only the value carriers for types imported across
    the `b3sum` -> `blake3-servil` / `std` crate boundary. -/

/-- Model of `std::io::Error` (abstract error code tag). -/
structure core.io.error.Error where
  code : Nat
  deriving DecidableEq, Repr

/-- Model of `core::num::niche_types::NonZeroUsizeInner`. -/
abbrev core.num.niche_types.NonZeroUsizeInner := Unit

/-- Model of `core::num::NonZero<T>`. -/
structure core.num.nonzero.NonZero (T : Type _) (_Inner : Type _) where
  val : T

/-- Descriptor identity and an uninterpreted file token. Not a model of
    kernel offsets, aliasing or storage. -/
structure std.fs.File where
  fd : I32
  tag : Nat

structure std.os.fd.owned.BorrowedFd where
  value : I32

/-- Model of `std::path::PathBuf`, `std::path::Path`, and `std::ffi::OsStr`. -/
abbrev std.path.PathBuf := String
abbrev std.path.Path := String
abbrev std.ffi.os_str.OsStr := Slice U8

/-- Model of `blake3_servil_core::Hash`: exact 32-byte digest array. -/
abbrev blake3_servil_core.Hash := Std.Array U8 32#usize

/-- Model of `blake3_servil_core::Mode`: the three C2SP BLAKE3 modes. -/
inductive blake3_servil_core.Mode where
  | Plain : blake3_servil_core.Mode
  | Keyed : Std.Array U8 32#usize → blake3_servil_core.Mode
  | DeriveKey : String → blake3_servil_core.Mode

/-- Value carrier for `blake3_servil::wrappers::Hasher` (mode + accumulated input bytes). -/
structure blake3_servil.wrappers.Hasher where
  mode : blake3_servil_core.Mode
  data : List U8

/-- Value carrier for `blake3_servil::wrappers::OutputReader` (mode + input + current XOF offset). -/
structure blake3_servil.wrappers.OutputReader where
  mode : blake3_servil_core.Mode
  data : List U8
  pos : Nat

/-- Value carrier for `blake3_servil_core::throughput::Cv` (32-byte CV + coordinate). -/
structure blake3_servil_core.throughput.Cv where
  value : Std.Array U8 32#usize
  place : U64
  deriving DecidableEq

/-- Value carrier for `blake3_servil_core::throughput::LastCv` (right-edge CV + range). -/
structure blake3_servil_core.throughput.LastCv where
  value : Std.Array U8 32#usize
  first_chunk : U64
  len : U64
  deriving DecidableEq

/-- Value carrier for `blake3_servil_core::throughput::TreeHasher` (key words + mode flags). -/
structure blake3_servil_core.throughput.TreeHasher where
  key : Std.Array U32 8#usize
  flags : U8
  on_this_core : Bool
