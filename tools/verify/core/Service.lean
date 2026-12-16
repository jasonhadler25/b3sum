import Parent

/-! One value model can implement all the service laws simultaneously.
    It does not justify a particular native kernel or pool. -/
open Aeneas Aeneas.Std Result actual_api OneBlock Walk
namespace Serial
open tree.PlatformKernels.Insts

abbrev kernels (m : Machine) := @Blake3_servil_coreTreeKernels m

abbrev reference (p : Arch) : Machine where
  detect := ok p
  take q _ := ok (turn q)
  prefetch _ _ _ := ok ()
  one _ x key f := ok (digest (chunk ⟨words key,f.val.toUInt32⟩ x 0 0))
  compress _ cv b _ _ f := ok (compressed cv b f)
  chunks k := (exampleOps (domain k) (width k.platform)).chunks ()
  parents k := (exampleOps (domain k) (width k.platform)).parents ()
  subtree k := (exampleOps (domain k) (width k.platform)).subtree ()
  children k := (exampleOps (domain k) (width k.platform)).children ()

/-- Only one chunk, with its bytes starting at offset zero. -/
def Single (m : Machine) : Prop := ∀ (k : K) (x : Input), x.val.length ≤ 1024 →
  m.one (selector k.platform) x k.key k.flags = ok (digest (chunk (domain k) x 0 0))

theorem single_call [m : Machine] (k : K) (x : Input) :
    Blake3_servil_coreTreeKernels.chunk_root k x = m.one (selector k.platform) x k.key k.flags := rfl

/-- Successful acquisition can select a *different* platform. -/
def Acquires (m : Machine) : Prop := (∃ p, m.detect = ok p) ∧
  ∀ p big, ∃ token, m.take p big = ok token

/-- Exactly the threshold at which the caller asks for a wide turn. -/
theorem wide_threshold : SME2_SIZED_LEN = ok 16384#usize := by
  obtain ⟨n,prod,len⟩ := Walk.limit 16#usize (by decide)
  rw [SME2_SIZED_LEN,prod.1]
  exact congrArg ok (UScalar.eq_of_val_eq len)
end Serial
