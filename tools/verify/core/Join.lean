import Modes
import Compare
import Schedule
import Contract

/-! Link the actual serial dispatcher to the extracted dependency, retaining
    arbitrary replies for all unrelated calls (including every parallel
    worker). There is no whole-library digest or comparison hypothesis. -/
open Aeneas Aeneas.Std Result b3sum_api
namespace B3sumVerify.Locked

abbrev Mode := blake3_servil_core.Mode
abbrev Hash := blake3_servil_core.Hash

def Fits : Mode → Prop
  | .DeriveKey s => s.toUTF8.size ≤ Usize.max
  | _ => True

/-- A b3sum context is a `String`. The core accepts the same UTF-8
    bytes as a `str` slice. No Unicode or path normalization. -/
def variant : Mode → Result actual_api.Mode
  | .Plain => ok .Plain
  | .Keyed k => ok (.Keyed k)
  | .DeriveKey s => do
    let ctx ← stringToSlice s
    ok (.DeriveKey ctx)

private theorem context_bytes (s : String) (h : s.toUTF8.size ≤ Usize.max) :
    ∃ x, stringToSlice s = ok x ∧ Walk.bytes x.val = s.toUTF8 := by
  have length : (s.toUTF8.data.toList.map u8of).length ≤ Usize.max := by
    rw [List.length_map]; exact h
  refine ⟨.from _ length,?_,?_⟩
  · have fit : (s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)).length ≤ Usize.max := length
    simp only [stringToSlice,fit,↓reduceDIte]; rfl
  · apply ByteArray.ext; apply Array.toList_inj.mp
    rw [Slice.from_val,OneBlock.data]; exact map_byte_u8of _

theorem key_map (mode : Mode) (fits : Fits mode) (x : S U8) :
    ∃ mode', variant mode = ok mode' ∧
      (Blake3.blake3 (Serial.modeDomain mode').key (Serial.modeDomain mode').mode
        (Walk.bytes x.val) 32).data.toList = c2spDigest mode x.val := by
  cases mode with
  | Plain => exact ⟨.Plain,rfl,rfl⟩
  | Keyed k => exact ⟨.Keyed k,rfl,rfl⟩
  | DeriveKey s =>
    obtain ⟨ctx,run,raw⟩ := context_bytes s fits
    refine ⟨.DeriveKey ctx,by rw [variant,run,bind_ok],?_⟩
    simp only [Serial.modeDomain,raw]; rfl

variable [m : actual_api.Machine] [pool : pool_api.Replies]

noncomputable def serial (mode : Mode) (x : S U8) : Result Hash := do
  let selected ← variant mode
  actual_api.convenience.hash_with selected x

/-- Replace precisely four slots. The existing general theorems still
    quantify over independent implementations of all of them. -/
noncomputable abbrev link (other : B3sumRuntime) : B3sumRuntime :=
  { other with
    use_pool_for := pool_api.use_pool_for
    b3_hash_with := serial
    b3_hash_eq := actual_api.Hash.Insts.CoreCmpPartialEqHash.eq
    b3_hash_as_bytes := actual_api.Hash.as_bytes }

noncomputable def run (other : B3sumRuntime) := @hash_slice_32 (link other)

omit pool in
theorem serial_digest (lower : Serial.Lower m) (mode : Mode) (fits : Fits mode) (x : S U8) :
    ∃ d, serial mode x = ok d ∧ d.val.map byte = c2spDigest mode x.val := by
  obtain ⟨v,call,expected⟩ := key_map mode fits x
  obtain ⟨d,got,value⟩ := Serial.hash_with lower v x
  exact ⟨d,by rw [serial,call,bind_ok,got],value.trans expected⟩

/-- The serial route dispatches the *same* mode and complete slice,
    whether or not the lower services work. -/
theorem calls (other : B3sumRuntime) (mode : Mode) (x : S U8)
    (choice : pool_api.use_pool_for x.len = ok false) : run other mode x = serial mode x := by
  have selected : (link other).use_pool_for x.len = ok false := choice
  simp only [run,hash_slice_32,use_pool_for,selected,bind_ok,Bool.false_eq_true,↓reduceIte]
  rfl

theorem digest (other : B3sumRuntime) (lower : Serial.Lower m) (mode : Mode) (fits : Fits mode)
    (x : S U8) (choice : pool_api.use_pool_for x.len = ok false) :
    ∃ d, run other mode x = ok d ∧ d.val.map byte = c2spDigest mode x.val := by
  rw [calls other mode x choice]; exact serial_digest lower mode fits x

/-- At any width, input below 512 KiB needs no pool initialization or
    parallel service. Width one also suffices at *every* slice length. -/
theorem no_pool (other : B3sumRuntime) (lower : Serial.Lower m) (mode : Mode) (fits : Fits mode)
    (x : S U8) (w : Usize) (read : pool.width = ok w) (localOnly : x.val.length < 524288 ∨ w = 1#usize) :
    ∃ d, run other mode x = ok d ∧ d.val.map byte = c2spDigest mode x.val := by
  exact digest other lower mode fits x (Schedule.local_choice _ _ read localOnly)
end B3sumVerify.Locked
