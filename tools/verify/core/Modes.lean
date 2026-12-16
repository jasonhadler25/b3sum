import Serial
import Key

/-! Mode, scratch key writeback and convenience entry points of the
    actual dependency. No assumption on context hashing or key decoding. -/
open Aeneas Aeneas.Std Result actual_api OneBlock Walk
namespace Serial

private theorem iv : words IV = Blake3.IV := by
  apply Vector.toList_inj.mp; rw [words_list,IV]; rfl

/-- Domain separation from C2SP §§1.1, 4.1. Prepared contexts start
    directly at stage two, using the supplied 32 bytes. -/
def modeDomain : Mode → Walk.Domain
  | .Plain => ⟨Blake3.IV,0⟩
  | .Keyed k => ⟨Blake3.wordsLE (bytes k.val) 0 8,Blake3.KEYED_HASH⟩
  | .DeriveKey c => ⟨Blake3.wordsLE
      (Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes c.val) 32) 0 8,Blake3.DERIVE_KEY_MATERIAL⟩
  | .DeriveKeyWith ck => ⟨Blake3.wordsLE (bytes ck.val) 0 8,Blake3.DERIVE_KEY_MATERIAL⟩

variable [m : Machine]

theorem context (lower : Lower m) (c : Str) :
    ∃ ck, throughput.context_key c = ok ck ∧ bytes ck.val =
      Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes c.val) 32 := by
  let s : Slice U8 := c
  have utf8 : core.str.Str.as_bytes c = ok s := rfl
  obtain ⟨h,run,post⟩ := regular lower s IV 32#u8
  refine ⟨h,?_,?_⟩
  · simp only [throughput.context_key,utf8,
      show DERIVE_KEY_CONTEXT = ok 32#u8 by rw [DERIVE_KEY_CONTEXT]; rfl,bind_ok,run,ContextKey.from_bytes]
  · apply ByteArray.ext; apply Array.toList_inj.mp
    rw [data,post,iv]; rfl

theorem domain_ready (lower : Lower m) (mode : Mode) :
    ∃ d, actual_api.domain.Domain.from_mode mode = ok d ∧
      words d.key = (modeDomain mode).key ∧ d.flags.val.toUInt32 = (modeDomain mode).mode := by
  have keyed : KEYED_HASH = ok 16#u8 := by rw [KEYED_HASH]; rfl
  have derive : DERIVE_KEY_MATERIAL = ok 64#u8 := by rw [DERIVE_KEY_MATERIAL]; rfl
  cases mode with
  | Plain => exact ⟨⟨IV,0#u8⟩,rfl,iv,rfl⟩
  | Keyed k =>
    refine ⟨⟨KeyLoad.cv k,16#u8⟩,?_,KeyLoad.layout k,rfl⟩
    simp only [actual_api.domain.Domain.from_mode,KeyLoad.load,keyed,bind_ok]
  | DeriveKey c =>
    obtain ⟨ck,run,spec⟩ := context lower c
    refine ⟨⟨KeyLoad.cv ck,64#u8⟩,?_,?_,rfl⟩
    · simp only [actual_api.domain.Domain.from_mode,run,ContextKey.as_bytes,KeyLoad.load,derive,bind_ok]
    · rw [KeyLoad.layout,spec]; rfl
  | DeriveKeyWith ck =>
    refine ⟨⟨KeyLoad.cv ck,64#u8⟩,?_,KeyLoad.layout ck,rfl⟩
    simp only [actual_api.domain.Domain.from_mode,ContextKey.as_bytes,KeyLoad.load,derive,bind_ok]

/-- The plain branch borrows the IV without writing scratch storage.
    Every other branch writes the key it returns, including derived keys. -/
theorem key (lower : Lower m) (mode : Mode) (room : Option CV) :
    ∃ k f, Mode.key mode room = ok ((k,f),match mode with | .Plain => room | _ => some k) ∧
      words k = (modeDomain mode).key ∧ f.val.toUInt32 = (modeDomain mode).mode := by
  obtain ⟨d,run,k,f⟩ := domain_ready lower mode
  have args : Mode.key_and_flags mode = ok (d.key,d.flags) := by
    simp only [Mode.key_and_flags,run,bind_ok,actual_api.domain.Domain.impl.key,actual_api.domain.Domain.impl.flags]
  cases mode with
  | Plain => exact ⟨IV,0#u8,rfl,iv,rfl⟩
  | _ =>
    refine ⟨d.key,d.flags,?_,k,f⟩
    simp only [Mode.key,args,core.mem.maybe_uninit.MaybeUninit.write,bind_ok,uncurry_apply_pair]

theorem hash_with (lower : Lower m) (mode : Mode) (x : Input) :
    ∃ h, convenience.hash_with mode x = ok h ∧
      h.val.map byte = (Blake3.blake3 (modeDomain mode).key (modeDomain mode).mode (bytes x.val) 32).data.toList := by
  obtain ⟨k,f,start,w,tag⟩ := key lower mode none
  obtain ⟨h,run,post⟩ := cold lower x k f
  refine ⟨h,?_,by rw [post,w,tag]⟩
  simp only [convenience.hash_with,core.mem.maybe_uninit.MaybeUninit.uninit,bind_ok,start,uncurry_apply_pair,run]

theorem hash (lower : Lower m) (x : Input) :
    ∃ h, convenience.hash x = ok h ∧ h.val.map byte = (Blake3.hash (bytes x.val) 32).data.toList := by
  obtain ⟨h,run,post⟩ := cold lower x IV 0#u8
  refine ⟨h,run,?_⟩
  rw [post,iv]; rfl

end Serial
