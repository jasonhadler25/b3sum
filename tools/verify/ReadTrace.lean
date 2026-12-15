import Packet

/-! An account of `Read::read` calls, independent of the `fill` loop.
    Track the entire unused suffix through every call so even a reader
    that inspects or overwrites it (including on error) is covered. -/
open Aeneas Aeneas.Std Result b3sum_api Checked
namespace B3sumVerify.Packet

inductive Stop where
  | pause
  | eof
  | error (e : Err)

def Stop.answer (n : Usize) : Stop → IORes (Usize × Bool)
  | .pause => .Ok (n,false)
  | .eof => .Ok (n,true)
  | .error e => .Err e

variable {R : Type}

/-- The ordinary `Read` count bound, writeback extent and a live next
    state. No commitment to a future stream or to where interruptions or
    errors may occur. No requirement on empty or too-small requests. -/
def Honors (d : Read R) (live : R → Prop) (low : Nat) : Prop :=
  ∀ r, live r → ∀ s : S U8, Room low s.val.length →
    ∃ z r' w, d.read r s = ok (z,r',w) ∧ live r' ∧ w.val.length = s.val.length ∧
      ∀ n, z = .Ok n → n.val ≤ s.val.length

variable [files : FileCalls]

/-- `Reads d low r space r' data tail stop` records only actual calls
    of `d` on the supplied state and offered bytes. A positive reply
    contributes exactly the bytes written in the reported prefix. -/
inductive Reads (d : Read R) (low : Nat) :
    R → List U8 → R → List U8 → List U8 → Stop → Prop where
  | pause {r space} (h : ¬ Room low space.length) : Reads d low r space r [] space .pause
  | eof {r r' s w} (room : Room low s.val.length) (len : w.val.length = s.val.length)
      (call : d.read r s = ok (.Ok 0#usize,r',w)) : Reads d low r s.val r' [] w.val .eof
  | error {r r' s w e} (room : Room low s.val.length) (len : w.val.length = s.val.length)
      (call : d.read r s = ok (.Err e,r',w)) (no : files.kind e ≠ .Interrupted) :
      Reads d low r s.val r' [] w.val (.error e)
  | retry {r r' s w e t data tail stop} (room : Room low s.val.length) (len : w.val.length = s.val.length)
      (call : d.read r s = ok (.Err e,r',w)) (yes : files.kind e = .Interrupted)
      (more : Reads d low r' w.val t data tail stop) : Reads d low r s.val t data tail stop
  | bytes {r r' s w n t data tail stop} (room : Room low s.val.length) (len : w.val.length = s.val.length)
      (call : d.read r s = ok (.Ok n,r',w)) (pos : 0 < n.val) (fit : n.val ≤ s.val.length)
      (more : Reads d low r' (w.val.drop n.val) t data tail stop) :
      Reads d low r s.val t (w.val.take n.val ++ data) tail stop

/-- A successful EOF or a fatal error needs a *last* reader call on a
    nonempty buffer with enough room. A capacity stop cannot be EOF. -/
def terminal (d : Read R) (low : Nat) (t : R) (tail : List U8) : Stop → Prop
  | .pause => ¬ Room low tail.length
  | .eof => Room low tail.length ∧ ∃ r s w, d.read r s = ok (.Ok 0#usize,t,w) ∧
      s.val.length = tail.length ∧ w.val = tail
  | .error e => files.kind e ≠ .Interrupted ∧ Room low tail.length ∧
      ∃ r s w, d.read r s = ok (.Err e,t,w) ∧ s.val.length = tail.length ∧ w.val = tail

theorem Reads.account {d : Read R} {low : Nat} {r space t data tail stop}
    (history : Reads d low r space t data tail stop) :
    data.length + tail.length = space.length ∧ terminal d low t tail stop := by
  induction history with
  | pause no => exact ⟨Nat.zero_add _,no⟩
  | eof room len call =>
    exact ⟨by simp [len],len.symm ▸ room,_,_,_,call,len.symm,rfl⟩
  | error room len call no =>
    exact ⟨by simp [len],no,len.symm ▸ room,_,_,_,call,len.symm,rfl⟩
  | retry _ len _ _ _ ih => exact ⟨ih.1.trans len,ih.2⟩
  | bytes _ len _ _ fit _ ih =>
    have h := ih.1
    rw [List.length_drop] at h
    refine ⟨?_,ih.2⟩
    rw [List.length_append,List.length_take]; omega

/-- Loop invariant, relative to the already filled prefix. -/
def Post (d : Read R) (low : Nat) (r : R) (b : S U8) (k : Usize) (out : Reply R) : Prop :=
  ∃ (data tail : List U8) (stop : Stop) (count : Usize),
    Reads d low r (b.val.drop k.val) out.2.1 data tail stop ∧
    out.2.2.val = b.val.take k.val ++ data ++ tail ∧
    count.val = k.val + data.length ∧ out.1 = stop.answer count

end B3sumVerify.Packet
