import Contract

/-! Independent byte layout, plus the order and error behavior of the
    generic `FnOnce` line formatter. The name is the result of the supplied
    display/escaping services, *not* necessarily the original path bytes. -/
open Aeneas Aeneas.Std Result b3sum_api
namespace B3sumVerify.Layout

structure Name where
  text : Str
  escaped : Bool

def Name.bytes (v : Name) : S U8 := v.text

def named : args.OutputFormat → Prop
  | .Raw | .Text .DigestOnly => False
  | .Text .Bsd | .Text .Gnu => True

def ascii (s : String) := s.toUTF8.data.toList

/-- Bytes to print for a selected digest prefix. Raw has no LF; only
    named text records can have the leading escape marker. -/
def record (fmt : args.OutputFormat) (v : Name) (digest : List UInt8) : List UInt8 :=
  let marker := if v.escaped then ascii "\\" else []
  let pathBytes := v.text.val.map byte
  match fmt with
  | .Raw => digest
  | .Text .DigestOnly => encodeHex digest ++ ascii "\n"
  | .Text .Gnu => marker ++ encodeHex digest ++ ascii "  " ++ pathBytes ++ ascii "\n"
  | .Text .Bsd => marker ++ ascii "BLAKE3 (" ++ pathBytes ++ ascii ") = " ++ encodeHex digest ++ ascii "\n"

abbrev Text := alloc.borrow.Cow Str String

def view : Text → Result Str
  | .Borrowed x => ok x
  | .Owned s => stringToSlice s

/-- One lossy conversion and one escape request *with* backslash
    escaping. A borrowed reply preserves the original lossy display. -/
def Visible [rt : B3sumRuntime] (p : std.path.Path) (v : Name) : Prop :=
  ∃ original raw reply, rt.path_display p = ok original ∧ view original = ok raw ∧
    rt.escape_terminal_text raw true = ok reply ∧
    match reply with
    | .Borrowed _ => v.escaped = false ∧ v.text = raw
    | .Owned s => v.escaped = true ∧ stringToSlice s = ok v.text

private theorem deref (c : Text) :
    alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref Str.Insts.AllocBorrowToOwnedString c = view c := by
  cases c <;> rfl

theorem filepath [rt : B3sumRuntime] (p : std.path.Path) (v : Name) (shown : Visible p v) :
    ∃ t, output.filepath_to_string p = ok ⟨t,v.escaped⟩ ∧ view t = ok v.text := by
  obtain ⟨original,raw,reply,display,bytes,escaped,picked⟩ := shown
  simp only [output.filepath_to_string,std.path.Path.to_string_lossy,output.escape_terminal_text,
    display,deref,bytes,escaped,bind_ok]
  cases reply with
  | Borrowed _ => exact ⟨original,by rw [picked.1],by rw [picked.2,bytes]⟩
  | Owned s => exact ⟨.Owned s,by rw [picked.1],picked.2⟩

abbrev Buf := output.OutBuf
abbrev Reply := core.result.Result Unit err.Error
abbrev Step := Buf → Result (Reply × Buf)
abbrev Digest (T : Type) := BorrowOnce T Buf Reply

def done : Step := fun o => ok (.Ok (),o)

def thenDigest (f k : Step) : Step := fun o => Std.bind (f o) fun (r,p) =>
  match r with
  | .Ok _ => k p
  | .Err e => ok (.Err e,p)

def thenIO (x : Result (core.result.Result Unit core.io.error.Error × Buf)) (k : Step) :=
  Std.bind x fun (r,p) => match r with
    | .Ok _ => k p
    | .Err e => ok (.Err (.Io e),p)

/-- A sequence of byte-slice requests with a continuation. On the first
    failure, keep the returned buffer and propagate that error instead. -/
def put [FileCalls] : List (S U8) → Step → Step
  | [], k => k
  | s :: ss, k => fun o => thenIO (output.OutBuf.write_bytes o s) (put ss k)

def finish [FileCalls] : Step := fun o => thenIO (output.OutBuf.finish_line o) done

/-- Requests before and after the unique digest position. -/
def before (fmt : args.TextFormat) (v : Name) : List (S U8) :=
  let mark := if v.escaped then [(Std.Array.make 1#usize [92#u8]).to_slice] else []
  match fmt with
  | .DigestOnly => []
  | .Gnu => mark
  | .Bsd => mark ++ [(Std.Array.make 8#usize [66#u8,76#u8,65#u8,75#u8,69#u8,51#u8,32#u8,40#u8]).to_slice,
      v.bytes,(Std.Array.make 4#usize [41#u8,32#u8,61#u8,32#u8]).to_slice]

def following (fmt : args.TextFormat) (v : Name) : List (S U8) :=
  let lf := (Std.Array.make 1#usize [10#u8]).to_slice
  match fmt with
  | .Gnu => [(Std.Array.make 2#usize [32#u8,32#u8]).to_slice,v.bytes,lf]
  | .DigestOnly | .Bsd => [lf]

def flatten (parts : List (S U8)) := parts.flatMap fun x => x.val.map byte

theorem layout (fmt : args.TextFormat) (v : Name) (digest : List UInt8) (hex : S U8)
    (exactHex : hex.val.map byte = encodeHex digest) :
    flatten (before fmt v ++ hex :: following fmt v) = record (.Text fmt) v digest := by
  cases fmt <;> cases flag : v.escaped <;>
    simp only [flatten,before,following,record,flag,Bool.false_eq_true,↓reduceIte,List.cons_append,
      List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
      exactHex,Std.Array.val_to_slice] <;> rfl

private theorem digestTest (fmt : args.TextFormat) :
    args.TextFormat.Insts.CoreCmpPartialEqTextFormat.eq fmt .DigestOnly =
      ok (match fmt with | .DigestOnly => true | _ => false) := by
  cases fmt <;> simp [args.TextFormat.Insts.CoreCmpPartialEqTextFormat.eq,args.TextFormat.read_discriminant]

private theorem bsdTest (fmt : args.TextFormat) :
    args.TextFormat.Insts.CoreCmpPartialEqTextFormat.eq fmt .Bsd =
      ok (match fmt with | .Bsd => true | _ => false) := by
  cases fmt <;> simp [args.TextFormat.Insts.CoreCmpPartialEqTextFormat.eq,args.TextFormat.read_discriminant]

variable [files : FileCalls]

/-- Chaining a one-chunk digest never loses its error or its writeback. -/
theorem plug (xs : List (S U8)) (s : S U8) (ys : List (S U8)) (k : Step) :
    put xs (thenDigest (put [s] done) (put ys k)) = put (xs ++ s :: ys) k := by
  induction xs with
  | nil =>
    funext o
    simp only [put,List.nil_append,thenDigest,thenIO,Std.bind_assoc]
    apply congrArg (Std.bind _); funext ⟨z,p⟩
    cases z <;> simp only [done,bind_ok]
  | cons x xs ih => rw [List.cons_append,put,ih]; rfl

set_option maxHeartbeats 1000000 in
/-- The actual generic formatter makes the exact requests in order,
    including the LF and finish call. No success premise on the supplied
    digest writer or `OutBuf`. Digest-only needs no display services. -/
theorem formatted [rt : B3sumRuntime] {T : Type} (d : Digest T) (x : T)
    (p : std.path.Path) (fmt : args.TextFormat) (v : Name)
    (visible : named (.Text fmt) → Visible p v) (o : Buf) :
    output.write_formatted_line d p fmt o x =
      put (before fmt v) (thenDigest (d.call_once x) (put (following fmt v) finish)) o := by
  cases fmt
  case' DigestOnly =>
    simp only [output.write_formatted_line,digestTest,bind_ok,↓reduceIte,before,following,put,
      thenDigest,thenIO,finish,Std.lift]
  case' Gnu | Bsd =>
    obtain ⟨t,path,display⟩ := filepath p v (visible trivial)
    have bytes : core.str.Str.as_bytes v.text = ok v.bytes := rfl
    cases flag : v.escaped <;>
      simp only [output.write_formatted_line,digestTest,bsdTest,bind_ok,↓reduceIte,Bool.false_eq_true,
        path,deref,display,bytes,before,following,flag,List.cons_append,List.nil_append,
        put,thenDigest,thenIO,finish,Std.lift]
  all_goals
    repeat'
      apply congrArg (Std.bind _)
      funext ⟨z,b⟩
      cases z <;> simp only [uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,err.Error.Insts.CoreConvertFromError.from,
        Std.bind_tc_eq,bind_ok,done]

end B3sumVerify.Layout
