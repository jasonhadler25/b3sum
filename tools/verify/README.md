# b3sum Rust-to-C2SP Lean 4 Verification (`tools/verify/`)

Source-level formal verification of unmodified `b3sum` Rust code against the
definitive C2SP `Blake3.lean` specification (`spec/Blake3.lean`, SHA-256
`ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65`), using
Charon (`0.1.341`), Aeneas (`nightly-2026.12.12-b89ab1e`), and Lean `4.36.0`
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) with independent `leanchecker`
certificate replay on both `dev` and `release` Cargo profiles.

## What a returned verdict means

At `check::emit_checked_result`, **a file hashing error cannot become an
`Ok(true)` verdict**. On a digest, any returned Boolean is exactly the
comparator's reply. This holds even for non-quiet checks, escaped filenames,
full or poisoned buffers and failed writes. A reporting error, panic or
divergence is *not* a returned Boolean. The result does not promise that
stdout worked or that the CLI always produces a verdict.

[Verdict.lean](Verdict.lean) composes this with `hash_slice_32`: under the
BLAKE3 contract, `true` means the expected digest equals the C2SP digest of
the actual input slice, and `false` means they differ. This needs no
`HostContract`. It does not prove path resolution, complete file reads,
checkfile parsing, the final process exit code, or authenticity of a manifest.

[Window.lean](Window.lean) and [Emission.lean](Emission.lean) prove that the
generic XOF output loop, given a valid reader and positive capacity, calls
its emitter on consecutive C2SP bytes starting at the requested offset. A
partial block excludes the previous buffer suffix. A callback error after
any successful prefix is returned unchanged as an I/O error. The 4096-byte
buffered example uses the extracted `OutBuf::write_bytes` as an explicit
callback, **not** an extraction of the `write_raw_output` capture or a proof
that the OS received those bytes.

## When is the input complete?

- **`fill`**: a returned EOF requires a nonempty read that actually returned
  `Ok(0)`. A full buffer is not EOF. Neither is a pause for the next packet:
  if the original capacity can hold the configured minimum, every read
  requests at least that many bytes. With a smaller buffer there is no such
  guarantee. `Interrupted` retries; other errors propagate. No assertion that
  the OS chose a safe minimum, or that the reader told the truth about EOF.
- [Packet.lean](Packet.lean) checks the three read sites and slice loans.
  [ReadTrace.lean](ReadTrace.lean), [Fill.lean](Fill.lean) and
  [ReadBack.lean](ReadBack.lean) give an **iff** between a return and a
  finite history of the actual reader. The reported bytes are precisely the
  concatenation of successful prefixes in order. The reader may inspect or
  change the unused suffix, even on `Interrupted`, EOF and errors. It must
  return normally at the reader boundary (including `io::Error`), preserve
  the offered extent, report at most that many bytes and preserve its live
  state invariant. We do not assume a fixed trace or error schedule. Infinite
  interruptions need not terminate.
- **`finish_positioned_hash`**: [Capped.lean](Capped.lean) proves the
  positioned read falls back to sequential input only for `ESPIPE` with
  **no bytes in the returned buffer**. A read error after accumulating bytes
  cannot become an accepted prefix in the explicit reporting composition.
  [Promote.lean](Promote.lean) and [FileResult.lean](FileResult.lean) check
  the 4 MiB cap, EOF vs promotion, the prefix update, the positioned reader's
  starting offset, exact byte total and cursor-mode bit. With a correct
  counted tail update and the library contract, the digest covers the whole
  returned buffer **followed by** those tail bytes. A failed tail read is
  returned, not replaced by the digest of the buffer.
- **Additionally on Linux**: [LinuxRead.lean](LinuxRead.lean) and
  [LinuxEof.lean](LinuxEof.lean) check `cached_then_plain` and the small
  sequential caller. The probe starts with the extracted `RWF_NOWAIT = 8`.
  A zero on that probe continues in waiting mode at the same position; it
  cannot establish EOF. Under fitting read counts, every returned `Eof`
  has a finite path to a zero-flags, zero-count read before capacity. Real
  waiting errors other than `Interrupted` and `ESPIPE` do not become cache
  misses. The negative-reply step quantifies over any one error; the pure
  loop model holds the last-error observation fixed, not a varying OS errno.

These are separate source proofs. The bridge through the thread-local
`update_from_counted` loop and channels is **not** extracted. We check the
input boundary and the reporting composition, not the full file-to-CLI path.

## One-command reproduction

```sh
python3 tools/verify/run.py                       # both profiles, leanchecker
python3 tools/verify/run.py --jobs 3 --controls   # include the target's Rust fault controls
python3 tools/verify/test_verify.py               # fast completeness and pinning tests
```

The default is the host target: **96 claims and 42 planted Rust faults**
for macOS, **104 claims and 46 planted Rust faults** for Linux (CI includes
all Linux claims). For cross-checks with a provisioned Rust std target, use
`--target x86_64-unknown-linux-gnu`, for example. On cross-target builds
Charon passes `-Zno-link` to rustc for this binary crate: we check the
source, not a linked executable.

Use `--out-dir NEW_PATH` outside the checkout to retain `check/summary.json`,
the two `check/{dev,release}/proof.ndjson` exports, logs and
`controls/controls_summary.json`. Add `--compact` to `--out-dir NEW_PATH
--controls` to retain certificates and each rejection log without keeping
every control build. Without `--out-dir` the results are temporary. The runner
checks the target and profile flags in Charon's output, verifies local source
bytes, and builds the actual generated functions with two service parameters
and two reversible qualifications where `output` shadows the module name.
A control must change translated functions, compile all prerequisites and
reach exit 1 with a proof diagnostic at the designated Lean module. For
input controls we also check the disputed terms in that failed goal. No
credit for lints alone, mixed unrelated errors, compiler/extractor failures,
timeouts or crashes.

## Verified scope (33 unmodified `b3sum` roots, 35 on Linux)

| Module | `b3sum` Rust functions | Key theorems |
| --- | --- | --- |
| `Packet.lean`, `ReadTrace.lean`, `Fill.lean`, `ReadBack.lean` | `fill` | `Packet.safe`, `exact_reads`, `eof_observed`, `error_observed`, `retry_eof`, `packet_tail` |
| `Capped.lean`, `Promote.lean`, `FileResult.lean` | `file_end::finish_positioned_hash` and helpers | `Input.fallback`, `more_error`, `promoted`, `finish`, `partial_never_matches`, `reported`, `possible` |
| `LinuxRead.lean`, `LinuxEof.lean` | `file_end::{cached_then_plain, hash_small_sequential}` | `Cache.negative`, `blocking_error`, `wait_after_probe`, `positive`, `eof`, `Input.small` |
| `Contract.lean` | `Blake3Contract` / `HostContract` boundary | `runtime_consistent` (constructive witness that boundary contracts are jointly consistent) |
| `Dispatch.lean` | `Args::{is_standard_32, check, output_format, len, seek, quiet}`, `hash_slice_32`, `update` | `args_{is_standard_32,check,output_format,len,seek,quiet}_exact`, `hash_slice_32_c2sp`, `update_c2sp`, `streaming_update_split_c2sp` (exact C2SP `Blake3` digest in `Hash`, `Keyed`, and `DeriveKey` modes across every serial/multithreaded `use_pool_for` split) |
| `Output.lean` | `output::is_terminal_hazard`, `OutBuf::{wrote_any, is_line_flushed, is_poisoned, finish_line, write_bytes, flush}`, `output::write_hash_text` | `is_terminal_hazard_exact` (C0/DEL/C1/Unicode-bidi), `ascii_printable_safe`, `outbuf_poisoned_refuses_{flush,write}`, `outbuf_flush_{ok,err_poisons}`, **all 4 `OutBuf::write_bytes` paths** (`buffered`, `flush_and_buffer`, `flush_err_poisons`, `oversized_direct_{ok,err_poisons}`), `write_hash_text_c2sp` |
| `Check.lean` | `check::{hex_half_byte, is_stdin_role, ParsedCheckLine::display_str, emit_checked_result}` | `hex_half_byte_exact` (exact lowercase `[0-9a-f]` decoder), `check_is_stdin_role_exact`, `parsed_check_line_display_{escaped,plain}`, `emit_checked_result_{match_quiet,match_verbose,mismatch,err_never_accepts}`, **`end_to_end_hash_and_check_c2sp`** (`--check` accepts `Ok true` iff `expected` equals the exact C2SP `Blake3` digest of `input`) |
| `Verdict.lean` | `check::emit_checked_result`, `hash_slice_32` | `report_verdict`, `report_error_never_true`, `report_true_iff`, `quiet_accept_exact`, `hash_report_c2sp`; no assumptions on successful formatting/writes or buffer state |
| `Window.lean`, `Emission.lean`, `Buffered.lean` | `output::for_each_output_block`, `OutBuf::write_bytes` | `reader_consistent`, `xof_prefix`, `window_split`, `chunks_flatten`, `emit_zero`, `emit_blocks_c2sp`, `emit_blocks_error`, `emit_buffered_c2sp`, `emit_poisoned` |
| `Order.lean` | `OrderedCollector::{new, insert_and_drain, finish}`, `args::is_option_like`, `win_glob::{is_ws, fold_ascii_u16}` | `ordered_collector_drain_ordered`, `ordered_collector_insert_and_drain_exact`, `ordered_collector_stops_on_false`, `ordered_collector_finish_{ok,incomplete_panics}`, `args_is_option_like_exact` (`"-"` stays stdin), `win_glob_is_ws_exact`, `win_glob_fold_ascii_u16_{exact,idempotent}` (overflow-free & surrogate-preserving) |
| `Outboard.lean` | `args::reject_duplicate`, `outboard::{value, node, finish_tree}` | `args_reject_duplicate_exact`, `outboard_value_{whole,last}`, `bao_preorder_length` (`64 * (N - 1)` bytes), **`outboard_node_eq_bao_preorder`** (exact pre-order Bao-tree emission with right-edge pass-through skipping), **`outboard_finish_tree_exact`** (end-to-end bottom-up layer reduction + top-down Bao pre-order serialization + C2SP `Blake3.output` root digest for every `whole_groups >= 1`), `outboard_finish_tree_single_pair` |

## Explicit boundary & TCB

- **`Blake3Contract`** abstracts `blake3-servil` / `blake3-servil-core` hash, hasher, equality and tree operations. A live hasher needs cumulative input length below 2⁶⁴, including both parts of a split update. No identity assumption on the mutable borrow return: applying it to the updated state must yield the specified state.
- **`ReaderContract`** specifies `OutputReader::fill` for the three modeled modes (`Plain`, `Keyed`, `DeriveKey`), with message length and `position + requested length` below 2⁶⁴. The [BLAKE3 repository](https://github.com/servil-software-factory/BLAKE3) checks related library paths against the same C2SP specification; this suite does not mechanically link that proof to a particular binary or native kernel.
- **`HostContract`** supplies thread-pool choices, poisoning checks, hex encoding and total formatting/escaping where required. Some positive I/O theorems also require explicit responses from `write_all_stdout`. The stronger verdict theorems do not. `is_terminal_hazard` proves the predicate, not the entire escaping implementation.
- **`FileCalls`** supplies the packet minimum, OS error observations, file reads, `read_capped_with`, `pread_at` and `update_from_counted`. The instantiated `&mut File` and `&mut PreadReader` calls return `(reply, hasher, reader)`, unlike the generic by-value template. The checker verifies both call shapes; the adapter models both writebacks. The `Read` dictionary for `&mut R` delegates to `R`. No proof of allocation, descriptor identity, actual OS cursor movement, file stability, which paths the CLI selects or correctness of any I/O service. `Input.report` explicitly hands the returned hash or converted error to `emit_checked_result`.
- **Soundness:** Zero `sorry`, zero custom axioms (every claim depends strictly on `{propext, Classical.choice, Quot.sound}`), `-DwarningAsError=true`, audited `dev` vs `release` `profile_delta` (37 wrapping arithmetic sites in release, 39 on Linux, 0 `massert`; compare operands and operators after accounting for repeated temporaries), and independent `leanchecker --from-export` replay.
- **Outside source-level scope (modulo):** Cargo/build system, `rustc`, LLVM, Rust stdlib, OS syscalls, and hardware.
