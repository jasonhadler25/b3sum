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

## One-command reproduction

```sh
python3 tools/verify/run.py                       # 70 claims, both profiles, leanchecker
python3 tools/verify/run.py --jobs 3 --controls   # also check 32 planted Rust faults
python3 tools/verify/test_verify.py               # fast completeness and pinning tests
```

Use `--out-dir NEW_PATH` outside the checkout to retain `check/summary.json`,
the two `check/{dev,release}/proof.ndjson` exports, logs and
`controls/controls_summary.json`. By default temporary outputs are removed;
completed controls are discarded before starting more work. The runner
checks the target and profile flags in Charon's output, verifies local source
bytes, and builds the actual generated functions with a runtime parameter
and two reversible qualifications where `output` shadows the module name.
A control must change translated functions, compile all prerequisites and
reach exit 1 with a proof diagnostic at the designated Lean module. No
credit for lints alone, compiler/extractor failures, timeouts or crashes.

## Verified scope (70 claims, 31 unmodified `b3sum` roots)

| Module | `b3sum` Rust functions | Key theorems |
| --- | --- | --- |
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
- **Soundness:** Zero `sorry`, zero custom axioms (every claim depends strictly on `{propext, Classical.choice, Quot.sound}`), `-DwarningAsError=true`, audited `dev` vs `release` `profile_delta` (31 wrapping arithmetic sites in release, 0 `massert`; compare operands and operators after accounting for repeated temporaries), and independent `leanchecker --from-export` replay.
- **Outside source-level scope (modulo):** Cargo/build system, `rustc`, LLVM, Rust stdlib, OS syscalls, and hardware.
