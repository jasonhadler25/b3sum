# b3sum Rust-to-C2SP Lean 4 Verification (`tools/verify/`)

Source-level formal verification of unmodified `b3sum` Rust code against the
definitive C2SP `Blake3.lean` specification (`spec/Blake3.lean`, SHA-256
`ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65`), using
Charon (`0.1.341`), Aeneas (`nightly-2026.12.12-b89ab1e`), and Lean `4.36.0`
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) with independent `leanchecker`
certificate replay on both `dev` and `release` Cargo profiles.

## One-command reproduction

```sh
python3 tools/verify/run.py              # extract, prove 50 claims on dev + release, replay with leanchecker
python3 tools/verify/run.py --controls   # also run all 25 planted semantic Rust fault controls
python3 tools/verify/test_verify.py      # unit/completeness/pinning tests
```

## Verified scope (50 public theorems, 30 unmodified `b3sum` roots)

| Module | `b3sum` Rust functions | Key theorems |
| --- | --- | --- |
| `Contract.lean` | `Blake3Contract` / `HostContract` boundary | `runtime_consistent` (constructive witness that boundary contracts are jointly consistent) |
| `Dispatch.lean` | `Args::{is_standard_32, check, output_format, len, seek, quiet}`, `hash_slice_32`, `update` | `args_{is_standard_32,check,output_format,len,seek,quiet}_exact`, `hash_slice_32_c2sp`, `update_c2sp`, `streaming_update_split_c2sp` (exact C2SP `Blake3` digest in `Hash`, `Keyed`, and `DeriveKey` modes across every serial/multithreaded `use_pool_for` split) |
| `Output.lean` | `output::is_terminal_hazard`, `OutBuf::{wrote_any, is_line_flushed, is_poisoned, finish_line, write_bytes, flush}`, `output::write_hash_text` | `is_terminal_hazard_exact` (C0/DEL/C1/Unicode-bidi), `ascii_printable_safe`, `outbuf_poisoned_refuses_{flush,write}`, `outbuf_flush_{ok,err_poisons}`, **all 4 `OutBuf::write_bytes` paths** (`buffered`, `flush_and_buffer`, `flush_err_poisons`, `oversized_direct_{ok,err_poisons}`), `write_hash_text_c2sp` |
| `Check.lean` | `check::{hex_half_byte, is_stdin_role, ParsedCheckLine::display_str, emit_checked_result}` | `hex_half_byte_exact` (exact lowercase `[0-9a-f]` decoder), `check_is_stdin_role_exact`, `parsed_check_line_display_{escaped,plain}`, `emit_checked_result_{match_quiet,match_verbose,mismatch,err_never_accepts}`, **`end_to_end_hash_and_check_c2sp`** (`--check` accepts `Ok true` iff `expected` equals the exact C2SP `Blake3` digest of `input`) |
| `Order.lean` | `OrderedCollector::{new, insert_and_drain, finish}`, `args::is_option_like`, `win_glob::{is_ws, fold_ascii_u16}` | `ordered_collector_drain_ordered`, `ordered_collector_insert_and_drain_exact`, `ordered_collector_stops_on_false`, `ordered_collector_finish_{ok,incomplete_panics}`, `args_is_option_like_exact` (`"-"` stays stdin), `win_glob_is_ws_exact`, `win_glob_fold_ascii_u16_{exact,idempotent}` (overflow-free & surrogate-preserving) |
| `Outboard.lean` | `args::reject_duplicate`, `outboard::{value, node, finish_tree}` | `args_reject_duplicate_exact`, `outboard_value_{whole,last}`, `bao_preorder_length` (`64 * (N - 1)` bytes), **`outboard_node_eq_bao_preorder`** (exact pre-order Bao-tree emission with right-edge pass-through skipping), **`outboard_finish_tree_exact`** (end-to-end bottom-up layer reduction + top-down Bao pre-order serialization + C2SP `Blake3.output` root digest for every `whole_groups >= 1`), `outboard_finish_tree_single_pair` |

## Explicit boundary & TCB

- **`Blake3Contract`** abstracts `blake3-servil` / `blake3-servil-core` calls (`hash_with`, `Hasher::{new, update, finalize}`, `update_multithreaded`, `Hash::{as_bytes, eq}`, `Cv::as_bytes`, `LastCv::as_bytes`, `TreeHasher::{parent_cvs, last_parent_cv, root_hash}`) to their exact C2SP `Blake3.lean` behavior; those lower-level functions are verified against the identical C2SP `Blake3.lean` specification (`ef233d05…`) in [`servil-software-factory/BLAKE3`](https://github.com/servil-software-factory/BLAKE3).
- **`HostContract`** abstracts OS I/O, thread-pool heuristics, and formatting (`use_pool_for`, `OutBuf::check_poison`, `write_all_stdout`, `escape_terminal_text`, `encode_hex_stack`, `alloc::fmt::format`).
- **Soundness:** Zero `sorry`, zero custom axioms (every claim depends strictly on `{propext, Classical.choice, Quot.sound}`), `-DwarningAsError=true`, audited `dev` vs `release` `profile_delta` (exact 30 wrapping arithmetic sites, 0 `massert`), and independent `leanchecker --from-export` replay.
- **Outside source-level scope (modulo):** Cargo/build system, `rustc`, LLVM, Rust stdlib, OS syscalls, and hardware.
