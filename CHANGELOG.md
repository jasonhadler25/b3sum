# Changelog

All notable changes to `b3sums` (`b3sum` CLI) are documented in this file.

## Unreleased (0.17.0 candidate)

### Features
- **Tier 1 Windows x86-64 support** (`x86_64-pc-windows-msvc` and reproducible container-built `x86_64-pc-windows-gnu.exe` with zero third-party runtime dependencies on Windows and zero non-OS DLL imports):
  - Parallel positioned Win32 `ReadFile` engine (`ReOpenFile` + `FILE_FLAG_SEQUENTIAL_SCAN | FILE_FLAG_OVERLAPPED`, 1 MiB BLAKE3 subtrees via `TreeHasher`, exact `minwinbase.h` `OVERLAPPED` union ABI, `ResetEvent` per op, stop-on-first-error, 1-byte EOF probe, zero `CreateFileMapping` / `ERROR_USER_MAPPED_FILE` locking).
  - Zero-allocation thread-local small-file scratch buffer, direct `WriteFile` binary stdout (`--raw` safe) + `FlushFileBuffers` exit check, redirected `b3sum < file` cursor advancement, `"Is a directory"` error mapping, owned UTF-16 wildcard expansion in `args::push_positional` (lossless on unpaired surrogates, cross-checked 1-to-1 against `std::env::args_os()`), and official-`b3sum`-compatible Windows `--check` manifest interop (`\` → `/` on output, strict CRLF handling, `\` rejected post-unescaping).
- **Upgraded to `blake3-servil 0.20.0`** (`v0.20.0+blake3-fe0acd928abee9e8997d74321e5a7ed944fb6a87e2ded43b677803d089d38ac1`).
- **CI-enforced README chart provenance** (`tools/readme_chart.py --check` + `--self-test`) and refreshed AMD EPYC 9255 1,000-file benchmark chart (`61.78 GB/s`).

### Simplicity, Consistency & Elegance
- Extracted cohesive `src/output.rs` and `src/check.rs` modules from `src/main.rs`, unified `src/args.rs` error handling onto `crate::err::Result`, removed dead Windows `StdinStreamAlias` & duplicate small-read helpers, and added `CHANGELOG.md`, `SECURITY.md`, and `QUALITY.md`.

## 0.16.0 — 2026-12-06
- Split standalone `b3sums` (`b3sum` CLI) repository built on `blake3-servil 0.16.0`, zero-`clap` parser (`src/args.rs`), unified descriptor-identity & file-end state machine (`src/file_end.rs`), Linux `io_uring` + `O_DIRECT` + `RWF_NOWAIT` pipelines, Bao `--outboard` trees, terminal-hazard escaping, and reproducible static Linux release binaries (`x86_64`, `aarch64`).
