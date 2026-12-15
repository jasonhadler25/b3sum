# Quality & Assurance (`b3sums`)

`b3sums` follows the [Servil Software Factory Manual](https://github.com/servil-software-factory/.github/tree/main/manual) practices for Pre-1.0 Candidates on the path to Official `1.0` status:

## Mechanical Gates (run on every PR and push)
1. **Multi-platform CI (`.github/workflows/ci.yml`):**
   - `x86_64-unknown-linux-gnu` (`ubuntu-24.04`)
   - `aarch64-unknown-linux-gnu` (`ubuntu-24.04-arm`)
   - `aarch64-apple-darwin` (`macos-15`)
   - `x86_64-pc-windows-msvc` (`windows-latest`)
   - Enforces `cargo fmt --all -- --check`, `cargo clippy --locked --bins -- -D warnings`, `cargo nextest run --locked --release`, clean-`$HOME` real-user CLI smoke tests (`tools/smoke_user_env.py`), and `cargo package --locked`.
2. **Planted-fault protection suite (`tools/b3sum_controls.py`):**
   - Stages an isolated temporary copy outside the working tree, applies 20 targeted semantic faults one by one, and proves the exact named regression test fails without each protection (`20/20`).
3. **Unsafe & compiler correctness checks (`Cargo.toml`, `tools/unsafe_reasons.py`):**
   - `Cargo.toml` denies `unsafe_op_in_unsafe_fn`, `unused_must_use`, `unreachable_patterns`, and `clippy::correctness` (with `clippy::all = "allow"` so high-false-positive style/cast lints do not churn CI).
   - Every shipped `unsafe` block and `unsafe impl` carries a proximal `Sound:` invariant comment verified by `tools/unsafe_reasons.py` (`0` undocumented blocks).
4. **Supply-chain policy (`tools/dependency_policy.py`):**
   - Hash-verified `cargo-deny` (advisories, bans, licenses, sources) + `cargo-vet` (`agent-safe-to-deploy`) + planted-fault controls.
   - Zero third-party runtime dependencies on Windows; single `libc` dependency on Unix; zero `clap`/`anyhow`/`memmap2`/`tempfile`/`wild` bloat.
5. **Reproducible release artifacts (`tools/b3sum-release-container.sh`, `tools/release_artifacts.py`, `.github/workflows/release-artifacts.yml`):**
   - Hash-pinned Ubuntu 26.04 container (`tools/b3sum-release.toolchain`, `apt-snapshot`, `SOURCE_DATE_EPOCH=0`, `--remap-path-prefix`) builds static Linux `x86_64`/`aarch64` ELF binaries and `x86_64-pc-windows-gnu.exe` (0 non-OS DLLs), verified byte-for-byte across independent builders and checked against commit history and `.crate` contents by `tools/release_artifacts.py` (`68/68` unit tests in `tools/test_release_artifacts.py`).
6. **Chart provenance (`tools/readme_chart.py`):**
   - Enforces that `docs/images/b3sum-epyc-1000-files.svg` matches its measured JSON and pinned `blake3-servil` version in `Cargo.toml`.
7. **[Lean source verification](tools/verify/README.md)** (`python3 tools/verify/run.py --controls`):
   - Checks 96 claims on macOS or 104 claims on Linux against fresh dev and release extractions and replays both certificates with `leanchecker`. A file error cannot turn into a positive `emit_checked_result` verdict, even without a stdout contract. `fill` checks packet room, actual EOF and the reported bytes. The positioned path checks fallback, streaming promotion and exact counts. On Linux, a zero with `RWF_NOWAIT` is **not** EOF. Digest and XOF bytes are specified against C2SP under explicit library and input contracts.
   - Separately requires 42 planted Rust faults on macOS and 46 planted Rust faults on Linux to fail at their intended proofs. Mixed unrelated errors, compiler/extractor failures, timeouts or lints alone do not count. These checks cover selected Rust paths, not all argument parsing, file access, OS behavior or the binary.
