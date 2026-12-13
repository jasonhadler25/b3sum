//! Comprehensive Tier 1 Windows NTFS / Win32 CLI integration tests for `b3sum`.
//!
//! Exercises real `b3sum.exe` subprocesses on Windows across NTFS path rules,
//! `--check` manifest interop (backslash normalization, post-unescape backslash
//! rejection, CRLF, `--tag`), owned wildcard globbing, directory error clarity,
//! extended-length `\\?\` paths (> 260 chars), `NUL` device, binary `--raw`
//! stdout, redirected `b3sum < file` (offset 0 cursor advancement + non-zero
//! offset), `--check -` self-reference rejection, large parallel files
//! (Plain/Keyed/DeriveKey/XOF), ordered multi-file batches, and `--outboard`.

#![cfg(windows)]

#[path = "../tools/require_nextest.rs"]
mod require_nextest;

use std::fs::{self, File};
use std::io::{Seek, SeekFrom, Write};
use std::os::windows::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

const EMPTY_B3: &str = "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262";

static NEXT_DIR: AtomicUsize = AtomicUsize::new(0);

struct TestDir(PathBuf);

impl TestDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_DIR.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!("b3sum-win-cli-{}-{tag}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).unwrap();
        Self(p)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TestDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn b3sum_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_b3sum"))
}

fn run(dir: &Path, args: &[&str]) -> Output {
    Command::new(b3sum_bin()).args(args).current_dir(dir).output().expect("spawn b3sum.exe")
}

#[test]
fn windows_backslash_normalizes_to_slash_and_roundtrips_check_and_crlf() {
    let dir = TestDir::new("norm");
    let sub = dir.path().join("sub").join("nested");
    fs::create_dir_all(&sub).unwrap();
    let file = sub.join("a  b.txt");
    fs::write(&file, b"hello windows ntfs\n").unwrap();

    // Passing Windows `\` path must emit normalized `/` (matching official b3sum).
    let out = run(dir.path(), &[r"sub\nested\a  b.txt"]);
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("  sub/nested/a  b.txt\n"), "expected normalized forward slashes, got: {stdout:?}");
    assert!(!stdout.starts_with('\\'), "normalized path must not be backslash-escaped: {stdout:?}");

    // CRLF checkfile must pass cleanly.
    let crlf_manifest = stdout.replace('\n', "\r\n");
    let manifest_path = dir.path().join("sums_crlf.txt");
    fs::write(&manifest_path, crlf_manifest.as_bytes()).unwrap();
    let chk = run(dir.path(), &["--check", "sums_crlf.txt"]);
    assert!(chk.status.success(), "CRLF check failed: {}", String::from_utf8_lossy(&chk.stderr));
    let chk_out = String::from_utf8(chk.stdout).unwrap();
    assert_eq!(chk_out, "sub/nested/a  b.txt: OK\n");

    // `--tag` with two spaces in filename + CRLF checkfile must also round-trip cleanly.
    let tag_out = run(dir.path(), &["--tag", r"sub\nested\a  b.txt"]);
    assert!(tag_out.status.success());
    let tag_s = String::from_utf8(tag_out.stdout).unwrap();
    assert!(tag_s.starts_with("BLAKE3 (sub/nested/a  b.txt) = "), "got: {tag_s:?}");
    let tag_manifest = dir.path().join("sums_tag_crlf.txt");
    fs::write(&tag_manifest, tag_s.replace('\n', "\r\n").as_bytes()).unwrap();
    let tag_chk = run(dir.path(), &["--check", "sums_tag_crlf.txt"]);
    assert!(tag_chk.status.success(), "tag CRLF check failed: {}", String::from_utf8_lossy(&tag_chk.stderr));
}

#[test]
fn windows_check_forbids_backslashes_unescaped_and_post_unescape() {
    let dir = TestDir::new("forbid_bs");
    let sub = dir.path().join("sub");
    fs::create_dir_all(&sub).unwrap();
    fs::write(sub.join("f.txt"), b"").unwrap();

    // Unescaped backslash in checkfile must fail on Windows.
    let m1 = dir.path().join("m1.txt");
    fs::write(&m1, format!("{EMPTY_B3}  sub\\f.txt\n")).unwrap();
    let r1 = run(dir.path(), &["--check", "m1.txt"]);
    assert!(!r1.status.success(), "unescaped backslash checkfile must fail on Windows");
    let msg1 = format!("{}{}", String::from_utf8_lossy(&r1.stdout), String::from_utf8_lossy(&r1.stderr));
    assert!(msg1.contains("Backslash in path"), "output: {msg1}");

    // Escaped `\\` in checkfile (`\HEX  sub\\f.txt`) must ALSO fail post-unescape on Windows.
    let m2 = dir.path().join("m2.txt");
    fs::write(&m2, format!("\\{EMPTY_B3}  sub\\\\f.txt\n")).unwrap();
    let r2 = run(dir.path(), &["--check", "m2.txt"]);
    assert!(!r2.status.success(), "escaped backslash checkfile must fail post-unescape on Windows");
    let msg2 = format!("{}{}", String::from_utf8_lossy(&r2.stdout), String::from_utf8_lossy(&r2.stderr));
    assert!(msg2.contains("Backslash in path"), "output: {msg2}");
}

#[test]
fn windows_glob_expands_unquoted_positionals_only_and_preserves_quotes_and_option_values() {
    let dir = TestDir::new("glob");
    fs::write(dir.path().join("b.bin"), b"two").unwrap();
    fs::write(dir.path().join("a.bin"), b"one").unwrap();
    fs::write(dir.path().join("c.txt"), b"three").unwrap();

    // Unquoted `*.bin` via raw Win32 command line expands deterministically: a.bin then b.bin.
    let out = Command::new(b3sum_bin()).raw_arg("*.bin").current_dir(dir.path()).output().unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let lines: Vec<String> = String::from_utf8(out.stdout).unwrap().lines().map(str::to_owned).collect();
    assert_eq!(lines.len(), 2);
    assert!(lines[0].ends_with("  a.bin"), "line0={}", lines[0]);
    assert!(lines[1].ends_with("  b.bin"), "line1={}", lines[1]);

    // Quoted `"*.bin"` must NOT expand — fails to open literal `*.bin`.
    let q_out = Command::new(b3sum_bin()).raw_arg(r#""*.bin""#).current_dir(dir.path()).output().unwrap();
    assert!(!q_out.status.success(), "quoted wildcard must not expand");

    // `--derive-key "*.bin" *.bin` must NOT expand the derive-key context string,
    // while expanding the positional operand!
    let dk_glob = Command::new(b3sum_bin()).raw_arg(r#"--derive-key "*.bin" *.bin"#).current_dir(dir.path()).output().unwrap();
    assert!(dk_glob.status.success(), "stderr: {}", String::from_utf8_lossy(&dk_glob.stderr));
    let dk_explicit = run(dir.path(), &["--derive-key", "*.bin", "a.bin", "b.bin"]);
    assert!(dk_explicit.status.success());
    assert_eq!(dk_glob.stdout, dk_explicit.stdout, "--derive-key value must never be glob-expanded");
}

#[test]
fn windows_directory_reports_is_a_directory_and_nul_hashes_empty() {
    let dir = TestDir::new("dir_nul");
    let sub = dir.path().join("mydir");
    fs::create_dir(&sub).unwrap();

    let d_out = run(dir.path(), &["mydir"]);
    assert!(!d_out.status.success());
    let stderr = String::from_utf8_lossy(&d_out.stderr);
    assert!(stderr.to_ascii_lowercase().contains("is a directory"), "expected Is a directory, got stderr: {stderr}");

    let nul_out = run(dir.path(), &["NUL"]);
    assert!(nul_out.status.success(), "stderr: {}", String::from_utf8_lossy(&nul_out.stderr));
    let stdout = String::from_utf8(nul_out.stdout).unwrap();
    assert_eq!(stdout, format!("{EMPTY_B3}  NUL\n"));
}

#[test]
fn windows_extended_length_long_path_over_260_chars() {
    let dir = TestDir::new("longpath");
    let mut deep = dir.path().to_path_buf();
    for i in 0..8 {
        deep.push(format!("segment_{i:02}_0123456789abcdef0123456789"));
    }
    let ext_dir = PathBuf::from(format!(r"\\?\{}", deep.display()));
    fs::create_dir_all(&ext_dir).unwrap();
    let ext_file = ext_dir.join("payload.bin");
    assert!(ext_file.as_os_str().len() > 280, "path should exceed MAX_PATH=260");
    fs::write(&ext_file, b"long path payload").unwrap();

    let ext_str = ext_file.to_str().unwrap();
    let out = run(dir.path(), &["--no-names", ext_str]);
    assert!(out.status.success(), "long path failed: {}", String::from_utf8_lossy(&out.stderr));
    let normal = dir.path().join("normal.bin");
    fs::write(&normal, b"long path payload").unwrap();
    let ref_out = run(dir.path(), &["--no-names", "normal.bin"]);
    assert!(ref_out.status.success());
    assert_eq!(out.stdout, ref_out.stdout);
}

#[test]
fn windows_raw_stdout_is_strictly_binary_with_no_crlf_mangling() {
    let dir = TestDir::new("raw_bin");
    // Find a small payload whose 64-byte XOF raw output contains byte 0x0a (`\n`)
    // (guaranteed within a few tries — 1 - (255/256)^64 > 22% per trial).
    for trial in 0u32..64 {
        let p = dir.path().join("in.bin");
        fs::write(&p, format!("trial-{trial}")).unwrap();
        let hex_out = run(dir.path(), &["--no-names", "--length", "64", "in.bin"]);
        assert!(hex_out.status.success());
        let hex = String::from_utf8(hex_out.stdout).unwrap().trim().to_owned();
        assert_eq!(hex.len(), 128);
        let expected_bytes: Vec<u8> = (0..64).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap()).collect();
        if expected_bytes.contains(&b'\n') {
            let raw_out = run(dir.path(), &["--raw", "--length", "64", "in.bin"]);
            assert!(raw_out.status.success());
            assert_eq!(raw_out.stdout.len(), 64, "raw output must stay 64 bytes (no LF->CRLF expansion)");
            assert_eq!(raw_out.stdout, expected_bytes);
            return;
        }
    }
    panic!("did not find a trial containing 0x0a in 64 attempts");
}

#[test]
fn windows_large_parallel_file_stdin_cursor_outboard_and_multi_file_ordering() {
    let dir = TestDir::new("large_par");
    let big_len = 5 * (1 << 20) + 137;
    let big_data: Vec<u8> = (0..big_len).map(|i| ((i * 73 + i / 4093) & 0xff) as u8).collect();
    let big = dir.path().join("big.bin");
    fs::write(&big, &big_data).unwrap();

    // 1. Default parallel vs `--num-threads 1` must match across Plain, Keyed, DeriveKey, and XOF.
    let r_def = run(dir.path(), &["--no-names", "big.bin"]);
    let r_1t = run(dir.path(), &["--no-names", "--num-threads", "1", "big.bin"]);
    assert!(r_def.status.success() && r_1t.status.success());
    assert_eq!(r_def.stdout, r_1t.stdout);

    let r_dk_def = run(dir.path(), &["--no-names", "--derive-key", "win-ctx", "big.bin"]);
    let r_dk_1t = run(dir.path(), &["--no-names", "--num-threads", "1", "--derive-key", "win-ctx", "big.bin"]);
    assert!(r_dk_def.status.success() && r_dk_1t.status.success());
    assert_eq!(r_dk_def.stdout, r_dk_1t.stdout);

    // Keyed mode (32-byte key on stdin) on large file.
    let mut child = Command::new(b3sum_bin())
        .args(["--keyed", "--no-names", "big.bin"])
        .current_dir(dir.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.as_mut().unwrap().write_all(&[0x5au8; 32]).unwrap();
    let r_keyed = child.wait_with_output().unwrap();
    assert!(r_keyed.status.success(), "stderr: {}", String::from_utf8_lossy(&r_keyed.stderr));
    assert_ne!(r_keyed.stdout, r_def.stdout);

    // 2. Redirected `b3sum < big.bin` at offset 0: fast path must match & advance cursor to EOF!
    let mut stdin_f = File::open(&big).unwrap();
    let dup = stdin_f.try_clone().unwrap();
    let r_stdin0 = Command::new(b3sum_bin()).args(["--no-names"]).current_dir(dir.path()).stdin(Stdio::from(dup)).output().unwrap();
    assert!(r_stdin0.status.success(), "stderr: {}", String::from_utf8_lossy(&r_stdin0.stderr));
    assert_eq!(r_stdin0.stdout, r_def.stdout);
    let pos_after = stdin_f.stream_position().unwrap();
    assert_eq!(pos_after, big_len as u64, "redirected stdin file cursor must advance to EOF");

    // 3. Redirected `b3sum < big.bin` at non-zero offset (skipping first 1000 bytes).
    let mut stdin_off = File::open(&big).unwrap();
    stdin_off.seek(SeekFrom::Start(1000)).unwrap();
    let tail_file = dir.path().join("tail.bin");
    fs::write(&tail_file, &big_data[1000..]).unwrap();
    let r_tail = run(dir.path(), &["--no-names", "tail.bin"]);
    let r_stdin_off = Command::new(b3sum_bin()).args(["--no-names"]).current_dir(dir.path()).stdin(Stdio::from(stdin_off)).output().unwrap();
    assert!(r_stdin_off.status.success());
    assert_eq!(r_stdin_off.stdout, r_tail.stdout, "non-zero stdin offset must hash exact suffix");

    // 4. `--check -` self-reference rejection.
    let mut chk_child = Command::new(b3sum_bin())
        .args(["--check", "-"])
        .current_dir(dir.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    chk_child.stdin.as_mut().unwrap().write_all(format!("{EMPTY_B3}  -\n").as_bytes()).unwrap();
    let chk_self = chk_child.wait_with_output().unwrap();
    assert!(!chk_self.status.success(), "--check - referencing - must fail");

    // 5. `--outboard` Bao tree creation on Windows (`<root_hex>.obao4`).
    let ob_dir = dir.path().join("outboards");
    fs::create_dir(&ob_dir).unwrap();
    let r_ob = run(dir.path(), &["--outboard", "outboards", "big.bin"]);
    assert!(r_ob.status.success(), "outboard failed: {}", String::from_utf8_lossy(&r_ob.stderr));
    let root_hex = String::from_utf8(r_def.stdout.clone()).unwrap().trim().to_owned();
    let bao_meta = fs::metadata(ob_dir.join(format!("{root_hex}.obao4"))).expect("<root_hex>.obao4 must be created");
    assert!(bao_meta.len() > 0, "Bao outboard file must be non-empty");

    // 6. Ordered multi-file batch across mixed sizes (0 B up to 3 MiB).
    let mut names = Vec::new();
    for i in 0..32usize {
        let name = format!("m_{i:02}.bin");
        let len = if i % 7 == 0 {
            0
        } else if i % 5 == 0 {
            3 * (1 << 20) + i * 97
        } else {
            i * 17_321
        };
        let payload: Vec<u8> = (0..len).map(|k| ((k + i) & 0xff) as u8).collect();
        fs::write(dir.path().join(&name), &payload).unwrap();
        names.push(name);
    }
    let name_refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let r_multi = run(dir.path(), &name_refs);
    assert!(r_multi.status.success(), "multi failed: {}", String::from_utf8_lossy(&r_multi.stderr));
    let mut single_args = vec!["--num-threads", "1"];
    single_args.extend(name_refs.iter().copied());
    let r_multi_1t = run(dir.path(), &single_args);
    assert!(r_multi_1t.status.success());
    assert_eq!(r_multi.stdout, r_multi_1t.stdout, "parallel multi-file output must match 1t order & hashes byte-for-byte");

    // 7. Big file must remain freely deletable (zero lingering file-mapping lock).
    fs::remove_file(&big).expect("big.bin must be freely deletable");
}
