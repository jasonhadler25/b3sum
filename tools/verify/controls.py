"""Planted semantic Rust fault controls for b3sum Lean 4 verification (Rule #6).

Each control mutates one line of b3sum's Rust source in a temporary copy,
re-extracts with Charon + Aeneas, and proves that Lean rejects the proof in
the exact intended module (NOT in Charon, Aeneas, rustc, or a timeout).

Run from the repository root:
    python3 tools/verify/controls.py [OUTPUT_DIR]
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
VER = ROOT / 'tools' / 'verify'
sys.path.insert(0, str(VER))
import check
from run import fresh_dir, outside_repo

# (name, rel_path, old_text, new_text, expected_module, profile)
CONTROLS: tuple[tuple[str, str, str, str, str, str], ...] = (
    (
        'args_output_format_raw',
        'src/main.rs',
        '            Command::Outboard { format, .. } => args::OutputFormat::Text(format),',
        '            Command::Outboard { .. } => args::OutputFormat::Raw,',
        'Dispatch',
        'dev',
    ),
    (
        'args_len_wrong_default',
        'src/main.rs',
        '            Command::Check { .. } | Command::Outboard { .. } => blake3::OUT_LEN as u64,',
        '            Command::Check { .. } | Command::Outboard { .. } => (blake3::OUT_LEN as u64) + 1,',
        'Dispatch',
        'dev',
    ),
    (
        'args_quiet_invert',
        'src/main.rs',
        '        matches!(self.command, Command::Check { quiet: true })',
        '        matches!(self.command, Command::Check { quiet: false })',
        'Dispatch',
        'dev',
    ),
    (
        'hash_slice_32_empty_input',
        'src/main.rs',
        '        blake3::convenience::hash_with(mode, bytes)',
        '        blake3::convenience::hash_with(mode, &[])',
        'Dispatch',
        'dev',
    ),
    (
        'update_skip_serial',
        'src/main.rs',
        '        hasher.update(input);',
        '        let _ = (hasher, input);',
        'Dispatch',
        'dev',
    ),
    (
        'hazard_miss_c1_csi',
        'src/output.rs',
        '    cp < 0x20 || cp == 0x7f || (0x80..=0x9f).contains(&cp)',
        '    cp < 0x20 || cp == 0x7f || (0x80..=0x9a).contains(&cp)',
        'Output',
        'dev',
    ),
    (
        'hazard_flag_ascii_space',
        'src/output.rs',
        '    cp < 0x20 || cp == 0x7f || (0x80..=0x9f).contains(&cp)',
        '    cp <= 0x20 || cp == 0x7f || (0x80..=0x9f).contains(&cp)',
        'Output',
        'dev',
    ),
    (
        'outbuf_flush_no_poison',
        'src/output.rs',
        '            if let Err(e) = res {\n                self.poisoned = true;\n                return Err(e);\n            }',
        '            if let Err(e) = res {\n                return Err(e);\n            }',
        'Output',
        'dev',
    ),
    (
        'write_hash_text_truncate',
        'src/output.rs',
        '    out.write_bytes(&hex_buf[..2 * take])?;',
        '    out.write_bytes(&hex_buf[..take])?;',
        'Output',
        'release',
    ),
    (
        'hex_half_byte_upper_bug',
        'src/check.rs',
        "        b'a'..=b'f' => Ok(b - b'a' + 10),",
        "        b'a'..=b'f' => Ok(b - b'a' + 11),",
        'Check',
        'release',
    ),
    (
        'check_mismatch_accepts',
        'src/check.rs',
        '        out.write_bytes(b": FAILED\\n")?;\n        out.finish_line()?;\n        Ok(false)',
        '        out.write_bytes(b": FAILED\\n")?;\n        out.finish_line()?;\n        Ok(true)',
        'Verdict',
        'dev',
    ),
    (
        'check_file_error_accepts',
        'src/check.rs',
        '            out.finish_line()?;\n            return Ok(false);',
        '            out.finish_line()?;\n            return Ok(true);',
        'Verdict',
        'release',
    ),
    (
        'check_silent_match_rejects',
        'src/check.rs',
        '        Ok(true)\n    } else {\n        out.write_bytes(safe_display.as_bytes())?;',
        '        Ok(!args.quiet())\n    } else {\n        out.write_bytes(safe_display.as_bytes())?;',
        'Verdict',
        'dev',
    ),
    (
        'xof_skip_final_byte',
        'src/output.rs',
        '    while len > 0 {',
        '    while len > 1 {',
        'Emission',
        'dev',
    ),
    (
        'xof_zero_fill',
        'src/output.rs',
        '        output.fill(&mut block[..take_bytes]);',
        '        output.fill(&mut block[..0]);',
        'Emission',
        'release',
    ),
    (
        'xof_emit_stale_suffix',
        'src/output.rs',
        '        emit(&block[..take_bytes])?;',
        '        emit(&block)?;',
        'Emission',
        'dev',
    ),
    (
        'xof_ignore_last_callback_error',
        'src/output.rs',
        '        emit(&block[..take_bytes])?;',
        '        let reply = emit(&block[..take_bytes]); if len > N as u64 { reply?; }',
        'Emission',
        'release',
    ),
    (
        'xof_subtract_capacity',
        'src/output.rs',
        '        len -= take_bytes as u64;',
        '        len -= N as u64;',
        'Emission',
        'release',
    ),
    (
        'ordered_collector_skip_emit',
        'src/main.rs',
        '            self.emitted += 1;',
        '            self.emitted += 2;',
        'Order',
        'release',
    ),
    (
        'args_reject_duplicate_inverted',
        'src/args.rs',
        '    if seen { bail!("the argument \'{flag}\' cannot be used multiple times") } else { Ok(()) }',
        '    if !seen { bail!("the argument \'{flag}\' cannot be used multiple times") } else { Ok(()) }',
        'Outboard',
        'dev',
    ),
    (
        'outboard_value_off_by_one',
        'src/outboard.rs',
        '    if j < layer.whole { cvs[layer.at + j].as_bytes() } else { layer.last.as_bytes() }',
        '    if j <= layer.whole { cvs[layer.at + j].as_bytes() } else { layer.last.as_bytes() }',
        'Outboard',
        'dev',
    ),
    (
        'outboard_node_swapped_children',
        'src/outboard.rs',
        '    out.extend_from_slice(value(cvs, below, 2 * index));\n    out.extend_from_slice(value(cvs, below, 2 * index + 1));',
        '    out.extend_from_slice(value(cvs, below, 2 * index + 1));\n    out.extend_from_slice(value(cvs, below, 2 * index));',
        'Outboard',
        'dev',
    ),
    (
        'outboard_node_post_order',
        'src/outboard.rs',
        '    out.extend_from_slice(value(cvs, below, 2 * index));\n    out.extend_from_slice(value(cvs, below, 2 * index + 1));\n    node(cvs, layers, layer - 1, 2 * index, out);\n    node(cvs, layers, layer - 1, 2 * index + 1, out);',
        '    node(cvs, layers, layer - 1, 2 * index, out);\n    node(cvs, layers, layer - 1, 2 * index + 1, out);\n    out.extend_from_slice(value(cvs, below, 2 * index));\n    out.extend_from_slice(value(cvs, below, 2 * index + 1));',
        'Outboard',
        'release',
    ),
    (
        'outboard_finish_tree_drop_odd_last',
        'src/outboard.rs',
        '        let last = if whole % 2 == 1 { tree.last_parent_cv(&children[whole - 1], &last) } else { last };',
        '        let last = if whole % 2 == 0 { last } else { last };',
        'Outboard',
        'release',
    ),
    (
        'args_is_standard_32_ignores_seek',
        'src/main.rs',
        '            Command::Hash { seek, length, .. } => seek == 0 && length <= blake3::OUT_LEN as u64,',
        '            Command::Hash { seek: _, length, .. } => length <= blake3::OUT_LEN as u64,',
        'Dispatch',
        'dev',
    ),
    (
        'args_seek_returns_zero',
        'src/main.rs',
        '            Command::Hash { seek, .. } => seek,',
        '            Command::Hash { .. } => 0,',
        'Dispatch',
        'release',
    ),
    (
        'outbuf_oversized_skips_poison',
        'src/output.rs',
        '                if res.is_err() {\n                    self.poisoned = true;\n                }',
        '                if res.is_err() {\n                    let _ = self.poisoned;\n                }',
        'Output',
        'dev',
    ),
    (
        'outbuf_write_bytes_wrong_oversized_cmp',
        'src/output.rs',
        '            if bytes.len() >= OUT_BUF_CAP {',
        '            if bytes.len() > OUT_BUF_CAP {',
        'Output',
        'release',
    ),
    (
        'check_is_stdin_role_misses_alias',
        'src/check.rs',
        '        matches!(role, InputRole::StdinDash | InputRole::StdinStreamAlias)',
        '        matches!(role, InputRole::StdinDash)',
        'Check',
        'dev',
    ),
    (
        'ordered_collector_finish_ignores_unstopped',
        'src/main.rs',
        '            self.stopped || self.emitted == self.results.len(),',
        '            self.stopped || self.emitted <= self.results.len(),',
        'Order',
        'dev',
    ),
    (
        'args_is_option_like_treats_dash_as_option',
        'src/args.rs',
        '    bytes.len() > 1 && bytes[0] == b\'-\'',
        '    !bytes.is_empty() && bytes[0] == b\'-\'',
        'Order',
        'release',
    ),
    (
        'win_glob_fold_ascii_wrong_offset',
        'src/win_glob.rs',
        '    if (u16::from(b\'A\')..=u16::from(b\'Z\')).contains(&u) { u + 32 } else { u }',
        '    if (u16::from(b\'A\')..=u16::from(b\'Z\')).contains(&u) { u + 31 } else { u }',
        'Order',
        'release',
    ),
)

CONTROLS += (
    ('packet_pause_on_exact_minimum', 'src/main.rs',
     'if filled > 0 && buffer.len() >= min_read && buffer.len() - filled < min_read {',
     'if filled > 0 && buffer.len() >= min_read && buffer.len() - filled <= min_read {', 'Packet', 'release'),
    ('packet_zero_not_eof', 'src/main.rs',
     'Ok(0) => return Ok((filled, true)),', 'Ok(0) => return Ok((filled, false)),', 'Packet', 'dev'),
    ('packet_write_over_prefix', 'src/main.rs',
     'match reader.read(&mut buffer[filled..]) {', 'match reader.read(&mut buffer[..]) {', 'Packet', 'dev'),
    ('packet_retry_wrong_error', 'src/main.rs',
     'Err(e) if e.kind() == io::ErrorKind::Interrupted => {}',
     'Err(e) if e.kind() == io::ErrorKind::WouldBlock => {}', 'Packet', 'release'),
    ('positioned_moves_cursor', 'src/file_end.rs',
     'Ok(eof) => Ok((eof, false)),', 'Ok(eof) => Ok((eof, true)),', 'Capped', 'dev'),
    ('fallback_with_prefix', 'src/file_end.rs',
     'e.raw_os_error() == Some(libc::ESPIPE) && buf.is_empty()',
     'e.raw_os_error() == Some(libc::ESPIPE) && !buf.is_empty()', 'Capped', 'release'),
    ('cap_invert_eof', 'src/file_end.rs',
     'finish_capped(mode, file, buf, reached_eof, sequential)',
     'finish_capped(mode, file, buf, !reached_eof, sequential)', 'Capped', 'dev'),
    ('promoted_drop_prefix', 'src/file_end.rs',
     'crate::update(&mut hasher, prefix);', 'crate::update(&mut hasher, &[]);', 'Promote', 'dev'),
    ('promoted_restart_at_zero', 'src/file_end.rs',
     'let mut reader = PreadReader::new(file.as_fd(), prefix.len() as u64);',
     'let mut reader = PreadReader::new(file.as_fd(), 0);', 'Promote', 'release'),
    ('promoted_omit_prefix_count', 'src/file_end.rs',
     'bytes_hashed: prefix.len() as u64 + extra, cursor_moved: sequential',
     'bytes_hashed: extra, cursor_moved: sequential', 'Promote', 'release'),
)

LINUX_CONTROLS = (
    ('nowait_zero_as_eof', 'src/file_end.rs',
     'if rc == 0 && flags == 0 {', 'if rc == 0 {', 'LinuxRead', 'release'),
    ('blocking_error_as_miss', 'src/file_end.rs',
     'if flags != 0 {\n                return Ok(CacheRead::NeedMore(at));',
     'if flags == 0 {\n                return Ok(CacheRead::NeedMore(at));', 'LinuxRead', 'dev'),
    ('cache_lose_previous_count', 'src/file_end.rs',
     'at += rc as usize;', 'at = rc as usize;', 'LinuxRead', 'release'),
    ('sequential_forget_cursor', 'src/file_end.rs',
     'finish_capped(mode, file, &buf, reached_eof, true)',
     'finish_capped(mode, file, &buf, reached_eof, false)', 'LinuxEof', 'dev'),
)


def cases_for(target: str):
    return CONTROLS + (LINUX_CONTROLS if check.linux(target) else ())


# As in BLAKE3 tools/verify/api/control_result.py, require a positive
# proof diagnostic, not just a process that exited unsuccessfully.
_LOCATION = re.compile(r'^(.+\.lean):\d+:\d+: error(?:\([^)]*\))?: (.*)$')
_UNLOCATED = re.compile(r'(?:^|:)\s*error(?:\([^)]*\))?:', re.I)
_SECONDARY = {'This simp argument is unused:', 'unused termination hints, function is not recursive'}
_PROOF_ERRORS = ('unsolved goals', 'Tactic `', 'Type mismatch', 'Application type mismatch',
                 'Not a definitional equality: the left-hand side', 'omega could not', '`simp` made no progress')
_INVALID = ('timeout', 'timed out', 'maximum number of steps', 'maximum number of heartbeats',
            'maximum recursion depth', 'deep recursion', 'excessive memory consumption',
            'out of memory', 'stack overflow', 'unknown identifier', 'unknown constant',
            'unknown module', 'object file', 'failed to import', 'failed to synthesize',
            'internal error', 'segmentation fault', 'panicked')


def proof_error(failure: check.LeanFailure, module: str) -> str | None:
    if failure.module != module or failure.rc != 1:
        return None
    found = None
    for line in failure.output.splitlines():
        loc = _LOCATION.match(line)
        message = loc[2] if loc else line
        # ErrorKind.Interrupted in a goal is not an interrupted proof process.
        diagnostic = message.replace('ErrorKind.Interrupted', '')
        if any(word in diagnostic.lower() for word in (*_INVALID, 'interrupted')):
            return None
        if not loc:
            if _UNLOCATED.search(line):
                return None
            continue
        if not ('/' + loc[1]).endswith('/' + module + '.lean'):
            return None
        if message in _SECONDARY:
            continue
        if not message.startswith(_PROOF_ERRORS):
            return None
        found = found or line
    return found


# Pinned Lean pretty printer. A failure in the right module still has
# to show the intended disagreement, not just a broken helper or lint.
INPUT_GOALS = {
    'packet_pause_on_exact_minimum': ('n ≤ minimum', '(k, false)'),
    'packet_zero_not_eof': ('(k, false)', '(k, true)'),
    'packet_write_over_prefix': ('SliceIndexRangeFullSlice', 'index_mut_back'),
    'packet_retry_wrong_error': ('FileCalls.kind e = core.io.error.ErrorKind.Interrupted', 'ControlFlow.cont'),
    'positioned_moves_cursor': ('(eof, true)', '(eof, false)'),
    'fallback_with_prefix': ('Err e, f, endBuf', 'CapReadKind.Sequential'),
    'cap_invert_eof': ('finish_capped mode f', '¬eof'),
    'promoted_drop_prefix': ('Std.Array.empty U8', 'update first'),
    'promoted_restart_at_zero': ('PreadReader.Insts', 'offset := 0#u64'),
    'promoted_omit_prefix_count': ('bytes_hashed := n', 'bytes_hashed := total'),
    'nowait_zero_as_eof': ('CacheRead.Eof i', 'ControlFlow.cont (i, t, 0#i32)'),
    'blocking_error_as_miss': ('CacheRead.NeedMore i', 'Err FileCalls.last'),
    'cache_lose_previous_count': ('(0#usize, t, 0#i32)', '(i, t, 0#i32)'),
    'sequential_forget_cursor': ('eof false', 'eof true'),
}


def require_input_goal(name: str, diagnostic: str, output: str) -> None:
    detail = output.split(diagnostic, 1)[1]
    first = re.split(r'(?m)^.+\.lean:\d+:\d+: error', detail, maxsplit=1)[0]
    context, _, goal = first.partition('⊢')
    normalized = ' '.join(goal.split())
    assert all(term in normalized for term in INPUT_GOALS[name]), (name, normalized)
    if name == 'packet_retry_wrong_error':
        assert 'ErrorKind.WouldBlock' in context, name


def copy_crate(dst: Path) -> None:
    dst.mkdir(parents=True)
    for name in ('Cargo.toml', 'Cargo.lock', 'src', 'build.rs', 'build_version.rs'):
        src = ROOT / name
        if src.is_dir():
            shutil.copytree(src, dst / name)
        elif src.is_file():
            shutil.copy2(src, dst / name)


def run_control(ctrl, target: str, work_root: Path, env: dict, aeb: Path, leanbin: Path, baseline: Path) -> dict:
    name, rel, old, new, expected_mod, prof = ctrl
    t0 = time.monotonic()
    cdir = outside_repo(work_root / name)
    cdir.mkdir(parents=True)
    csrc = cdir / 'src_copy'
    cout = cdir / 'out'
    copy_crate(csrc)
    fpath = csrc / rel
    text = fpath.read_text()
    count = text.count(old)
    assert count == 1, f'control {name}: expected 1 match in {rel}, got {count}'
    fpath.write_text(text.replace(old, new, 1))

    # Same translation, target, profile, binder and Lean flags as the baseline.
    # Only a module-specific Lean failure is even a candidate for evidence.
    try:
        check.verify_profile(prof, target, cout, csrc, env, aeb, leanbin, stop_after=expected_mod)
    except check.LeanFailure as failure:
        evidence = proof_error(failure, expected_mod)
        obj = cout / prof / 'obj'
        if not evidence or not (obj / 'B3sum/Funs.olean').is_file() or (obj / (expected_mod + '.olean')).exists():
            raise AssertionError(f'{name}: expected a proof error in {expected_mod}; see {cout / prof}') from failure
        if name in INPUT_GOALS:
            require_input_goal(name, evidence, failure.output)
    else:
        raise AssertionError(f'{name}: survived in {expected_mod}')

    def funs(root):
        text = (root / prof / 'gen/B3sum/Funs.lean').read_text()
        return re.sub(r'/-.*?-/', '', text, flags=re.S)

    assert funs(cout) != funs(baseline), f'{name}: no change to translated functions'
    elapsed = round(time.monotonic() - t0, 2)
    print(f'[control] PASS {name} ({prof}) -> {evidence} ({elapsed}s)', flush=True)
    return {'name': name, 'profile': prof, 'rejected_in': expected_mod, 'rc': 1,
            'diagnostic': evidence, 'seconds': elapsed}


def check_baseline(path: Path, target: str) -> str:
    info = json.loads((path / 'summary.json').read_bytes())
    assert info['target'] == target and info['spec_sha256'] == check.SPEC_SHA256
    assert info['input_sha256'] == check.input_digest(), 'baseline out of date; rerun check.py'
    assert info['profile_delta'] == check.check_profile_delta(path / 'dev', path / 'release', target)
    for prof in ('dev', 'release'):
        data = info['profiles'][prof]
        assert data['target'] == target and data['profile'] == prof
        assert tuple(data['certificate']['claims']) == check.claims_for(target)
        assert set(data['certificate']['definitions']) == set(check.defs_for(target))
        assert data['funs_sha256'] == check.sha256((path / prof / 'gen/B3sum/Funs.lean').read_bytes()).hexdigest()
    return info['input_sha256']


def run_cases(work_root: Path, target: str, env: dict, aeb: Path, leanbin: Path,
              baseline: Path, jobs: int, discard: bool) -> list[dict]:
    results = []
    cases = cases_for(target)
    queue = iter(cases)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = {}
        while len(results) < len(cases):
            while len(pending) < jobs and (case := next(queue, None)) is not None:
                f = pool.submit(run_control, case, target, work_root, env, aeb, leanbin, baseline)
                pending[f] = case[0]
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for f in done:
                name = pending.pop(f)
                result = f.result()
                assert result['name'] == name
                results.append(result)
                if discard:
                    # Preserve the actual rejection log, even when a new
                    # workspace is discarded before the next job starts.
                    src = work_root / name / 'out' / result['profile'] / (result['rejected_in'] + '.log')
                    with (work_root / (name + '.log')).open('xb') as dst:
                        dst.write(src.read_bytes())
                    shutil.rmtree(work_root / name)
    results.sort(key=lambda r: [c[0] for c in cases].index(r['name']))
    assert [r['name'] for r in results] == [c[0] for c in cases]
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out_dir', type=Path, nargs='?')
    parser.add_argument('--target', default=check.default_target())
    parser.add_argument('--baseline', type=Path, help='reuse a matching successful check.py run')
    parser.add_argument('--jobs', type=int, default=min(4, max(1, (os.cpu_count() or 2) // 2)))
    parser.add_argument('--discard', action='store_true', help='discard successful case workspaces')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    work_root = fresh_dir(args.out_dir, 'b3sum-controls-')
    print(f'[b3sum-controls] artifacts: {work_root}', flush=True)
    target = args.target
    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    env = dict(os.environ)
    check.pinned(env, aeb, leanbin)
    baseline = args.baseline
    if baseline is None:
        baseline = work_root / 'check'
        subprocess.run([sys.executable, '-I', '-B', '-u', str(VER / 'check.py'), str(baseline), '--target', target],
                       cwd=ROOT, env=env, check=True)
    baseline = outside_repo(baseline)
    inputs = check_baseline(baseline, target)
    t0 = time.monotonic()
    results = run_cases(work_root, target, env, aeb, leanbin, baseline, args.jobs, args.discard)
    assert check.input_digest() == inputs, 'verification inputs changed during controls'
    summary = {
        'target': target,
        'input_sha256': inputs,
        'total': len(results),
        'seconds': round(time.monotonic() - t0, 2),
        'controls': results,
    }
    (work_root / 'controls_summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'[b3sum-controls] PASS: {len(results)}/{len(cases_for(target))} planted faults rejected cleanly in {summary["seconds"]}s')


if __name__ == '__main__':
    main()
