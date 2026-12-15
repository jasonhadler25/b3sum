"""Planted semantic Rust fault controls for b3sum Lean 4 verification (Rule #6).

Each control mutates one line of b3sum's Rust source in a temporary copy,
re-extracts with Charon + Aeneas, and proves that Lean rejects the proof in
the exact intended module (NOT in Charon, Aeneas, rustc, or a timeout).

Run from the repository root:
    python3 tools/verify/controls.py [OUTPUT_DIR]
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
VER = ROOT / 'tools' / 'verify'
sys.path.insert(0, str(VER))
import check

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
        'Check',
        'dev',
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


def copy_crate(dst: Path) -> None:
    dst.mkdir(parents=True, exist_ok=True)
    for name in ('Cargo.toml', 'Cargo.lock', 'src', 'build.rs', 'build_version.rs'):
        src = ROOT / name
        if src.is_dir():
            shutil.copytree(src, dst / name)
        elif src.is_file():
            shutil.copy2(src, dst / name)


def run_control(ctrl, target: str, work_root: Path, env: dict, aeb: Path, leanbin: Path) -> dict:
    name, rel, old, new, expected_mod, prof = ctrl
    t0 = time.monotonic()
    cdir = work_root / name
    shutil.rmtree(cdir, ignore_errors=True)
    csrc = cdir / 'src_copy'
    cout = cdir / 'out'
    copy_crate(csrc)
    fpath = csrc / rel
    text = fpath.read_text()
    count = text.count(old)
    assert count == 1, f'control {name}: expected 1 match in {rel}, got {count}'
    fpath.write_text(text.replace(old, new, 1))

    # Run verify_profile up through expected_mod; earlier steps MUST succeed and
    # expected_mod MUST fail with a Lean type/proof error (non-zero exit, not timeout).
    idx = check.MODULES.index(expected_mod)
    prior_mod = check.MODULES[idx - 1] if idx > 0 else None

    # Execute inside a single check_control flow reusing charon/aeneas output:
    w = cout / prof
    w.mkdir(parents=True, exist_ok=True)
    c_env = dict(env, CARGO_TARGET_DIR=str(cdir / 'cargo-target'))

    def step(cmd, *, cwd, env_map, log, timeout=180):
        p = subprocess.run(
            ['timeout', '-k', '2s', f'{timeout}s', *cmd],
            cwd=cwd, env=env_map, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        log.write_text(p.stdout)
        return p.returncode, p.stdout

    for d in ('raw', 'gen/B3sum', 'obj/B3sum'):
        (w / d).mkdir(parents=True, exist_ok=True)
    charon_cmd = ['charon', 'cargo', '--sysroot', 'default', '--preset=aeneas', '--dest-file', str(w / 'b3sum.llbc')]
    for s in check.START_FROM:
        charon_cmd += ['--start-from', s]
    for o in check.OPAQUE:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--bin', 'b3sum', '--locked', '--target', target]
    if prof == 'release':
        charon_cmd.append('--release')
    rc, out = step(charon_cmd, cwd=csrc, env_map=c_env, log=w / 'charon.log')
    assert rc == 0, f'{name}: charon unexpectedly failed (rc={rc}):\n{out[-1000:]}'

    rc, out = step([
        'aeneas', '-backend', 'lean', '-namespace', check.NS, '-split-files',
        '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
        '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'b3sum.llbc'),
    ], cwd=csrc, env_map=c_env, log=w / 'aeneas.log', timeout=120)
    assert rc == 0, f'{name}: aeneas unexpectedly failed (rc={rc}):\n{out[-1000:]}'

    shutil.copy2(VER / 'B3sum' / 'TypesExternal.lean', w / 'gen' / 'B3sum' / 'TypesExternal.lean')
    shutil.copy2(VER / 'B3sum' / 'FunsExternal.lean', w / 'gen' / 'B3sum' / 'FunsExternal.lean')
    (w / 'gen' / 'B3sum' / 'Types.lean').write_text(
        (w / 'raw' / 'Types.lean').read_text().replace('public import TypesExternal', 'public import B3sum.TypesExternal')
    )
    funs = (w / 'raw' / 'Funs.lean').read_text()
    funs = funs.replace('public import Types', 'public import B3sum.Types')
    funs = funs.replace('public import FunsExternal', 'public import B3sum.FunsExternal')
    marker = f'namespace {check.NS}\n'
    funs = funs.replace(marker, marker + 'variable [rt : B3sumRuntime]\n', 1)
    (w / 'gen' / 'B3sum' / 'Funs.lean').write_text(funs)

    libs = [str(w / 'obj'), str(aeb / '.lake/build/lib/lean')]
    for pkg in sorted((aeb / '.lake/packages').iterdir()):
        lib = pkg / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(str(lib))
    l_env = dict(env, LEAN_PATH=':'.join(libs))

    def lean_mod(src: Path, obj: Path, log: Path, root: Path):
        return step([
            str(leanbin / 'lean'), '-s', '192000', '-R', str(root),
            '-Dweak.linter.concreteInstances=false', '-DwarningAsError=true',
            '-o', str(obj), str(src),
        ], cwd=ROOT, env_map=l_env, log=log, timeout=90)

    for src, obj, log, root in [
        (VER / 'spec' / 'Blake3.lean', w / 'obj' / 'Blake3.olean', w / 'Blake3.log', VER / 'spec'),
        (VER / 'Checked.lean', w / 'obj' / 'Checked.olean', w / 'Checked.log', VER),
        *((w / 'gen' / 'B3sum' / f'{m}.lean', w / 'obj' / 'B3sum' / f'{m}.olean', w / f'B3sum.{m}.log', w / 'gen')
          for m in ('TypesExternal', 'Types', 'FunsExternal', 'Funs')),
    ]:
        rc, out = lean_mod(src, obj, log, root)
        assert rc == 0, f'{name}: prerequisite {src.name} failed (rc={rc}):\n{out[-1000:]}'

    for m in check.MODULES[: idx + 1]:
        rc, out = lean_mod(VER / f'{m}.lean', w / 'obj' / f'{m}.olean', w / f'{m}.log', VER)
        if m != expected_mod:
            assert rc == 0, f'{name}: earlier module {m} unexpectedly failed (rc={rc}):\n{out[-1000:]}'
        else:
            assert rc != 0 and rc != 124, f'{name}: expected Lean rejection in {m}, got rc={rc}'
            assert 'error:' in out or 'error(' in out, f'{name}: missing Lean error diagnostic in {m}:\n{out[-1000:]}'
            elapsed = round(time.monotonic() - t0, 2)
            print(f'[control] PASS {name} ({prof}) -> rejected in {m} ({elapsed}s)', flush=True)
            return {'name': name, 'profile': prof, 'rejected_in': m, 'rc': rc, 'seconds': elapsed}

    raise AssertionError(f'{name}: unreachable')


def main():
    args = sys.argv[1:]
    target = check.default_target()
    out_arg = None
    i = 0
    while i < len(args):
        if args[i] == '--target':
            target = args[i + 1]
            i += 2
        else:
            out_arg = args[i]
            i += 1
    work_root = Path(out_arg).resolve() if out_arg else Path(tempfile.mkdtemp(prefix='b3sum-controls-'))
    work_root.mkdir(parents=True, exist_ok=True)
    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    env = dict(os.environ)
    check.pinned(env, aeb, leanbin)

    t0 = time.monotonic()
    results = []
    workers = min(4, max(1, (os.cpu_count() or 2) // 2))
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(run_control, c, target, work_root, env, aeb, leanbin): c[0] for c in CONTROLS}
        for f in as_completed(futs):
            results.append(f.result())
    results.sort(key=lambda r: [c[0] for c in CONTROLS].index(r['name']))
    summary = {
        'target': target,
        'total': len(results),
        'seconds': round(time.monotonic() - t0, 2),
        'controls': results,
    }
    (work_root / 'controls_summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'[b3sum-controls] PASS: {len(results)}/{len(CONTROLS)} planted faults rejected cleanly in {summary["seconds"]}s')


if __name__ == '__main__':
    main()
