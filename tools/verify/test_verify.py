"""Completeness and pinning unit tests for b3sum's Lean 4 verification suite."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

VER = Path(__file__).resolve().parent
ROOT = VER.parents[1]
sys.path.insert(0, str(VER))
import check
import controls
import run


class TestB3sumVerify(unittest.TestCase):
    def test_spec_hash_pinned(self):
        spec = VER / 'spec' / 'Blake3.lean'
        self.assertTrue(spec.is_file())
        self.assertEqual(sha256(spec.read_bytes()).hexdigest(), check.SPEC_SHA256)

    def test_runner_matches_checker_pins(self):
        self.assertEqual(run.RUST_COMMIT, check.RUST)
        self.assertEqual(run.LEAN_COMMIT, check.LEAN)
        self.assertEqual(run.AENEAS_TAG, check.AENEAS)

    def test_claims_match_claims_lean(self):
        text = (VER / 'Claims.lean').read_text()
        printed = re.findall(r'^#print axioms (\S+)$', text, flags=re.M)
        self.assertEqual(tuple(printed), check.CLAIMS)
        self.assertEqual(len(set(check.CLAIMS)), len(check.CLAIMS))
        self.assertEqual(len(printed), 96)
        self.assertEqual(len(set(check.START_FROM)), 33)
        extra = (VER / 'LinuxClaims.lean').read_text()
        self.assertEqual(tuple(re.findall(r'^#print axioms (\S+)$', extra, re.M)), check.LINUX_CLAIMS)
        self.assertEqual(len(set(check.START_FROM + check.LINUX_ROOTS)), 35)
        for arch in ('aarch64', 'x86_64'):
            linux = arch + '-unknown-linux-gnu'
            mac = arch + '-apple-darwin'
            self.assertEqual(check.claims_for(mac), check.CLAIMS)
            self.assertEqual(len(set(check.claims_for(linux))), 104)
            self.assertIn('B3sumVerify.Packet.exact_reads', check.claims_for(mac))
            self.assertIn('B3sumVerify.Cache.eof', check.claims_for(linux))
            self.assertNotIn('B3sumVerify.Cache.eof', check.claims_for(mac))
            self.assertEqual(len(set(check.defs_for(linux))), 68)
            self.assertEqual(len(set(check.defs_for(mac))), 63)
            self.assertIn('b3sum_api.file_end.cached_then_plain_loop.body', check.defs_for(linux))
            self.assertIn('b3sum_api.fill_loop.body', check.defs_for(mac))
            self.assertIn('b3sum_api.file_end.finish_positioned_hash', check.defs_for(mac))
        self.assertEqual(len(check.DEFINITIONS), len(set(check.DEFINITIONS)))
        self.assertIn('b3sum_api.output.for_each_output_block_loop.body', check.DEFINITIONS)
        self.assertIn('Blake3.output', check.DEFINITIONS)

    def test_complete_proof_dag(self):
        files = {p.stem: p for p in VER.glob('*.lean')}
        self.assertCountEqual(files.keys(), ['Checked', *check.MODULES, *check.LINUX_MODULES])
        for extra in ((), check.LINUX_MODULES):
            ordered = ['Checked', *check.MODULES, *extra]
            reached = {ordered[-1]}
            for m in reversed(ordered):
                self.assertIn(m, reached, f'orphan Lean module: {m}')
                for dep in re.findall(r'^(?:public )?import ([\w.]+)', files[m].read_text(), re.M):
                    if dep not in ('Aeneas', 'B3sum.Funs', 'Blake3'):
                        self.assertLess(ordered.index(dep), ordered.index(m))
                        reached.add(dep)

    def test_fault_dependencies_are_fresh_and_complete(self):
        mac, linux = 'aarch64-apple-darwin', 'x86_64-unknown-linux-gnu'
        self.assertEqual(check.proof_order(mac), check.MODULES)
        self.assertEqual(check.proof_order(linux), check.MODULES + check.LINUX_MODULES)
        with self.assertRaises(AssertionError):
            check.proof_order(mac, 'LinuxRead')
        self.assertEqual(check.proof_order(linux, 'LinuxEof'), ('Contract', 'Capped', 'LinuxRead', 'LinuxEof'))
        self.assertEqual(check.proof_order(mac, 'Packet'), ('Contract', 'Packet'))
        for target in (mac, linux):
            for _, _, _, _, mod, _ in controls.cases_for(target):
                order = check.proof_order(target, mod)
                self.assertEqual(order[-1], mod)
                ready = {'Aeneas', 'Blake3', 'Checked', 'B3sum.Funs'}
                for m in order:
                    imports = re.findall(r'^(?:public )?import ([\w.]+)', (VER / f'{m}.lean').read_text(), re.M)
                    self.assertTrue(set(imports) <= ready)
                    ready.add(m)

    def test_ci_and_docs_match_the_suite(self):
        ci = (ROOT / '.github/workflows/ci.yml').read_text().split('  verify_lean:', 1)[1]
        self.assertIn('python3 tools/verify/test_verify.py', ci)
        self.assertIn('python3 tools/verify/run.py --jobs 3 --controls', ci)
        target = 'x86_64-unknown-linux-gnu'
        self.assertIn(f'{len(controls.cases_for(target))} fault controls', ci)
        for file in (ROOT / 'README.md', VER / 'README.md', ROOT / 'QUALITY.md'):
            text = file.read_text()
            self.assertIn(f'{len(check.CLAIMS)} claims', text)
            self.assertIn(f'{len(controls.CONTROLS)} planted', text)
            self.assertIn(f'{len(check.claims_for(target))} claims', text)
            self.assertIn(f'{len(controls.cases_for(target))} planted', text)

    def test_no_sorry_or_axiom_in_proofs(self):
        for p in sorted(VER.rglob('*.lean')):
            if p.parent.name == 'spec':
                continue
            body = p.read_text()
            self.assertNotRegex(body, r'\b(?:sorry|sorryAx|admit|native_decide|run_cmd|Lean\.ofReduceBool)\b', str(p))
            self.assertNotRegex(body, r'(?m)^\s*(?:axiom|opaque|unsafe|#exit)\b|debug\.skipKernelTC', str(p))

    def test_controls_match_unique_source_lines(self):
        names = set()
        modules = set()
        profiles = set()
        self.assertEqual(len(controls.cases_for('aarch64-apple-darwin')), 42)
        for name, rel, old, new, mod, prof in controls.cases_for('x86_64-unknown-linux-gnu'):
            self.assertNotIn(name, names)
            names.add(name)
            self.assertIn(mod, check.MODULES + check.LINUX_MODULES)
            self.assertEqual(mod in check.LINUX_MODULES, name in {c[0] for c in controls.LINUX_CONTROLS})
            self.assertIn(prof, ('dev', 'release'))
            self.assertNotEqual(old, new)
            modules.add(mod)
            profiles.add(prof)
            src = (ROOT / rel).read_text()
            self.assertEqual(src.count(old), 1, f'{name} in {rel}')
        self.assertEqual(modules, {'Dispatch', 'Output', 'Check', 'Order', 'Outboard', 'Verdict', 'Emission',
                                   'Packet', 'Capped', 'Promote', 'LinuxRead', 'LinuxEof'})
        self.assertEqual(profiles, {'dev', 'release'})
        self.assertEqual(len(names), 46)

    def test_profile_drift_preserves_operands(self):
        dev = ('let i ← n + 1#usize\n' * 30 + 'let len1 ← len - i2\n'
               + 'let i2 ← i1 + val\nlet i4 ← i3 + val\nlet i3 ← i2 - filled\n'
               + 'let filled1 ← filled + n\n' * 3)
        rel = ('let i ← lift (Std.Usize.wrapping_add n 1#usize)\n' * 30
               + 'let len1 ← lift (Std.U64.wrapping_sub len i2)\n'
               + 'let i2 ← lift (Std.U64.wrapping_add i1 val)\nlet i4 ← lift (Std.U64.wrapping_add i3 val)\n'
               + 'let i3 ← lift (Std.Usize.wrapping_sub i2 filled)\n'
               + 'let filled1 ← lift (Std.Usize.wrapping_add filled n)\n' * 3)
        mac, linux = 'aarch64-apple-darwin', 'x86_64-unknown-linux-gnu'
        with tempfile.TemporaryDirectory() as d:
            a, b = Path(d) / 'dev', Path(d) / 'release'
            for folder, text in ((a, dev), (b, rel)):
                dst = folder / 'gen/B3sum'
                dst.mkdir(parents=True)
                (dst / 'Types.lean').write_text('same')
                (dst / 'Funs.lean').write_text(text)
            delta = check.check_profile_delta(a, b, mac)
            self.assertEqual(delta['release_wrapping_ops'], 37)
            with self.assertRaises(AssertionError):
                check.check_profile_delta(a, b, linux)
            for old, new in [('wrapping_add', 'wrapping_sub'), (' n ', ' k '),
                             ('1#usize', '2#usize'), ('U64.', 'Usize.'), ('i2', 'i1'), ('lift', 'massert')]:
                with self.subTest(old=old), self.assertRaises(AssertionError):
                    (b / 'gen/B3sum/Funs.lean').write_text(rel.replace(old, new, 1))
                    check.check_profile_delta(a, b, mac)
            probe = 'let at1 ← lift (Std.Usize.wrapping_add «at» i)\n' * 2
            (a / 'gen/B3sum/Funs.lean').write_text(dev + 'let at1 ← «at» + i\n' * 2)
            (b / 'gen/B3sum/Funs.lean').write_text(rel + probe)
            self.assertEqual(check.check_profile_delta(a, b, linux)['release_wrapping_ops'], 39)
            for old, new in [('«at»', 'at'), ('Usize.wrapping_add «at»', 'U64.wrapping_add «at»'),
                             ('filled n', 'i n'), ('U64.wrapping_add i3', 'Usize.wrapping_add i3')]:
                (b / 'gen/B3sum/Funs.lean').write_text((rel + probe).replace(old, new, 1))
                with self.assertRaises(AssertionError):
                    check.check_profile_delta(a, b, linux)

    def test_llbc_identity(self):
        with tempfile.TemporaryDirectory() as d:
            src = Path(d)
            doc = src / 'out.llbc'
            (src / 'src').mkdir()
            files = []
            for f in ('main', 'file_end', 'output', 'check', 'args', 'outboard', 'win_glob'):
                name = f'src/{f}.rs'
                (src / name).write_text(f)
                files.append(dict(name={'Local': name}, contents=f, crate_name='b3sum'))
            target = {'key': 'verified', 'value': {'target_pointer_size': 8, 'is_little_endian': True}}
            checked = dict(ub_checks=False, overflow_checks=False, contract_checks=False)
            body = dict(crate_name='b3sum', preset='Aeneas', files=files,
                        target_information=[target], runtime_checks=checked)
            doc.write_text(json.dumps(dict(charon_version=check.CHARON, has_errors=False, translated=body)))
            check.check_llbc(doc, 'verified', 'release', src)
            with self.assertRaises(AssertionError):
                check.check_llbc(doc, 'verified', 'dev', src)
            with self.assertRaises(AssertionError):
                check.check_llbc(doc, 'other', 'release', src)
            (src / 'src/check.rs').write_text('changed')
            with self.assertRaises(AssertionError):
                check.check_llbc(doc, 'verified', 'release', src)

    def test_binder_only_qualifies_the_two_calls(self):
        raw = ('namespace b3sum_api\ndef output.for_each_output_block_loop (output : Unit) :=\n'
               '      output.for_each_output_block_loop.body output\n  output.for_each_output_block_loop output\n')
        text = check.bind_funs(raw)
        self.assertEqual(text.count('b3sum_api.output.'), 2)
        self.assertIn('def output.for_each_output_block_loop (output : Unit)', text)
        for bad in (raw + '  output.for_each_output_block_loop output\n', raw.replace('      output.', '   output.'),
                    raw.replace('def output.', 'def b3sum_api.output.'), raw + raw):
            with self.assertRaises(AssertionError):
                check.bind_funs(bad)

    def test_reader_writeback_shapes(self):
        raw = ('read := Mut0R.Insts.AllocIoReadRead.read readReadInst\n'
               'let (r, hasher2, file1) ← update_from_counted (Mut0R.Insts.AllocIoReadRead\n'
               '  std.fs.File.Insts.AllocIoReadRead) hasher1 file\n'
               'let (r, hasher2, _) ← update_from_counted (Mut0R.Insts.AllocIoReadRead\n'
               '  file_end.PreadReader.Insts.AllocIoReadRead) hasher1 reader\n')
        check.check_readers(raw)
        for bad in (raw + raw, raw.replace(', file1', ''), raw.replace('PreadReader', 'Other'),
                    raw.replace('readReadInst', 'other'), raw.replace('hasher1 file', 'hasher1 reader')):
            with self.assertRaises(AssertionError):
                check.check_readers(bad)

    def test_controls_need_a_proof_failure_not_a_failed_run(self):
        err = 'Verdict.lean:60:20: error: Type mismatch'
        lint = 'Verdict.lean:22:11: error: This simp argument is unused:'
        def evidence(text, rc=1, module='Verdict'):
            return controls.proof_error(check.LeanFailure(module, rc, text), 'Verdict')
        self.assertEqual(evidence(lint + '\n' + err), err)
        self.assertTrue(evidence('/home/timeout-project/' + err))
        self.assertTrue(evidence(err + '\n  core.io.error.ErrorKind.Interrupted'))
        for bad in ('error: unrelated', 'lean: error(compiler): unexpected', 'interrupted',
                    'Verdict.lean:8:1: error: unexpected token', 'Verdict.lean:18:1: error(unknown): unsupported',
                    'maximum number of steps', 'excessive memory consumption', 'deep recursion'):
            self.assertIsNone(evidence(err + '\n' + bad))
            self.assertIsNone(evidence(bad + '\n' + err))
        for rc in (0, -9, 2, 124, 137):
            self.assertIsNone(evidence(err, rc))
        self.assertIsNone(evidence(err, module='B3sum/Funs'))
        for invalid in (lint, 'Other' + err, 'error: unsolved goals', 'Unknown identifier'):
            self.assertIsNone(evidence(invalid))
        for bad in ('deterministic timeout', 'maximum recursion depth', 'maximum number of heartbeats',
                    'stack overflow', 'out of memory', 'unknown identifier', 'failed to synthesize',
                    'object file missing', 'A.lean:10:20: error: Type mismatch'):
            self.assertIsNone(evidence(err + '\n' + bad))
            self.assertIsNone(evidence(bad + '\n' + err))

    def test_input_controls_require_the_expected_goal(self):
        names = {name for name, _, _, _, m, _ in controls.cases_for('x86_64-unknown-linux-gnu')
                 if m in {'Packet', 'Capped', 'Promote', 'LinuxRead', 'LinuxEof'}}
        self.assertEqual(set(controls.INPUT_GOALS), names)
        line = 'Packet.lean:10:5: error: unsolved goals'
        for name, (a, b) in controls.INPUT_GOALS.items():
            with self.subTest(name=name):
                head = line + '\nh : ErrorKind.WouldBlock\n'
                controls.require_input_goal(name, line, head + f'⊢ {a} =\n  {b}')
                for bad in (f'⊢ {a}', f'{a}\n⊢ {b}', f'⊢ {b}\n{line}\n⊢ {a}', f'{a} = {b}'):
                    with self.assertRaises(AssertionError):
                        controls.require_input_goal(name, line, head + bad)
        with self.assertRaises(AssertionError):
            a, b = controls.INPUT_GOALS['packet_retry_wrong_error']
            controls.require_input_goal('packet_retry_wrong_error', line, line + f'\n⊢ {a} = {b}')

    def test_fail_closed_cli(self):
        for script in ('check.py', 'controls.py', 'run.py'):
            cmd = [sys.executable, '-I', '-B']
            p = subprocess.run(cmd + ['-O', VER / script, '--help'], capture_output=True, text=True, timeout=10)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn('assertions', p.stderr)
            args = ['--out-dir', ROOT] if script == 'run.py' else [ROOT]
            p = subprocess.run(cmd + [VER / script, *args], capture_output=True, text=True, timeout=10)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn('outside the repository', p.stderr)
        with tempfile.TemporaryDirectory() as temp:
            link = Path(temp) / 'link'
            link.symlink_to(VER, target_is_directory=True)
            with self.assertRaises(ValueError):
                run.outside_repo(link / 'bad')
            with self.assertRaises(FileExistsError):
                run.fresh_dir(Path(temp), 'fresh')
            self.assertTrue(link.is_symlink())

    def test_both_profiles_and_controls_in_one_command(self):
        with tempfile.TemporaryDirectory() as temp, patch.dict(os.environ, {
            'AEB': '/tools/backends/lean', 'LEANBIN': '/bin', 'CARGO_HOME': '/cargo',
        }), patch.object(run.subprocess, 'run') as spawn, patch('builtins.print'):
            folder = Path(temp).resolve() / 'evidence'
            run.main(['--use-env-tools', '--jobs', '1', '--controls', '--target', 'fixture', '--out-dir', str(folder)])
            positive, negative = spawn.call_args_list
            for call, script in ((positive, 'check.py'), (negative, 'controls.py')):
                self.assertTrue(call.kwargs['check'])
                cmd = call.args[0]
                self.assertIn(str(VER / script), cmd)
                self.assertEqual(cmd[cmd.index('--target') + 1], 'fixture')
            cmd = negative.args[0]
            self.assertEqual(cmd[cmd.index('--jobs') + 1], '1')
            self.assertEqual(cmd[cmd.index('--baseline') + 1], str(folder / 'check'))
            self.assertNotIn('--discard', cmd)
            run.main(['--use-env-tools', '--controls', '--out-dir', str(folder.parent / 'compact'), '--compact'])
            self.assertIn('--discard', spawn.call_args_list[-1].args[0])

    def test_compact_requires_controls_and_a_fresh_destination(self):
        for args in ([], ['--controls'], ['--out-dir', 'unused']):
            p = subprocess.run([sys.executable, '-IB', VER / 'run.py', '--compact', *args],
                               capture_output=True, text=True, timeout=10)
            self.assertEqual(p.returncode, 2)
            self.assertIn('--compact requires', p.stderr)

    def test_serial_scheduler_disposes_before_next_and_stops_on_failure(self):
        cases = controls.CONTROLS[:3]
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            called = []
            def trial(case, target, work, *_):
                self.assertEqual(target, 'fixture')
                called.append(case[0])
                if len(called) == 2:
                    self.assertFalse((root / called[0]).exists())
                    self.assertEqual((root / (called[0] + '.log')).read_bytes(), b'rejected')
                    raise AssertionError('second failed')
                obj = work / case[0] / 'out' / case[5]
                obj.mkdir(parents=True)
                (obj / (case[4] + '.log')).write_bytes(b'rejected')
                return {'name': case[0], 'profile': case[5], 'rejected_in': case[4]}
            with patch.object(controls, 'CONTROLS', cases), patch.object(controls, 'run_control', trial):
                with self.assertRaisesRegex(AssertionError, 'second failed'):
                    controls.run_cases(root, 'fixture', {}, root, root, root, jobs=1, discard=True)
            self.assertEqual(called, [cases[0][0], cases[1][0]])

    def test_proof_env_strips_ambient_overrides(self):
        dirty = {
            'PATH': '/usr/bin',
            'RUSTFLAGS': '-C opt-level=0',
            'LEAN_PATH': '/bad',
            'CARGO_PROFILE_RELEASE_OPT_LEVEL': '0',
            'CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS': '-g',
            'HOME': '/tmp/home',
        }
        cleaned = run.proof_env(dirty, Path('/aeneas'), Path('/lean/bin'), Path('/cargo'))
        for bad in ('RUSTFLAGS', 'LEAN_PATH', 'CARGO_PROFILE_RELEASE_OPT_LEVEL', 'CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS'):
            self.assertNotIn(bad, cleaned)
        self.assertEqual(cleaned['RUSTUP_TOOLCHAIN'], run.RUST_TOOLCHAIN)
        self.assertEqual(cleaned['HOME'], '/tmp/home')


if __name__ == '__main__':
    unittest.main()
