"""Completeness and pinning unit tests for b3sum's Lean 4 verification suite."""
from hashlib import sha256
from pathlib import Path
import re
import sys
import unittest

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

    def test_no_sorry_or_axiom_in_proofs(self):
        for p in sorted(VER.rglob('*.lean')):
            if p.parent.name == 'spec':
                continue
            body = p.read_text()
            self.assertNotRegex(body, r'\bsorry\b', f'found sorry in {p}')
            self.assertNotRegex(body, r'^\s*axiom\b', f'found custom axiom in {p}')

    def test_controls_match_unique_source_lines(self):
        names = set()
        modules = set()
        profiles = set()
        for name, rel, old, new, mod, prof in controls.CONTROLS:
            self.assertNotIn(name, names)
            names.add(name)
            self.assertIn(mod, check.MODULES)
            self.assertIn(prof, ('dev', 'release'))
            self.assertNotEqual(old, new)
            modules.add(mod)
            profiles.add(prof)
            src = (ROOT / rel).read_text()
            self.assertEqual(src.count(old), 1, f'{name} in {rel}')
        self.assertEqual(modules, {'Dispatch', 'Output', 'Check', 'Order', 'Outboard'})
        self.assertEqual(profiles, {'dev', 'release'})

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
