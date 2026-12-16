"""Run the actual host b3sum against the proved Lean byte specification.

This is differential testing, not a premise or a theorem about a binary.
On a cross-target extraction the recorded CLI target is still the host.
"""
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import subprocess
import tempfile

from run import file_sha256

SIZES = ((0, 0), (0, 32), (1, 1), (63, 31), (64, 32), (65, 17), (1023, 32), (1024, 23), (1025, 32), (2049, 32))
# Official unkeyed empty-input digest, independent of the two computations.
EMPTY = bytes.fromhex('af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262')
MODES = ((), ('--keyed',), ('--derive-key', 'b3sum output example'))
FORMATS = (('--raw',), ('--no-names',), (), ('--tag',))


def matrix(text: str):
    """Fixed coverage, including order, not a count of lines alone."""
    cases = product(SIZES, range(len(MODES)), range(len(FORMATS)))
    for line, ((size, length), mode, fmt) in zip(text.splitlines(), cases, strict=True):
        row = json.loads(line)
        assert row[:4] == [size, length, mode, fmt] and len(row) == 5, 'wrong example'
        assert isinstance(row[4], list) and all(type(b) is int and 0 <= b <= 255 for b in row[4])
        data = bytes(row[4])
        if (size, length, mode, fmt) == (0, 32, 0, 0):
            assert data == EMPTY, 'empty digest mismatch'
        yield size, length, mode, fmt, data


def compare(binary: Path, text: str, work: Path, env: dict) -> int:
    count = 0
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        for n, length, mode, fmt, expected in matrix(text):
            name = 'line\nbreak\\file' if n % 2 else 'sample'
            (Path(tmp) / name).write_bytes(bytes(i % 251 for i in range(n)))
            args = [binary, '--num-threads', '1', *MODES[mode], *FORMATS[fmt], '--length', str(length), name]
            # Public example key bytes, not user input.
            key = bytes(range(32)) if mode == 1 else b''
            p = subprocess.run(args, cwd=tmp, env=dict(env, HOME=tmp), input=key, capture_output=True, timeout=15)
            assert p.returncode == 0 and not p.stderr, (args[1:], p.returncode, p.stderr[:512])
            assert p.stdout == expected, (n, length, mode, fmt, p.stdout, expected)
            count += 1
    return count


def candidates(text: str) -> list[bytes]:
    """Independent 32-byte cases and answers for the Lean integer expression."""
    bits = [()] + [(i,) for i in range(256)] + list(combinations(range(0, 256, 64), 2))
    inputs = []
    for changes, line in zip(bits, text.splitlines(), strict=True):
        candidate = bytearray(EMPTY)
        for bit in changes:
            candidate[bit // 8] ^= 1 << (bit % 8)
        row, accepted = json.loads(line)
        assert row == list(candidate) and all(type(b) is int for b in row)
        assert accepted is (not changes), f'wrong comparison: {changes}'
        inputs.append(bytes(candidate))
    return inputs


def checkfile(binary: Path, text: str, work: Path, env: dict) -> int:
    inputs = candidates(text)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        (Path(tmp) / 'empty').write_bytes(b'')
        for rows in (inputs[:1], inputs):
            (Path(tmp) / 'sums').write_text(''.join(d.hex() + '  empty\n' for d in rows))
            errors = len(rows) - 1
            warning = f'b3sum: WARNING: {errors} computed checksums did NOT match\n'.encode() if errors else b''
            for quiet in ([], ['--quiet']):
                args = [binary, '--check', *quiet, 'sums']
                p = subprocess.run(args, cwd=tmp, env=dict(env, HOME=tmp), stdin=subprocess.DEVNULL,
                                   capture_output=True, timeout=30)
                assert p.returncode == int(bool(errors)) and p.stderr == warning, (p.returncode, p.stderr[:512])
                assert p.stdout == (b'' if quiet else b'empty: OK\n') + b'empty: FAILED\n' * errors
    return len(inputs)


def record_cases():
    """Independent CLI checks of what_does_check_do.md rule 5. An in-range
    run of x's should reach the *parser*, not the oversize error. Always
    observe the following named success where there is a second record.
    """
    header = EMPTY.hex().encode() + b'  '
    first, second = header + b'a', header + b'b'
    a, b = b'a: OK\n', b'b: OK\n'
    warning = b'\nb3sum: WARNING: 1 computed checksum did NOT match\n'
    syntax = b'b3sum: Invalid check line format' + warning
    large = b'b3sum: Check line exceeds maximum length' + warning
    invalid = b'b3sum: Invalid UTF-8 in check line' + warning
    yield 'empty', b'', b'', b'b3sum: sums: no checksum entries\n'
    yield 'final', first, a, b''
    yield 'pair', first + b'\r\n' + second + b'\n', a + b, b''
    yield 'bare-lf', b'\n' + second, b, b'b3sum: Empty line' + warning
    yield 'invalid', first + b'\n\xff\n' + second, a + b, invalid
    yield 'incomplete', first + b'\n\xe2\x82', a, invalid
    # First byte of the file name at offset 65535, continuation bytes
    # beyond it. No assumption about the OS actually splitting a read.
    pad = b'x' * (65534 - len(header)) + b'\n'
    yield 'utf8-64k', pad + header + '€\n'.encode(), '€: OK\n'.encode(), syntax
    for label, length, diagnostic in [('below', 1048575, syntax), ('exact', 1048576, syntax), ('over', 1048577, large)]:
        yield label, b'x' * (length - 1) + b'\n' + second, b, diagnostic
    yield 'eof-exact', b'x' * 1048576, b'', syntax
    yield 'eof-over', b'x' * 1048577, b'', large
    yield 'invalid-over', b'\xff' + b'x' * 1048575 + b'\n' + second, b, large


def records(binary: Path, work: Path, env: dict) -> list:
    results = []
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        for name in ('a', 'b', '€'):
            (Path(tmp) / name).write_bytes(b'')
        for label, data, out, err in record_cases():
            (Path(tmp) / 'sums').write_bytes(data)
            p = subprocess.run([binary, '--num-threads', '1', '--check', 'sums'], cwd=tmp,
                               env=dict(env, HOME=tmp), stdin=subprocess.DEVNULL, capture_output=True, timeout=30)
            assert (p.returncode, p.stdout, p.stderr) == (int(bool(err)), out, err), (
                label, p.returncode, p.stdout[:200], p.stderr[:200])
            results.append([label, len(data), sha256(data).hexdigest(), p.returncode, out.decode(), err.decode()])
    return results


def verify(run, host: str, target: str, prof: str, root: Path, w: Path, leanbin: Path, env: dict) -> dict:
    script = root / 'tools/verify/fixtures/Compare.lean'
    rows = run([leanbin / 'lean', '-DwarningAsError=true', '--run', script], cwd=w,
               env=env, out=w / 'examples.log', timeout=120)
    equality = run([leanbin / 'lean', '-DwarningAsError=true', '--run', script.with_name('Equal.lean')],
                   cwd=w, env=env, out=w / 'equality.log', timeout=120)
    # A separate host build, not a Charon target directory or a binary
    # installed on the system. No build artifacts inside the checkout.
    with tempfile.TemporaryDirectory(dir=w) as cargo:
        cmd = ['cargo', 'build', '--offline', '--locked', '--bin', 'b3sum', '--target', host]
        if prof == 'release':
            cmd.append('--release')
        run(cmd, cwd=root, env=dict(env, CARGO_TARGET_DIR=cargo), out=w / 'cli-build.log', timeout=240)
        binary = Path(cargo) / host / ('debug' if prof == 'dev' else 'release') / 'b3sum'
        digest = file_sha256(binary)
        count = compare(binary, rows, w, env)
        matches = checkfile(binary, equality, w, env)
        framed = records(binary, w, env)
        assert len(framed) == len({row[0] for row in framed}) == 13, 'incomplete framing checks'
        transcript = json.dumps(framed, indent=2).encode() + b'\n'
        (w / 'records.json').write_bytes(transcript)
        if prof == 'release' and host == target:
            binary.rename(w / 'tested-cli')
    return {'cli_sha256': digest,
            'examples': {'host': host, 'rows': count, 'sha256': sha256(rows.encode()).hexdigest(),
                         'check_rows': matches, 'check_sha256': sha256(equality.encode()).hexdigest(),
                         'record_rows': len(framed), 'record_sha256': sha256(transcript).hexdigest()}}
