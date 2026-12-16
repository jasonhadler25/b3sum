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


# (actual local file, on-wire name, escape marker). The names are fixed
# here; no path or expected answer comes from the generated fixture.
NAMES = (
    (' leading  and trailing ', ' leading  and trailing ', False),
    ('q) = r  (€', 'q) = r  (€', False),
    (r'plain\path', r'plain\path', False),
    ('BLAKE3 (two) =  ok)', 'BLAKE3 (two) =  ok)', False),
    ('line\nbreak', r'line\nbreak', True),
    (r'back\slash', r'back\\slash', True),
    ('tab\tx end', r'tab\tx\x20end', True),
    ('money€', r'money\u{20ac}', True),
)
ABC = '6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85'


def valid_lines(text: str):
    """Both text formats and all four line endings, including EOF alone.
    Treat two spaces as bytes, never as interchangeable whitespace.
    """
    cases = product(range(len(NAMES)), (False, True), (False, True), (False, True))
    for line, (i, bsd, cr, lf) in zip(text.splitlines(), cases, strict=True):
        index, tagged, carriage, newline, data = json.loads(line)
        assert type(index) is int and index == i and tagged is bsd and carriage is cr and newline is lf
        assert isinstance(data, list) and all(type(x) is int for x in data)
        _, path, marked = NAMES[i]
        digest = ABC if i % 2 else EMPTY.hex()
        mark = '\\' if marked else ''
        fields = f'BLAKE3 ({path}) = {digest}' if bsd else f'{digest}  {path}'
        assert bytes(data) == (mark + fields + '\r' * cr + '\n' * lf).encode(), (i, bsd, cr, lf)
        yield f'name-{i}-{int(bsd)}{int(cr)}{int(lf)}', bytes(data), (mark + path + ': OK\n').encode(), b''


def invalid_lines():
    """Malformed records. Check the reason for rejection too: simply
    trying to open the wrong file and failing must not pass this check.
    The examples exercise the compiled decoder in addition to the source proof.
    """
    h = EMPTY.hex()
    length = 'Invalid hash length'
    bad = 'Invalid hex'
    form = 'Invalid check line format'
    empty = 'empty file path'
    null = 'Null character in path'
    utf = 'Unicode replacement character in path'
    escape = 'Invalid backslash escape'
    hazard = 'Control or bidirectional character in check line'
    raw, marked = h + '  ', '\\' + h + '  '
    rows = [
        ('short', h[:-1] + '  a', length), ('long', h + '0  a', length),
        ('utf8-size', h[:-1] + 'ß  a', length), ('upper-first', 'A' + h[1:] + '  a', bad),
        ('bad-low', h[:1] + 'g' + h[2:] + '  a', bad), ('upper-last', h[:-1] + 'F  a', bad),
        ('non-ascii', h[:-2] + 'ß  a', bad), ('gnu', h + ' *a', form),
        ('tag', 'BLAKE2 (a) = ' + h, form), ('delimiter', 'BLAKE3 (a) : ' + h, form),
        ('empty-gnu', raw, empty), ('empty-tagged', 'BLAKE3 () = ' + h, empty), ('empty-marked', marked, empty),
        ('nul', raw + 'a\0x', null), ('replacement', raw + 'a\ufffd', utf),
        ('decoded-nul', marked + r'a\x00', null), ('decoded-replacement', marked + r'a\u{fffd}', utf),
        ('zero-codepoint', marked + r'a\u{0}', null), ('unknown-escape', marked + r'a\y', escape),
        ('surrogate', marked + r'a\u{d800}', escape), ('out-of-range', marked + r'a\u{110000}', escape),
        ('cr-cr-lf', raw + 'a\r\r\n', hazard),
    ]
    for cp in [1, 9, 27, 31, 127, 128, 159, 0x61C, 0x200E, 0x200F, 0x202A, 0x202E, 0x2066, 0x2069]:
        rows.append((f'raw-{cp:04x}', raw + 'x' + chr(cp) + 'y', hazard))
    for label, data, error in rows:
        yield label, data.encode(), b'', f'b3sum: {error}\nb3sum: WARNING: 1 computed checksum did NOT match\n'.encode()


def records(binary: Path, work: Path, env: dict) -> list:
    return transcripts(binary, work, env, {k: b'' for k in ('a', 'b', '€')}, record_cases())


def grammar(binary: Path, text: str, work: Path, env: dict) -> list:
    files = {path: b'abc' if i % 2 else b'' for i, (path, _, _) in enumerate(NAMES)}
    files['a'] = b''
    return transcripts(binary, work, env, files, [*valid_lines(text), *invalid_lines()])


def transcripts(binary: Path, work: Path, env: dict, files: dict, cases) -> list:
    results = []
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        for name, content in files.items():
            (Path(tmp) / name).write_bytes(content)
        for label, data, out, err in cases:
            (Path(tmp) / 'sums').write_bytes(data)
            p = subprocess.run([binary, '--num-threads', '1', '--check', 'sums'], cwd=tmp,
                               env=dict(env, HOME=tmp), stdin=subprocess.DEVNULL, capture_output=True, timeout=30)
            assert (p.returncode, p.stdout, p.stderr) == (int(bool(err)), out, err), (
                label, p.returncode, p.stdout[:200], p.stderr[:200])
            results.append([label, len(data), sha256(data).hexdigest(), p.returncode, out.decode(), err.decode()])
    return results


# Canonical Unix spelling. All C0 except NUL, all C1, DEL, backslash,
# directional controls and their neighbours. Include literal escape-like
# text and adjacent controls. Never use the fixture to choose a file name.
POINTS = (*range(1, 33), 92, *range(126, 161), *range(0x61b, 0x61e), *range(0x200d, 0x2011),
          *range(0x2029, 0x2030), *range(0x2065, 0x206b), 0x20ac, 0xd7ff, 0xe000, 0x1f642, 0x10fffd, 0x10ffff)
ESCAPES = tuple(f'c{n}-{chr(n)}z' for n in POINTS) + (
    '  ', 'a) = b  c', '\\', r'\n', r'\x1b', r'\u{06ab}', 'BLAKE3 (\\\r\n) = ', '€\\x\t\n\r')


def escape_char(c):
    short = {'\\': r'\\', '\r': r'\r', '\n': r'\n', '\t': r'\t'}
    if c in short:
        return short[c]
    cp = ord(c)
    if cp < 32 or cp == 127:
        return f'\\x{cp:02x}'
    if 128 <= cp <= 159 or cp in (0x61c, 0x200e, 0x200f) or 0x202a <= cp <= 0x202e or 0x2066 <= cp <= 0x2069:
        return '\\u{' + format(cp, '04x') + '}'
    return c


def escape_vectors(text: str):
    cases = product((False, True), enumerate(ESCAPES))
    for line, (tag, (i, name)) in zip(text.splitlines(), cases, strict=True):
        bsd, index, flag, cost, raw, label, data = json.loads(line)
        for field in (raw, label, data):
            assert isinstance(field, list) and all(type(b) is int and 0 <= b <= 255 for b in field)
        shown = ''.join(map(escape_char, name))
        mark = '\\' if shown != name else ''
        h = ABC if i % 2 else EMPTY.hex()
        fields = f'BLAKE3 ({shown}) = {h}' if tag else f'{h}  {shown}'
        record = (mark + fields + '\n').encode()
        assert type(index) is type(cost) is int and index == i and bsd is tag and flag is bool(mark)
        assert bytes(raw) == name.encode() and bytes(label) == (mark + shown).encode()
        assert bytes(data) == record and len(record) == cost == len(label) + (77 if tag else 67)
        yield tag, name, record, bytes(label) + b': OK\n'


def alternate_names():
    """Other accepted spellings following a marker. Include the *whole*
    7-bit non-NUL range; slash is only used between fixed components.
    """
    for cp in range(1, 128):
        yield f'x{cp}-{chr(cp)}z', f'x{cp}-\\x{cp:02x}z'
    for cp in (1, 9, 10, 13, 32, 92, 127, 128, 159, 0x61c, 0x20ac, 0xd7ff, 0xe000, 0x1f642, 0x10fffd, 0x10ffff):
        for width in range(len(f'{cp:x}'), 7):
            stem = f'u{cp}-{width}Z'
            yield stem + chr(cp) + '!', stem + '\\u{' + format(cp, f'0{width}x') + '}!'
    yield from [('a\\n', r'a\x5cn'), ('b\\x41', r'b\u{5c}x41'), ('c€\t\r\n', r'c\u{20ac}\t\r\n'),
                ('d\u2069}tt', r'd\u{2069}}tt'), ('last\\\\', r'last\\\\'), ('g\rA', r'g\x0dA')]


def bad_escapes():
    bad = 'Invalid backslash escape'
    for cp in range(128, 256):
        yield f'p\\x{cp:02x}', bad
    for s in ('p\\', 'p\\€', r'p\q', r'p\X7f', r'p\x', r'p\x9', r'p\xFf', r'p\x1B', r'p\xG0', r'p\x0g',
              r'p\x€', r'p\x0ø', r'p\u', r'p\U{1f642}', r'p\u1', r'p\u{', r'p\u{1f642', r'p\u{}', r'p\u{0000001}',
              r'p\u{0000000}', r'p\u{20AC}', r'p\u{d800}', r'p\u{dbff}', r'p\u{dc00}', r'p\u{dfff}', r'p\u{110000}',
              r'p\u{ffffff}', r'p\u{{123}', r'p\u{€}', r'p\u{0€}', r'p\u{12x40}', r'p\u{12345g}', r'p\u{01}\n\u{fG}',
              r'p\x00\!', r'p\u{fffd}\u{110000}'):
        yield s, bad
    for s in (r'\x00', r'\u{000000}', r'\u{0}', r'\u{fffd}\x00'):
        yield s, 'Null character in path'
    for s in (r'\u{fffd}', r'\u{00fffd}'):
        yield s, 'Unicode replacement character in path'


def escapes(binary: Path, text: str, work: Path) -> list:
    # Three valid scalars are not portable filenames (EILSEQ on APFS).
    # Always check the same 204 Lean wires. In the CLI use these cases
    # with a trailing escaped NUL: the decoder must reach the post-check.
    def portable(name):
        return all(ord(c) not in (0x2065, 0xd7ff, 0x10ffff) for c in name)

    def line(s):
        return ('\\' + EMPTY.hex() + '  ' + s + '\n').encode()

    wires = list(escape_vectors(text))
    rows = [(tag, body, label) for tag, name, body, label in wires if portable(name)]
    aliases = [(name, s) for name, s in alternate_names() if portable(name)]
    other = [name for name in ESCAPES if not portable(name)] + [s for name, s in alternate_names() if not portable(name)]
    errors = [*bad_escapes(), *((s + r'\x00', 'Null character in path') for s in other)]
    assert (len(wires), len(rows), len(aliases), len(errors), len(other)) == (204, 198, 195, 176, 7)
    assert len({s for s, _ in errors}) == len(errors)
    events = []
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        d = Path(tmp)

        def put(name, content):
            assert name and '\0' not in name and name not in ('.', '..') and ('/' not in name or name == 'x47-/z')
            if '/' in name:
                (d / 'x47-').mkdir()
            with (d / name).open('xb') as f:
                f.write(content)

        def invoke(label, args, out, err=b''):
            p = subprocess.run([binary, '--num-threads', '1', *args], cwd=d,
                               env={'PATH': '/usr/bin:/bin', 'LC_ALL': 'C', 'HOME': tmp},
                               stdin=subprocess.DEVNULL, capture_output=True, timeout=30)
            assert p.returncode == int(bool(err)) and p.stdout == out and p.stderr == err, (label, p.returncode)
            events.append([label, p.returncode, sha256(out).hexdigest(), sha256(err).hexdigest()])

        def check(label, source, out, err=b''):
            (d / 'sums').write_bytes(source)
            invoke(label, ['--check', 'sums'], out, err)
            invoke(label + '-quiet', ['--check', '--quiet', 'sums'], b'', err)

        paths = []
        for i, name in enumerate(ESCAPES):
            if portable(name):
                put(name, b'abc' if i % 2 else b'')
                paths.append(name)
        for tag, fmt in [(False, 'gnu'), (True, 'bsd')]:
            source = b''.join(line for t, line, _ in rows if t is tag)
            out = b''.join(line for t, _, line in rows if t is tag)
            invoke('emit-' + fmt, [*(['--tag'] if tag else []), *paths], source)
            check(fmt, source, out)
        for name, _ in aliases:
            put(name, b'')
        check('aliases', b''.join(line(s) for _, s in aliases), ''.join('\\' + s + ': OK\n' for _, s in aliases).encode())
        # Rejection must identify the right stage, not the failure to
        # open a wrong path. Observe a subsequent good line as well.
        err = ''.join('b3sum: ' + msg + '\n' for _, msg in errors)
        err += f'b3sum: WARNING: {len(errors)} computed checksums did NOT match\n'
        last = aliases[-1][1]
        check('errors', b''.join(line(s) for s, _ in errors) + line(last), ('\\' + last + ': OK\n').encode(), err.encode())
    return events


def verify(run, host: str, target: str, prof: str, root: Path, w: Path, leanbin: Path, env: dict) -> dict:
    script = root / 'tools/verify/fixtures/Compare.lean'
    rows = run([leanbin / 'lean', '-DwarningAsError=true', '--run', script], cwd=w,
               env=env, out=w / 'examples.log', timeout=120)
    equality = run([leanbin / 'lean', '-DwarningAsError=true', '--run', script.with_name('Equal.lean')],
                   cwd=w, env=env, out=w / 'equality.log', timeout=120)
    wire = run([leanbin / 'lean', '-DwarningAsError=true', '--run', script.with_name('Grammar.lean')],
               cwd=w, env=env, out=w / 'grammar.log', timeout=120)
    packets = run([leanbin / 'lean', '-DwarningAsError=true', '--run', script.with_name('Escapes.lean')],
                  cwd=w, env=env, out=w / 'packets.log', timeout=120)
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
        parsed = grammar(binary, wire, w, env)
        assert len(parsed) == len({row[0] for row in parsed}) == 100, 'incomplete parser checks'
        checks = json.dumps(parsed, indent=2).encode() + b'\n'
        (w / 'parse.json').write_bytes(checks)
        events = escapes(binary, packets, w)
        assert len(events) == len({row[0] for row in events}) == 10, 'incomplete escape checks'
        results = json.dumps(events, indent=2).encode() + b'\n'
        (w / 'escapes.json').write_bytes(results)
        assert file_sha256(binary) == digest, 'host binary changed during comparisons'
        if prof == 'release' and host == target:
            binary.rename(w / 'tested-cli')
    return {'cli_sha256': digest,
            'examples': {'host': host, 'rows': count, 'sha256': sha256(rows.encode()).hexdigest(),
                         'check_rows': matches, 'check_sha256': sha256(equality.encode()).hexdigest(),
                         'record_rows': len(framed), 'record_sha256': sha256(transcript).hexdigest(),
                         'wire_sha256': sha256(wire.encode()).hexdigest(),
                         'packet_sha256': sha256(packets.encode()).hexdigest(),
                         'escape_runs': len(events), 'escape_sha256': sha256(results).hexdigest(),
                         'parse_rows': len(parsed), 'parse_sha256': sha256(checks).hexdigest()}}
