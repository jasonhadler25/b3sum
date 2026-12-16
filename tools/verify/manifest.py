"""The independent read_check_line_bounded slice, including its two callbacks.

Same profile, Cargo inputs, tools, export and kernel replays as the main
application. The generated FlowCheck compares plans from the on-disk LLBC.
"""
from hashlib import sha256
import json
from pathlib import Path
import re

import certificate
import locked
import manifest_lower as lower


ROOTS = ('crate::check::read_check_line_bounded', 'crate::check::MAX_CHECK_LINE_BYTES')
FLOW = ('Manifest/Flow', 'Manifest/FlowCheck')
API = ('Manifest/TypesExternal', 'Manifest/Types', 'Manifest/FunsExternal', 'Manifest/Funs')
PROOFS = ('Manifest/Scan', 'Manifest/Step', 'Manifest/Trace', 'Manifest/Replay',
          'Manifest/Record', 'Manifest/Stream', 'Manifest/Progress')
CLAIMS = ('LineFlow.checked', *('B3sumVerify.Line.' + name for name in (
    'limit', 'Cut.exists', 'Cut.bounds', 'delimiter', 'successor', 'scanned', 'empty', 'error', 'request',
    'history', 'storage', 'whole', 'replay', 'accepted', 'of_history', 'exact', 'History.account',
    'record', 'text', 'fatal', 'returns', 'resumes', 'available', 'arbitrary_chunks', 'at_limit',
)))
DEFINITIONS = (
    'LineFlow.original', 'LineFlow.factored', 'LineFlow.Program.round', 'LineFlow.Code.expand', 'LineFlow.Tree.valid',
    certificate.CAP, certificate.LINE, *certificate.LINE_CALLS,
    'B3sumVerify.Line.keep', 'B3sumVerify.Line.decoded', 'B3sumVerify.Line.bounded', 'B3sumVerify.Line.Stop.answer',
    'B3sumVerify.Line.frame', 'B3sumVerify.Line.suffix', 'B3sumVerify.Line.chunks', 'B3sumVerify.Line.standard',
)

TEMPLATES = {
    'TypesExternal_Template.lean': '69fa20ded89ab44aa36420dc64a5f140ab0b29c9baa9d8fc48c996d304a7d11f',
    'FunsExternal_Template.lean': 'f4cdbf18b9a09fdcdcb761a7fa7f16c4a7f6c1664fd9aeefc30eddcfa706f9ac',
}


def bind(funs: str) -> str:
    """The arbitrary error-kind service. No edits to terms or types."""
    start, extra = 'namespace manifest_api\n', 'variable [svc : Services]\n'
    assert funs.count(start) == 1 and extra not in funs
    bound = funs.replace(start, start + extra)
    assert bound.replace(extra, '') == funs
    return bound


def bind_types(types: str) -> str:
    """Aeneas generates the same global `instDiscriminantErrorIsize` and
    `instDiscriminantErrorKindIsize` for both namespaces. Do not generate
    the second unused pair. Retain both enums and every constructor.
    """
    before = ('@[discriminant isize, rust_type "core::io::error::ErrorKind"]\n'
              'inductive core.io.error.ErrorKind where',
              '@[discriminant isize]\ninductive err.Error where')
    after = ('@[rust_type "core::io::error::ErrorKind"]\ninductive core.io.error.ErrorKind where',
             'inductive err.Error where')
    assert types.count('discriminant') == 2
    bound = types
    for src, dst in zip(before, after, strict=True):
        assert bound.count(src) == 1
        bound = bound.replace(src, dst)
    assert bound.replace(after[0], before[0]).replace(after[1], before[1]) == types
    return bound


def methods(raw: Path):
    data = json.loads((raw / 'translation.json').read_bytes())
    assert (data['crate'], data['charon_version'], data['aeneas_version']) == (
        'b3sum', '0.1.341', 'nightly-2026.12.12-b89ab1e')
    funs = [f for f in data['functions'] if f['is_local']]
    cap, = [f for f in data['globals'] if f['is_local']]
    assert (cap['rust_name'], cap['lean_name']) == ('b3sum::check::MAX_CHECK_LINE_BYTES', certificate.CAP)
    expected = [certificate.LINE + suffix for suffix in (
        '.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once',
        '.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut',
        '.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once', '_loop.body', '_loop', '',
    )]
    assert [f['lean_name'] for f in funs] == expected
    for f in (*funs, cap):
        assert f['lean_file'] == 'Funs.lean' and f['source']['file'] == 'src/check.rs'
    for f in funs:
        assert not f['is_opaque'] and f['rust_name'].split('::{')[0] == lower.READER
    return [*expected, certificate.CAP]


def profile_delta(dev: Path, release: Path):
    assert (dev / 'Types.lean').read_bytes() == (release / 'Types.lean').read_bytes()
    checked, wrapping = [(d / 'Funs.lean').read_text() for d in (dev, release)]
    assert 'wrapping_' not in checked and wrapping.count('wrapping_') == 2
    for expr, normal in (
            ('ok (Std.Usize.wrapping_add tupled_args 1#usize)', 'tupled_args + 1#usize'),
            ('lift (Std.Usize.wrapping_sub max_bytes i2)', 'max_bytes - i2')):
        assert wrapping.count(expr) == checked.count(normal) == 1
        wrapping = wrapping.replace(expr, normal)
    assert checked == wrapping, 'reader changed outside the two arithmetic sites'
    return {'release_wraps': 2}


def stage(w: Path, inputs: dict, flow: dict, *, write: bool):
    src = w / 'Manifest'
    raw, gen = src / 'raw', w / 'gen/Manifest'
    assert inputs.keys() == {'src/main.rs', 'src/check.rs', 'src/err.rs'}
    funs, types = [(raw / (name + '.lean')).read_text() for name in ('Funs', 'Types')]
    clean = locked.complete((src / 'aeneas.log').read_text(), funs + types)
    # The literal-only formatting model never receives dynamic arguments.
    calls = re.findall(r'core\.fmt\.Arguments\.from_str\s+\(toStr "[^"\\]*"\)', clean)
    assert len(calls) == clean.count('toStr') == clean.count('core.fmt.Arguments.') == clean.count('alloc.fmt.format')
    assert len(calls) in (1, 2)  # one on controls suppressing a record error
    assert 'discriminant' not in funs.lower(), 'review enum cast'
    hashes = {}
    for key, text in (('Types', bind_types(types)), ('Funs', bind(funs))):
        path = gen / (key + '.lean')
        if write:
            with path.open('xb') as f:
                f.write(text.encode())
        assert path.read_bytes() == text.encode()
        hashes[key] = sha256(text.encode()).hexdigest()
    return dict(inputs=inputs, flow=flow, methods=methods(raw), templates=locked.templates(raw, TEMPLATES),
                generated=hashes)


def check_record(w: Path, root: Path, receipt: dict, target: str, prof: str):
    original = w / 'Manifest/manifest.llbc'
    inputs = locked.source_inputs(original, root, target, prof, 'b3sum')
    proof, flow = lower.validate(original, w / 'Manifest/adapted/manifest.llbc', receipt['flow']['widths'])
    assert (w / 'gen/Manifest/FlowCheck.lean').read_bytes() == proof.encode()
    assert receipt == stage(w, inputs, flow, write=False)
