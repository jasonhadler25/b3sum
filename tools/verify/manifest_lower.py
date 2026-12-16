"""Delay the two identical normal exits until after the reader loan ends.

Pinned Aeneas cannot join the slice and vector loans across the two
capacity guards, nor join a returned str with the loop's reader state.
Factor the post-loop code, then distribute the whole remaining tail.
Keep the actual Err(e) return. Only the two normal breaks get a temporary
Ok(None) tag, built without calls, drops or an active reference.

Read back BOTH files. Check recovery of the original. Also export the two
statement/branch plans for a separate Lean control-flow check. This checks
order, not the borrow checker or the meaning of an LLBC operation.
"""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path

from output_lower import item, name, nodes


READER = 'b3sum::check::read_check_line_bounded'


def encode(data):
    return json.dumps(data, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


def unlabeled(data):
    # Only structured statement and block labels, never a place, type,
    # function, branch index or a source coordinate. No gotos in this slice.
    if isinstance(data, list):
        return [unlabeled(v) for v in data]
    if not isinstance(data, dict):
        return data
    label = set(data) in ({'id', 'span', 'statements'}, {'id', 'span', 'kind', 'comments_before'})
    return {k: unlabeled(v) for k, v in data.items() if not (k == 'id' and label)}


def tag(stmt):
    kind = stmt['kind']
    if isinstance(kind, str):
        return kind
    key, = kind
    return key


def arms(stmt):
    a, b = stmt['kind']['Switch']['branches']
    return a['statements'], b['statements']


def switches(seq):
    return [i for i, s in enumerate(seq) if tag(s) == 'Switch']


def method(doc):
    crate = doc['translated']
    decl = item(crate, 'fun_decls', READER)
    meta = decl['item_meta']
    assert meta['is_local'] and meta['opacity'] == 'Transparent'
    idx = meta['span']['Untagged']['data']['file_id']
    assert crate['files'][idx]['name'] == {'Local': 'src/check.rs'}
    body = decl['body']['Structured']
    code = body['body']['statements']
    pos, = [i for i, s in enumerate(code) if tag(s) == 'Loop']
    return body['locals']['locals'], code, pos, code[pos]['kind']['Loop']['statements']


def distribute(seq, index, n):
    tail = seq[index+1:index+1+n]
    assert n > 0 and len(tail) == n
    for a in arms(seq[index]):
        a.extend(deepcopy(tail))
    del seq[index+1:index+1+n]


def collect(seq, index, n):
    a, b = arms(seq[index])
    assert 0 < n <= min(len(a), len(b)) and encode(a[-n:]) == encode(b[-n:]), 'suffix drift'
    seq[index+1:index+1] = a[-n:]
    del a[-n:], b[-n:]


def enum(crate, ty, path, variants):
    adt = ty['Untagged']['Adt']
    decl = crate['type_decls'][adt['id']]
    assert name(decl) == path and not decl['item_meta']['is_local']
    arms = decl['kind']['Enum']
    assert [(a['name'], len(a['fields'])) for a in arms] == variants
    for i, arm in enumerate(arms):
        assert arm['id'] == i and arm['discriminant'] == {'Signed': ['Isize', str(i)]}
    return adt


def internal(doc, slot):
    """A fresh, initially dead local of the exact Option payload type.
    No reading the return place to construct this tag. Discriminate on
    the outer Result only. A real Ok write must replace it on every exit.
    """
    locals_, _, _, _ = method(doc)
    dest = locals_[0]
    assert dest['index'] == 0 and not dest['borrowck_constraints'] and dest['drop_flag_for'] is None
    crate = doc['translated']
    output = enum(crate, dest['ty'], 'core::result::Result', [('Ok', 1), ('Err', 1)])
    ty, _ = output['generics']['types']
    opt = enum(crate, ty, 'core::option::Option', [('None', 0), ('Some', 1)])
    tmp = {'kind': {'Local': slot}, 'ty': ty}
    ret = {'kind': {'Local': 0}, 'ty': dest['ty']}
    marker = [
        {'StorageLive': slot},
        {'Assign': [tmp, {'Aggregate': [{'Adt': [opt, 0, None]}, []]}]},
        {'Assign': [ret, {'Aggregate': [{'Adt': [output, 0, None]}, [{'Move': tmp}]]}]},
        {'StorageDead': slot},
    ]
    scalar = {'Untagged': {'Scalar': {'Integer': {'Signed': 'Isize'}}}}
    choices = [[{'Untagged': {'kind': {'Discriminant': [output, i]}, 'ty': scalar}}, i] for i in range(2)]
    test = {'scrutinee': {'Discriminant': ret}, 'branches': choices, 'fallback': None}
    return dest | {'index': slot, 'ty': ty}, marker, test


def exits(loop):
    _, eof, _, newline = switches(loop)
    for i in (eof, newline):
        done, = [arm for arm in arms(loop[i]) if arm]
        assert done[-1]['kind'] == {'Break': 0}
        yield done


def separate(doc):
    locals_, seq, i, loop = method(doc)
    a, b = exits(loop)
    close = a[-4:-1]
    assert [tag(s) for s in close] == ['StorageLive', 'Assign', 'Switch']
    assert encode(unlabeled(close)) == encode(unlabeled(b[-4:-1])), 'different finishes'
    local, mark, test = internal(doc, len(locals_))
    locals_.append(local)
    last = max(n['id'] for n in nodes(seq) if 'id' in n and 'span' in n)
    labels = iter(range(last + 1, last + 12))

    def stmt(kind):
        # Pinned Charon's OCaml decoder expects the serializer's field order.
        return {'span': seq[i]['span'], 'id': next(labels), 'kind': kind, 'comments_before': []}

    for arm in (a, b):
        arm[-4:-1] = [stmt(k) for k in mark]
    ends = [{'span': seq[i]['span'], 'id': next(labels), 'statements': code} for code in (close, [])]
    seq.insert(i+1, stmt({'Switch': {'data': test, 'branches': ends}}))

    # The last call before the newline check is BufRead::consume.
    _, _, outer, last = switches(loop)
    call, = [j for j in range(outer+1, last) if tag(loop[j]) == 'Call' and
             'Trait' in loop[j]['kind']['Call']['call']['func']['Regular']['kind']]
    assert loop[call]['kind']['Call']['call']['func']['Regular']['kind']['Trait'][1] == 1
    assert outer < call < last and loop[-1]['kind'] == {'Continue': 0}
    width = len(loop) - outer - 1
    inner, = [arm for arm in arms(loop[outer]) if arm]
    index, = switches(inner)
    distribute(loop, outer, width)
    tail = len(inner) - index - 1
    distribute(inner, index, tail)
    return width, tail


def recover(doc, original, width, tail):
    locals_, seq, i, loop = method(doc)
    _, _, outer = switches(loop)
    inner, = [arm for arm in arms(loop[outer]) if tag(arm[-1]) == 'Switch']
    index, = switches(inner)
    collect(inner, index, tail)
    collect(loop, outer, width)
    local, mark, test = internal(doc, len(locals_) - 1)
    assert locals_.pop() == local
    branch = seq.pop(i+1)
    assert branch['kind']['Switch']['data'] == test
    close, fail = arms(branch)
    assert close and not fail
    for arm, old in zip(exits(loop), exits(method(original)[3]), strict=True):
        assert [s['kind'] for s in arm[-5:-1]] == mark
        assert encode(unlabeled(old[-4:-1])) == encode(unlabeled(close))
        arm[-5:-1] = old[-4:-1]  # restore only the original statement labels
    return doc


def program(doc, slot, atoms, *, factored):
    """Parse the two serialized trees independently. Only natural numbers
    from this table go into the generated Lean. Every atom includes its
    operands and any unwind block; branch headers include the selector,
    cases, ordering and fallback. Reject unexpected uses of either slot.
    """
    locals_, seq, i, loop = method(doc)
    assert [v['index'] for v in locals_] == list(range(slot + int(factored)))
    ret = {'kind': {'Local': 0}, 'ty': locals_[0]['ty']}
    result = ret['ty']['Untagged']['Adt']['id']

    # Decode the marker independently of internal(), even though recover()
    # has already checked exact reconstruction. Check the actual constructors
    # and operand order, not just agreement with a second call to the producer.
    def variant(adt, index):
        decl = doc['translated']['type_decls'][adt['id']]
        assert type(index) is int and 0 <= index < len(decl['kind']['Enum'])
        return name(decl), decl['kind']['Enum'][index]['name']

    def check_marker(ops):
        live, create, write, dead = [s['kind'] for s in ops]
        assert live == {'StorageLive': slot} and dead == {'StorageDead': slot}
        tmp, empty = create['Assign']
        dst, wrap = write['Assign']
        assert dst == ret and tmp == {'kind': {'Local': slot}, 'ty': locals_[slot]['ty']}
        assert tmp['ty'] == dst['ty']['Untagged']['Adt']['generics']['types'][0]
        for place, value, args, expected in (
                (tmp, empty, [], ('core::option::Option', 'None')),
                (ret, wrap, [{'Move': tmp}], ('core::result::Result', 'Ok'))):
            ctor, fields = value['Aggregate']
            adt, index, field = ctor['Adt']
            assert adt == place['ty']['Untagged']['Adt'] and field is None and fields == args
            assert variant(adt, index) == expected

    def targets(data):
        assert data['fallback'] is None and len(data['branches']) == 2
        actual = {}
        for constant, target in data['branches']:
            adt, index = constant['Untagged']['kind']['Discriminant']
            assert adt == ret['ty']['Untagged']['Adt']
            actual[variant(adt, index)] = target
        assert actual == {('core::result::Result', 'Ok'): 0, ('core::result::Result', 'Err'): 1}

    def atom(obj):
        data = encode(unlabeled(obj))
        return atoms.setdefault(data, len(atoms))

    def ordinary(obj):
        for node in nodes(obj):
            for key in ('Local', 'StorageLive', 'StorageDead'):
                assert node.get(key) not in (0, slot), f'unexpected {key} of return place or fresh local'

    def block(steps):
        pieces, linear = [], []

        def flush():
            if linear:
                pieces.append(f'(.work {linear})')
                linear.clear()

        j = 0
        while j < len(steps):
            stmt = steps[j]
            assert set(stmt) == {'id', 'span', 'kind', 'comments_before'}
            k, op = stmt['kind'], tag(stmt)
            j += 1
            if factored and k == {'StorageLive': slot}:
                check_marker(steps[j-1:j+3])
                flush()
                pieces.append('.mark')
                j += 3
            elif op == 'Assign' and k['Assign'][0] == ret:
                value = k['Assign'][1]
                ordinary(value)
                kind, args = value['Aggregate']
                adt, variant, field = kind['Adt']
                assert adt['id'] == result and field is None and len(args) == 1
                assert type(variant) is int and variant in (0, 1)
                flush()
                pieces.append(f'(.put {atom(stmt)} {("true", "false")[variant]})')
            elif op == 'Switch':
                flush()
                sw = k['Switch']
                assert set(sw) == {'data', 'branches'}
                left, right = arms(stmt)
                if factored and sw['data']['scrutinee'] == {'Discriminant': ret}:
                    targets(sw['data'])
                    branch = '.inspect'
                else:
                    choices = [b | {'statements': []} for b in sw['branches']]
                    head = stmt | {'kind': {'Switch': sw | {'branches': choices}}}
                    ordinary(head)
                    branch = f'.choose {atom(head)}'
                pieces.append(f'({branch} {block(left)} {block(right)})')
            elif op in ('Break', 'Continue', 'Return'):
                assert k == ('Return' if op == 'Return' else {op: 0}) and j == len(steps)
                flush()
                pieces.append({'Break': '.leave', 'Continue': '.again', 'Return': '.ret'}[op])
            else:
                assert op in ('StorageLive', 'StorageDead', 'Assign', 'Borrowck', 'Drop', 'Call'), op
                ordinary(stmt)
                linear.append(atom(stmt))
        flush()
        tree = '.skip'
        for piece in reversed(pieces):
            tree = f'(.seq {piece} {tree})'
        return tree

    assert i > 0 and seq[0]['kind'] == {'StorageLive': 0}
    ordinary(seq[1:i])  # the identical, straight-line setup is outside the loop comparison
    assert all(tag(s) in ('StorageLive', 'StorageDead', 'Borrowck', 'Assign', 'Call') for s in seq[:i])
    return f'⟨{block(loop)},\n  {block(seq[i+1:])}⟩'


def validate(source: Path, path: Path, widths):
    before, after = source.read_bytes(), path.read_bytes()
    raw, changed = json.loads(before), json.loads(after)
    assert encode(recover(deepcopy(changed), raw, *widths)) == encode(raw), 'other LLBC differences'
    slot = len(method(raw)[0])
    atoms = {}
    x = program(raw, slot, atoms, factored=False)
    y = program(changed, slot, atoms, factored=True)
    proof = f'''import Manifest.Flow
namespace LineFlow

def original : Program := {x}

def factored : Program := {y}

theorem checked : original.round = factored.round ∧ factored.round.valid = true :=
  ⟨rfl, rfl⟩

end LineFlow
'''
    receipt = dict(widths=list(widths), fresh=slot, atoms=[sha256(a).hexdigest() for a in atoms],
                   original=sha256(before).hexdigest(), factored=sha256(after).hexdigest(),
                   proof=sha256(proof.encode()).hexdigest())
    return proof, receipt


def adapt(source: Path, path: Path, generated: Path):
    doc = json.loads(source.read_bytes())
    assert doc['charon_version'] == '0.1.341' and not doc['has_errors']
    widths = separate(doc)
    with path.open('xb') as out:
        out.write(json.dumps(doc, separators=(',', ':'), allow_nan=False).encode())
    proof, record = validate(source, path, widths)
    with generated.open('xb') as out:
        out.write(proof.encode())
    return record
