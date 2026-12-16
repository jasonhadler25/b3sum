"""One reversible adaptation of the unmodified checkfile escape decoder.

The two iteration plans below are independent reads of the actual files,
not witnesses constructed from a desired result. Keep all original work,
drops, conditional drops and unwind paths. No rewriting of UTF-8 bytes,
iterator operations, arithmetic, guards, error messages or closures.
"""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path

from manifest_lower import arms, enum, tag, unlabeled
from output_lower import item, name, nodes
from parse_lower import CHAR, DECODER, calls, local, patterns, shared

BOOL = {'Untagged': {'Scalar': 'Bool'}}
CODES = 'nrt\\xu'


def encode(obj):
    # Preserve field order. The pinned OCaml decoder matches in order.
    return json.dumps(obj, separators=(',', ':'), allow_nan=False).encode()


def unique(pairs):
    result = dict(pairs)
    assert len(result) == len(pairs)
    return result


def load(raw):
    return json.loads(raw, object_pairs_hook=unique)


def boundary(doc, change):
    """Concrete Pattern markers and the one opaque shared Chars view.
    Neither the mutable borrow at next nor the owned Unicode byte cursor
    is changed. Signature inputs and outputs are still checked separately.
    """
    assert doc['charon_version'] == '0.1.341' and not doc['has_errors']
    x = doc['translated']
    assert x['crate_name'] == 'b3sum' and x['preset'] == 'Aeneas'
    local(x, DECODER)
    local(x, 'b3sum::check::hex_half_byte')
    patterns(x, change, target=DECODER)
    cur = item(x, 'type_decls', 'core::str::iter::Chars')
    assert not cur['item_meta']['is_local'] and cur['kind'] == 'Opaque'
    gen = cur['generics']
    r, = gen['regions']
    assert r['index'] == 0 and r['mutability'] == 'Shared' and r['variance'] == 'Covariant' and not r['late_bound']
    assert not any(v for k, v in gen.items() if k != 'regions')
    init = item(x, 'fun_decls', 'core::str::Impl::chars')
    step = item(x, 'fun_decls', 'core::str::iter::Impl::next')
    for f in (init, step):
        assert f['body'] == 'Opaque' and not f['item_meta']['is_local']
        caller, = [p for p in calls(x) if p[1] == f['def_id']]
        assert name(caller[0]) == DECODER and len(caller[3]) == 1
    inp, = init['signature']['inputs']
    assert shared(inp) == {'Var': {'Free': 0}}
    receiver, = step['signature']['inputs']
    region, ty, mode = receiver['Untagged']['Ref']
    assert mode == 'Mut' and region == {'Var': {'Free': 1}} and ty == init['signature']['output']
    assert ty['Untagged']['Adt']['id'] == cur['def_id']
    option = enum(x, step['signature']['output'], 'core::option::Option', [('None', 0), ('Some', 1)])
    assert option['generics']['types'] == [CHAR]
    change(gen, 'regions', [])
    views = 0
    for q in nodes(x):
        adt = q.get('Adt')
        if not isinstance(adt, dict) or adt['id'] != cur['def_id']:
            continue
        args = adt['generics']
        assert adt['builtin'] is None and len(args['regions']) == 1
        assert not any(v for k, v in args.items() if k != 'regions')
        change(args, 'regions', [])
        views += 1
    assert views == 26
    return views


def body(x):
    return local(x, DECODER)['body']['Structured']


def literals(x):
    """Pin the original arguments *before* the adapted Lean rendering.
    The only other character constants are the six tested by table().
    Keep the compiler's actual shift count and mode for the binder.
    """
    sites = []
    for caller, i, _, args in calls(x):
        for arg in args:
            value = arg.get('Const')
            if value and value['Untagged']['ty'] == CHAR:
                assert name(caller) == DECODER and len(args) == 2 and arg is args[1]
                sites.append((name(x['fun_decls'][i]), letter(value)))
    find = 'core::str::Impl::find'
    push = 'alloc::string::Impl::push'
    assert sites == [(find, 92), (push, 10), (push, 13), (push, 9), (push, 92), (find, 125)]
    assert [n['Char'] for n in nodes(x['fun_decls']) if 'Char' in n] == list('\\' + CODES + '\n\r\t\\}')
    (op, left, right), = [n['BinaryOp'] for n in nodes(body(x)) if 'BinaryOp' in n and 'Shl' in n['BinaryOp'][0]]
    assert op == {'Shl': 'Panic' if x['runtime_checks']['overflow_checks'] else 'Wrap'}
    assert left['Move']['ty']['Untagged']['Scalar']['Integer'] == {'Unsigned': 'U32'}
    arg = right['Const']['Untagged']
    assert arg['ty']['Untagged']['Scalar']['Integer'] == {'Signed': 'I32'}
    ty, literal = arg['kind']['Integer']['Signed']
    assert ty == 'I32' and 0 <= int(literal) < 32 and literal == str(int(literal))
    return int(literal)


def outer_parts(x):
    seq = body(x)['body']['statements']
    i, = [i for i, s in enumerate(seq) if tag(s) == 'Loop']
    outer = seq[i]['kind']['Loop']['statements']
    test, guard, choice = [s for s in outer if tag(s) == 'Switch']
    assert choice is outer[-8] and outer[-1]['kind'] == {'Continue': 0}
    assert all(tag(s) == 'StorageDead' for s in outer[-7:-1])
    hit, happy = arms(test)
    assert not hit and guard['kind']['Switch']['data']['fallback'] == 0
    return seq, i, outer, happy


def branches(stmt):
    return [b['statements'] for b in stmt['kind']['Switch']['branches']]


def inner_parts(uni):
    i, = [i for i, s in enumerate(uni) if tag(s) == 'Loop']
    inner = uni[i]['kind']['Loop']['statements']
    none, some = arms(inner[-1])
    guard, = [s for s in some if tag(s) == 'Switch']
    advance, err = arms(guard)
    assert not advance and err[-1]['kind'] == {'Break': 0} and some[-1]['kind'] == {'Continue': 0}
    return i, inner, none, err


def scalar_error(items):
    switch, = [s for s in items if tag(s) == 'Switch']
    valid, bad = arms(switch)
    assert not valid and bad[-1]['kind'] == {'Break': 0}
    return bad


def breaks(seq):
    # Only these exits leave the outer loop. Do not visit an inner Loop.
    for s in seq:
        if tag(s) == 'Break':
            assert s is seq[-1] and s['kind'] == {'Break': 0}
            yield seq
        elif tag(s) == 'Switch':
            for arm in branches(s):
                yield from breaks(arm)


def labels(tree):
    # Statement IDs and block IDs have separate domains in the input.
    for elem in nodes(tree):
        if 'id' not in elem or 'span' not in elem:
            continue
        assert set(elem) in ({'id', 'span', 'kind', 'comments_before'}, {'id', 'span', 'statements'})
        yield elem


def distinct(tree):
    keys = [('kind' in q, q['id']) for q in labels(tree)]
    assert len(keys) == len(set(keys))
    return max(i for _, i in keys)


def restore_labels(copies, old):
    assert unlabeled(copies) == unlabeled(old)
    for actual, reference in zip(labels(copies), labels(old), strict=True):
        actual['id'] = reference['id']
    return copies


class Fresh:
    def __init__(self, tree):
        self.top = distinct(tree)

    def new(self):
        self.top += 1
        return self.top

    def at(self, span, kind):
        return {'span': span, 'id': self.new(), 'kind': kind, 'comments_before': []}

    def block(self, span, seq):
        return {'span': span, 'id': self.new(), 'statements': seq}

    def copies(self, seq):
        out = deepcopy(seq)
        for obj in labels(out):
            obj['id'] = self.new()  # Includes nested conditional-drop unwind blocks.
        return out


def place(slot, ty):
    return {'kind': {'Local': slot}, 'ty': ty}


class Temps:
    """Two fresh, unnamed locals, neither referenced by original work."""
    def __init__(self, x):
        b = body(x)
        ls = b['locals']['locals']
        k = len(ls)
        assert [r['index'] for r in ls] == list(range(k))
        for obj in nodes(b['body']):
            for key in ('Local', 'StorageLive', 'StorageDead'):
                if key in obj:
                    assert 0 <= obj[key] < k
        self.k, self.g = k, k + 1
        self.ret = place(0, ls[0]['ty'])
        result = enum(x, ls[0]['ty'], 'core::result::Result', [('Ok', 1), ('Err', 1)])
        content, err = result['generics']['types']
        assert [name(x['type_decls'][a['Untagged']['Adt']['id']]) for a in (content, err)] == [
            'alloc::string::String', 'b3sum::err::Error']
        assert not any(n.get('regions') or 'Ref' in n for n in nodes(ls[0]['ty']))
        ty = deepcopy(ls[5]['ty'])
        option = enum(x, ty, 'core::option::Option', [('None', 0), ('Some', 1)])
        assert len(option['generics']['types']) == 1
        option['generics']['types'] = [ls[0]['ty']]
        self.tmp = place(k, ty)
        self.guard = place(self.g, BOOL)
        for key in ('name', 'borrowck_constraints', 'drop_flag_for'):
            assert not ls[0][key]
        assert ls[0]['mutable']
        self.locals = [ls[0] | {'index': cell['kind']['Local'], 'ty': cell['ty']} for cell in (self.tmp, self.guard)]
        self.pack = [{'Assign': [self.tmp, {'Aggregate': [{'Adt': [option, n, None]},
                      [{'Move': self.ret}] if n else []]}]} for n in (0, 1)]
        value = {'kind': {'Projection': [self.tmp, {'Field': [1, 0]}]}, 'ty': ls[0]['ty']}
        self.restore = {'Assign': [self.ret, {'Use': [{'Move': value}, 'Yes']}]}
        size = {'Untagged': {'Scalar': {'Integer': {'Signed': 'Isize'}}}}
        cases = [[{'Untagged': {'kind': {'Discriminant': [option, i]}, 'ty': size}}, i] for i in (0, 1)]
        self.select = {'scrutinee': {'Discriminant': self.tmp}, 'branches': cases, 'fallback': None}
        false = {'Untagged': {'kind': {'Bool': False}, 'ty': BOOL}}
        self.bool = {'scrutinee': {'Value': {'Move': self.guard}}, 'branches': [[false, 1]], 'fallback': 0}

    def test(self, src, literal):
        return {'Assign': [self.guard, {'BinaryOp': ['Eq', src, {'Const': literal}]}]}


def symbol(op):
    place_, proof = op['Copy']
    assert set(op) == {'Copy'} and place_ == place(place_['kind']['Local'], CHAR)
    assert proof['Untagged']['trait_decl_ref']['generics']['types'] == [CHAR]
    return place_['kind']['Local']


def letter(literal):
    ch = literal['Untagged']['kind']['Char']
    assert literal == {'Untagged': {'kind': {'Char': ch}, 'ty': CHAR}} and len(ch) == 1
    return ord(ch)


def table(stmt):
    test = stmt['kind']['Switch']['data']
    op = test['scrutinee']['Value']
    symbol(op)
    assert test['fallback'] == 6 and len(branches(stmt)) == 7
    chars = [letter(c) for c, _ in test['branches']]
    assert chars == list(map(ord, CODES)) and [k for _, k in test['branches']] == list(range(6))
    return op, chars


def ladder(x, outer, tmp, fresh):
    stmt = outer[-8]
    op, _ = table(stmt)
    loc = symbol(op)
    ty = body(x)['locals']['locals'][loc]['ty']
    assert ty == CHAR and sum(q.get('Local') == loc for q in nodes(body(x))) == 2
    impl = x['trait_impls'][op['Copy'][1]['Untagged']['kind']['TraitImpl']['id']]
    ref = impl['impl_trait']
    assert name(x['trait_decls'][ref['id']]) == 'core::marker::Copy' and ref['generics']['types'] == [CHAR]
    span = stmt['span']
    arms_ = branches(stmt)
    otherwise = arms_[-1]
    for lit, j in reversed(stmt['kind']['Switch']['data']['branches']):
        choices = [fresh.block(span, [fresh.at(span, {'StorageDead': tmp.g}), *branch])
                   for branch in (arms_[j], otherwise)]
        otherwise = [fresh.at(span, {'StorageLive': tmp.g}), fresh.at(span, tmp.test(op, lit)),
                     fresh.at(span, {'Switch': {'data': tmp.bool, 'branches': choices}})]
    outer[-8:-7] = otherwise


def examine(seq, i, tmp):
    a, b, c = seq[i:i+3]
    assert a['kind'] == {'StorageLive': tmp.g}
    eq, src, literal = b['kind']['Assign'][1]['BinaryOp']
    lit = literal['Const']
    assert eq == 'Eq' and b['kind'] == tmp.test(src, lit)
    symbol(src)
    letter(lit)
    assert c['kind']['Switch']['data'] == tmp.bool
    yes, no = arms(c)
    assert yes[0]['kind'] == no[0]['kind'] == {'StorageDead': tmp.g}
    return src, lit, yes[1:], no[1:]


def collapse(outer, old, tmp):
    tail = outer[-10:-7]
    arms_, dispatch = [], []
    for n in range(6):
        assert len(tail) == 3
        op, lit, yes, tail = examine(tail, 0, tmp)
        if n == 0:
            src = op
        assert src == op
        arms_.append(yes)
        dispatch.append([lit, n])
    arms_.append(tail)
    # Reuse source coordinates and labels, not the old tests or arm contents.
    cases = [row | {'statements': code} for row, code in zip(old['kind']['Switch']['branches'], arms_, strict=True)]
    header = {'scrutinee': {'Value': src}, 'branches': dispatch, 'fallback': 6}
    outer[-10:-7] = [old | {'kind': {'Switch': {'data': header, 'branches': cases}}}]


def carry(uni, tmp, fresh):
    """The old inner exhaustion arm continues the outer loop, or breaks
    the inner loop on an invalid scalar. Move the continuation after that
    loop, preserving its failure tail too. A digit error has *already*
    initialized the result. Move that value, not a fabricated result.
    """
    i, _, end, failed = inner_parts(uni)
    span = uni[i]['span']
    assert end[-1]['kind'] == {'Continue': 1} and uni[-1]['kind'] == {'Break': 0}
    assert all(tag(n) == 'StorageDead' for n in end[:4])
    assert unlabeled(end[:4]) == unlabeled(failed[-5:-1])
    assert [q['kind']['Call']['dest'] for q in failed if tag(q) == 'Call'] == [tmp.ret]
    tail = uni[i+1:-1]
    assert len(tail) == 9 and all(tag(q) == 'StorageDead' for q in tail)
    scalar_error(end)[-1:-1] = fresh.copies(tail)
    dead = {'StorageDead': tmp.k}
    resumed = [fresh.at(span, dead), *end[4:-1], end[-1] | {'kind': {'Continue': 0}}]
    stopped = [fresh.at(span, tmp.restore), fresh.at(span, dead), *uni[i+1:]]
    for k, seq in enumerate((end, failed)):
        transfer = [fresh.at(span, {'StorageLive': tmp.k}), fresh.at(span, tmp.pack[k])]
        if k == 0:
            seq[4:] = [*transfer, fresh.at(span, {'Break': 0})]
        else:
            seq[-1:-1] = transfer
    arms_ = [fresh.block(span, seq) for seq in (resumed, stopped)]
    uni[i+1:] = [fresh.at(span, {'Switch': {'data': tmp.select, 'branches': arms_}})]


def uncarry(uni, tmp):
    i, _, end, failed = inner_parts(uni)
    assert i + 2 == len(uni) and uni[-1]['kind']['Switch']['data'] == tmp.select
    resumed, stopped = arms(uni[-1])
    assert len(end) == 7 and end[-1]['kind'] == stopped[-1]['kind'] == {'Break': 0}
    for k, seq in enumerate((end, failed)):
        assert seq[-3]['kind'] == {'StorageLive': tmp.k} and seq[-2]['kind'] == tmp.pack[k]
    assert resumed[0]['kind'] == stopped[1]['kind'] == {'StorageDead': tmp.k}
    assert stopped[0]['kind'] == tmp.restore and resumed[-1]['kind'] == {'Continue': 0}
    invalid = scalar_error(resumed)
    assert unlabeled(invalid[-10:-1]) == unlabeled(stopped[2:-1])
    del invalid[-10:-1]
    end[4:] = [*resumed[1:-1], resumed[-1] | {'kind': {'Continue': 1}}]
    del failed[-3:-1]
    uni[i+1:] = stopped[2:]


def forward(x):
    fresh = Fresh(body(x))
    tmp = Temps(x)
    body(x)['locals']['locals'].extend(tmp.locals)
    seq, i, outer, happy = outer_parts(x)
    carry(branches(outer[-8])[5], tmp, fresh)
    # Keep the *different* conditional drops on normal and error paths.
    # Only the last storage ends and the return itself are shared.
    early, common = seq[i+1:i+4], seq[i+4:]
    assert [q['kind'] for q in early[:2]] == [{'StorageDead': 7}, {'StorageDead': 5}]
    assert early[-1]['kind']['Drop']['place']['kind'] == {'Local': 2}
    assert len(common) in (14, 19) and common[-1]['kind'] == 'Return'
    assert all(tag(q) == 'StorageDead' for q in common[:-1])
    assert unlabeled(common) == unlabeled(happy[-len(common):])
    leaving = list(breaks(outer))
    assert len(leaving) == 11 and all(seq is not happy for seq in leaving)
    for arm in leaving:
        arm[-1:-1] = fresh.copies(early)
    del seq[i+1:i+4]
    happy[-len(common):] = [happy[-1] | {'kind': {'Break': 0}}]
    ladder(x, outer, tmp, fresh)
    assert distinct(body(x)) == fresh.top


def inverse(x, before, tmp):
    seq, i, outer, happy = outer_parts(x)
    old, j, parent, finished = outer_parts(before)
    collapse(outer, parent[-8], tmp)
    assert i == j and happy[-1]['kind'] == {'Break': 0}
    common = seq[i+1:]
    happy[-1:] = [*restore_labels(deepcopy(common[:-1]), finished[-len(common):-1]), happy[-1] | {'kind': 'Return'}]
    leaving = list(breaks(outer))
    assert len(leaving) == 11
    early = leaving[0][-4:-1]
    for arm in leaving:
        assert unlabeled(arm[-4:-1]) == unlabeled(early)
        del arm[-4:-1]
    seq[i+1:i+1] = restore_labels(early, old[j+1:j+4])
    uncarry(branches(outer[-8])[5], tmp)
    ls = body(x)['locals']['locals']
    assert ls[-2:] == tmp.locals
    del ls[-2:]
    assert encode(x) == encode(before), 'decoder control flow did not round trip'


def program(x, atoms, tmp):
    """Serialize each program independently. A work or ordinary selector
    ID denotes its complete encoding modulo structured labels. Specialized
    nodes below first validate every operand of each fresh-local action.
    """
    seq, oi, outer, _ = outer_parts(x)
    loops = [s for s in nodes(outer) if 'comments_before' in s and tag(s) == 'Loop']
    inner_stmt, = loops
    inner = inner_stmt['kind']['Loop']['statements']
    slot = tmp.k
    post = []

    def atom(s):
        return atoms.setdefault(encode(unlabeled(s)), len(atoms))

    def put(stmt):
        k = stmt['kind']
        if tag(stmt) == 'Call':
            assert k['Call']['dest'] == tmp.ret
            fun = k['Call']['call']['func']['Regular']['kind']['Fun']
            assert name(x['fun_decls'][fun]) == 'core::result::Impl::from_residual'
            return False
        dst, rhs = k['Assign']
        ctor, args = rhs['Aggregate']
        ty, variant, field = ctor['Adt']
        assert dst == tmp.ret and ty == dst['ty']['Untagged']['Adt']
        assert variant in (0, 1) and field is None and len(args) == 1
        return variant == 0

    def block(code):
        pieces = []
        work = []

        def flush():
            if work:
                pieces.append(f'(.work {work})')
                work.clear()

        i = 0
        while i < len(code):
            s = code[i]
            k, op = s['kind'], tag(s)
            if k == {'StorageLive': tmp.g}:
                flush()
                src, lit, yes, no = examine(code, i, tmp)
                pieces.append(f'(.test {atom(src)} {letter(lit)} {block(yes)} {block(no)})')
                i += 3
                continue
            if k == {'StorageLive': slot}:
                flush()
                move = code[i+1]['kind']
                assert move in tmp.pack and i + 3 == len(code) and code[-1]['kind'] == {'Break': 0}
                pieces.append('(.pack ' + ('true' if move == tmp.pack[1] else 'false') + ')')
                i += 2
                continue
            if op == 'Loop':
                assert s is inner_stmt and not post and i + 1 < len(code)
                flush()
                post.append(code[i+1:])
                pieces.append('.enter')
                break
            if op == 'Switch':
                flush()
                sw = k['Switch']
                if sw['data'] == tmp.select:
                    left, right = arms(s)
                    assert left[0]['kind'] == right[1]['kind'] == {'StorageDead': slot}
                    assert right[0]['kind'] == tmp.restore
                    pieces.append(f'(.unpack {block(left[1:])} {block(right[2:])})')
                elif len(branches(s)) == 7:
                    arg, keys = table(s)
                    assert symbol(arg) < slot
                    pieces.append(f'(.switch {atom(arg)} {keys} ' + ' '.join(map(block, branches(s))) + ')')
                else:
                    a, b = arms(s)
                    empty = [h | {'statements': []} for h in sw['branches']]
                    selector = s | {'kind': {'Switch': sw | {'branches': empty}}}
                    assert all(0 < node['Local'] < slot for node in nodes(selector) if 'Local' in node)
                    pieces.append(f'(.choose {atom(selector)} {block(a)} {block(b)})')
            elif op in ('Return', 'Break', 'Continue'):
                flush()
                assert s is code[-1]
                if k == {'Continue': 1}:
                    pieces.append('.resumeOuter')
                else:
                    assert k == ('Return' if op == 'Return' else {op: 0})
                    pieces.append({'Continue': '.again', 'Break': '.leave', 'Return': '.ret'}[op])
            else:
                assert op in ('StorageLive', 'StorageDead', 'Borrowck', 'Assign', 'Call', 'Drop'), op
                places = [n[key] for n in nodes(s) for key in ('Local', 'StorageLive', 'StorageDead') if key in n]
                assert all(n < slot for n in places), 'new local leaked into old instruction'
                if 0 in places:
                    flush()
                    assert places.count(0) == 1
                    pieces.append(f'(.put {atom(s)} {str(put(s)).lower()})')
                else:
                    work.append(atom(s))
            i += 1
        flush()
        expr = '.skip'
        for part in reversed(pieces):
            expr = f'(.seq {part} {expr})'
        return expr

    outside = block(outer)
    following, = post
    return f'⟨{outside},\n  {block(inner)},\n  {block(following)},\n  {block(seq[oi+1:])}⟩'


def validate(source: Path, adapted: Path):
    raw = source.read_bytes()
    stored = adapted.read_bytes()
    doc, changed = load(raw), load(stored)
    undo = []

    def change(obj, k, v):
        undo.append((obj, k, obj[k]))
        obj[k] = v

    shift = literals(doc['translated'])
    count = boundary(doc, change)
    before, after = doc['translated'], changed['translated']
    tmp = Temps(before)
    expected = deepcopy(doc)
    forward(expected['translated'])
    assert encode(expected) == stored, 'decoder adaptation changed after writing'
    distinct(body(after))
    atoms = {}
    original = program(before, atoms, tmp)
    factored = program(after, atoms, tmp)
    inverse(after, before, tmp)
    assert encode(doc) == encode(changed), 'decoder LLBC drift'
    for obj, k, v in reversed(undo):
        obj[k] = v
    assert encode(doc) == encode(load(raw)), 'unaccounted boundary change'
    plan = f'''import Decode.Flow
namespace DecodeFlow

set_option maxRecDepth 34000
set_option maxHeartbeats 3800000

def original : Program := {original}

def adapted : Program := {factored}

theorem checked : Preserved original adapted :=
  ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

end DecodeFlow
'''
    return plan, dict(original=sha256(raw).hexdigest(), factored=sha256(stored).hexdigest(),
                      atoms=[sha256(a).hexdigest() for a in atoms], proof=sha256(plan.encode()).hexdigest(),
                      cursor_uses=count, fresh=[tmp.k, tmp.g], shift=shift)


def adapt(source: Path, adapted: Path, proof: Path):
    doc = load(source.read_bytes())
    boundary(doc, lambda obj, k, v: obj.__setitem__(k, v))
    forward(doc['translated'])
    with adapted.open('xb') as out:
        out.write(encode(doc))
    plan, info = validate(source, adapted)
    with proof.open('xb') as out:
        out.write(plan.encode())
    return info
