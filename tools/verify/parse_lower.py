"""Narrow, reversible LLBC adaptations for the checkfile parser.

Keep the actual String calls and their arguments, mixed Zip and callback
bodies. See README for the library contracts and what the separate Lean
control-flow check can and cannot establish. Never edit the Rust input.
"""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from manifest_lower import arms, encode, tag, unlabeled
from output_lower import item, name, nodes

PARSER = 'b3sum::check::parse_check_line'
DECODER = 'b3sum::check::unescape'
INVALID = 'b3sum::check::check_for_invalid_characters'
HAZARD = 'b3sum::output::is_terminal_hazard'
PAT = 'core::str::pattern::'
STRING = 'core::str::Impl::'
ANY = 'core::iter::traits::iterator::Iterator::any'
CHAR = {'Untagged': {'Scalar': 'Char'}}
EMPTY = dict(regions=[], types=[], const_generics=[], trait_refs=[])
# Only used as *one* argument to opaque str::contains. Charon's OCaml
# reader accepts a single byte here, not the UTF-8 encoding of U+FFFD.
CODES = ('@', '$')


def local(x, symbol):
    f = item(x, 'fun_decls', symbol)
    meta = f['item_meta']
    assert meta['is_local'] and meta['opacity'] == 'Transparent'
    idx = meta['span']['Untagged']['data']['file_id']
    path = 'src/check.rs' if symbol.startswith('b3sum::check::') else 'src/output.rs'
    assert x['files'][idx]['name'] == {'Local': path}
    return f


def shared(t):
    region, string, access = t['Untagged']['Ref']
    assert access == 'Shared' and string['Untagged']['Adt']['builtin'] == 'Str'
    return region


def calls(x):
    for f in x['fun_decls']:
        if not f:
            continue
        for node in nodes(f['body']):
            if 'call' in node:
                call = node['call']
                key = call['func']['Regular']
                if 'Fun' in key['kind']:
                    yield f, key['kind']['Fun'], key['generics'], call['args']


def patterns(x, change, *, target=PARSER):
    """At opaque str methods, keep concrete Char and &str markers, not
    the unused Pattern::Searcher GAT and internal search state machines.
    ReverseSearcher is an extra witness, not a Rust argument.
    """
    pat, rev, search = [item(x, 'trait_decls', PAT + k)['def_id']
                        for k in ('Pattern', 'ReverseSearcher', 'Searcher')]
    assert target in (PARSER, DECODER)
    parsing = target == PARSER
    remove = []
    markers = {}
    reverse = {}
    for table, kind in (('trait_decls', 'TraitDecl'), ('trait_impls', 'TraitImpl'),
                        ('type_decls', 'Type'), ('fun_decls', 'Fun')):
        for i, decl in enumerate(x[table]):
            if not decl or not name(decl).startswith(PAT):
                continue
            meta = decl['item_meta']
            assert not meta['is_local'] and meta['opacity'] == 'Foreign' and decl['def_id'] == i
            if kind == 'Fun':
                assert decl['body'] == 'Opaque'
            if kind == 'TraitImpl':
                ref = decl['impl_trait']
                ty, = ref['generics']['types']
                if ref['id'] == pat:
                    if ty != CHAR:
                        shared(ty)
                    markers[i] = 'char' if ty == CHAR else 'str'
                else:
                    assert ref['id'] in (search, rev)
                    if ref['id'] == rev:
                        reverse[i] = ty['Untagged']['Adt']['id']
            if (kind == 'TraitDecl' and i == pat) or (kind == 'TraitImpl' and i in markers):
                assert len(decl['types']) == 1 and decl['methods'][0] and not any(decl['methods'][1:])
                assert x['assoc_item_names'][pat]['methods'][0] == 'into_searcher'
                for k in ('types', 'methods'):
                    change(decl, k, [])
                continue
            remove.append({kind: i})
            change(x[table], i, None)
    assert sorted(markers.values()) == ['char', 'str'] and len(reverse) == (2 if parsing else 0)
    assert Counter(next(iter(q)) for q in remove) == dict(TraitDecl=2, TraitImpl=2 + len(reverse),
                                                         Type=4, Fun=6 + len(reverse))
    change(x['assoc_item_names'], pat, {'types': [], 'methods': [], 'consts': []})
    order = x['ordered_decls'].copy()
    for key in remove:
        (kind, i), = key.items()
        row = {kind: {'NonRec': i}}
        if row in order:
            order.remove(row)
    change(x, 'ordered_decls', order)
    for k in ('item_names', 'short_names'):
        change(x, k, [a for a in x[k] if a['key'] not in remove])
    foreign = {}
    methods = ('strip_suffix', 'strip_prefix', 'contains', 'split_once', 'rsplit_once') if parsing else ('find', 'strip_prefix')
    for method in methods:
        f = item(x, 'fun_decls', STRING + method)
        assert not f['item_meta']['is_local'] and f['body'] == 'Opaque'
        source, literal = f['signature']['inputs']
        shared(source)
        assert literal == {'Untagged': {'TypeVar': {'Free': 0}}}
        params = f['generics']
        clauses = params['trait_clauses']
        witnesses = [pat, rev] if method in ('strip_suffix', 'rsplit_once') else [pat]
        assert [b['trait_']['skip_binder']['id'] for b in clauses] == witnesses
        foreign[f['def_id']] = method, witnesses
        if rev in witnesses:
            change(params, 'trait_clauses', clauses[:1])
    count = Counter()
    callers = (PARSER, INVALID, PARSER + '::Impl::call_once') if parsing else (DECODER,)
    for caller, i, args, values in calls(x):
        if i not in foreign:
            assert x['fun_decls'][i] is not None, 'use of a searcher outside str methods'
            continue
        assert name(caller) in callers and len(values) == 2
        method, witnesses = foreign[i]
        refs = args['trait_refs']
        proof = [p['skip_binder']['Untagged'] for p in refs]
        assert [a['trait_decl_ref']['id'] for a in proof] == witnesses
        literal, = args['types']
        if literal != CHAR:
            shared(literal)
        form = 'char' if literal == CHAR else 'str'
        assert markers[proof[0]['kind']['TraitImpl']['id']] == form
        assert proof[0]['trait_decl_ref']['generics']['types'] == [literal]
        count[method, form] += 1
        if rev in witnesses:
            key = proof[1]['kind']['TraitImpl']['id']
            ty, = proof[1]['trait_decl_ref']['generics']['types']
            assert ty['Untagged']['Adt']['id'] == reverse[key]
            change(args, 'trait_refs', refs[:1])
    if parsing:
        assert count == {('contains', 'char'): 4, ('strip_prefix', 'char'): 1, ('strip_suffix', 'char'): 2,
                         ('strip_prefix', 'str'): 1, ('split_once', 'str'): 1, ('rsplit_once', 'str'): 1}
    else:
        assert count == {('find', 'char'): 2, ('strip_prefix', 'str'): 1}


def characters(x, change, code):
    """Only one U+FFFD, at this exact argument. Leave CR, LF, NUL and
    backslash alone. The binder reads bytes (never universal newlines).
    """
    assert code in CODES
    sites = []
    for caller, i, _, args in calls(x):
        for arg in args:
            const = arg.get('Const', {}).get('Untagged', {})
            if const.get('ty') != CHAR:
                continue
            assert len(args) == 2 and args[1] is arg
            kind = const['kind']
            c = kind['Char']
            assert kind == {'Char': c}
            sites.append((name(caller), name(x['fun_decls'][i]), c))
            if c == '\ufffd':
                change(kind, 'Char', code)
    assert sites == [(PARSER, STRING + 'strip_suffix', c) for c in '\n\r'] + [
        (PARSER, STRING + op, '\\') for op in ('strip_prefix', 'contains', 'contains')] + [
        (INVALID, STRING + 'contains', c) for c in '\0\ufffd']
    assert [d['Char'] for d in nodes(x['fun_decls']) if 'Char' in d] == list('\n\r\\\\\\\0' + code)


def closures(x, change):
    """Only shared views of one body: returned slices can be used in
    the common scope of the source string(s). Do not assume any particular
    mapping from inputs to outputs (in particular the order of the pair).
    """
    found = Counter()
    for f in x['fun_decls']:
        if not f or name(f) != PARSER + '::Impl::call_once':
            continue
        assert f['item_meta']['is_local'] and 'Structured' in f['body']
        gen = f['generics']
        assert not gen['outlives'] and not gen['types']
        sig = f['signature']
        receiver, arg = sig['inputs']
        env = x['type_decls'][receiver['Untagged']['Adt']['id']]
        assert name(env) == PARSER + '::Builtin'
        captured = [v['ty'] for v in env['kind']['Struct']]

        def regions(t):
            return [shared({'Untagged': n})['Var']['Free'] for n in nodes(t) if 'Ref' in n]

        sources, dests = regions([arg, captured]), regions(sig['output'])
        shape = tuple(sources), tuple(dests)
        found[shape] += 1
        assert sorted(sources + dests) == list(range(1, len(gen['regions'])))
        change(gen, 'outlives', [dict(regions=[], outlives=[], skip_binder=[{'Var': {'Free': start}},
            {'Var': {'Free': end}}]) for start in sources for end in dests])
    assert found == {((1,), (2, 3)): 1, ((1, 2), (3, 4)): 1, ((3,), (1, 2)): 1}


def cursor(x, change):
    """Aeneas leaves an unconsumed shared region projector in the Zip
    loan. Model the *opaque read-only* ChunksExact as a value, retaining
    the yielded slice borrows and all mutable output loans. No expression
    or value substitution here.
    """
    cur = item(x, 'type_decls', 'core::slice::iter::ChunksExact')
    out = item(x, 'type_decls', 'core::slice::iter::IterMut')
    assert cur['kind'] == out['kind'] == 'Opaque'
    assert not cur['item_meta']['is_local'] and not out['item_meta']['is_local']
    assert out['generics']['regions'][0]['mutability'] == 'Mutable'
    gen = cur['generics']
    region, = gen['regions']
    assert region['index'] == 0 and region['mutability'] == 'Shared'
    var = {'Untagged': {'TypeVar': {'Free': 0}}}
    pair = [{'Llo': var}, {'Var': {'Free': 0}}]
    assert gen['outlives'] == [dict(regions=[], outlives=[], skip_binder=pair)] * 2
    assert len(gen['types']) == 1 and not gen['const_generics']
    change(gen, 'regions', [])
    change(gen, 'outlives', [])
    byte = {'Untagged': {'Scalar': {'Integer': {'Unsigned': 'U8'}}}}
    bound = {'Untagged': {'TypeVar': {'Bound': [0, 0]}}}
    uses = 0
    for n in nodes(x):
        adt = n.get('Adt')
        if not isinstance(adt, dict) or adt.get('id') != cur['def_id']:
            continue
        args = adt['generics']
        assert len(args['regions']) == 1 and not args['const_generics'] and not args['trait_refs']
        ty, = args['types']
        assert ty in (var, bound, byte) and adt['builtin'] is None
        change(args, 'regions', [])
        uses += 1
    assert uses == 56
    return uses


def function_item(x, change):
    """The only FnDef is the zero-sized item for the local Rust hazard
    predicate. No function pointer or user-supplied value. Build an empty
    environment in a fresh local (Aeneas accepts Aggregate, not Const unit).
    Leave the same FnMut and FnOnce implementations and actual calls.
    """
    hazard = local(x, HAZARD)
    assert hazard['signature'] == dict(is_unsafe=False, abi='Rust', is_variadic=False,
                                       inputs=[CHAR], output={'Untagged': {'Scalar': 'Bool'}})
    value = {'kind': {'Fun': hazard['def_id']}, 'generics': EMPTY}
    item_ty = {'FnDef': dict(regions=[], outlives=[], skip_binder=value)}
    any_ = item(x, 'fun_decls', ANY)
    assert not any_['item_meta']['is_local'] and any_['body'] == 'Opaque'
    caller, = [a for a in calls(x) if a[1] == any_['def_id']]
    parser, _, gen, args = caller
    assert parser is local(x, PARSER) and len(args) == 2
    chars, func, ty = gen['types']
    assert name(x['type_decls'][chars['Untagged']['Adt']['id']]) == 'core::str::iter::Chars'
    assert func == {'Untagged': item_ty} and ty == CHAR
    assert args[1] == {'Const': {'Untagged': {'kind': {'FnDef': value}, 'ty': func}}}
    for trait, method in (('FnOnce', 'call_once'), ('FnMut', 'call_mut')):
        fn = local(x, 'b3sum::output::Impl::' + method)
        i = fn['src']['TraitImpl']['impl_ref']['id']
        impl = x['trait_impls'][i]
        assert name(x['trait_decls'][impl['impl_trait']['id']]) == 'core::ops::function::' + trait
        assert impl['impl_trait']['generics']['types'][0] == func
        assert impl['methods'][0]['skip_binder']['id'] == fn['def_id']
        if trait == 'FnMut':
            ref = gen['trait_refs'][1]['skip_binder']['Untagged']
            assert ref['kind']['TraitImpl']['id'] == i
        call, = [q['call'] for q in nodes(fn['body']) if 'call' in q]
        assert call['func'] == {'Regular': value} and len(call['args']) == 1
    # Keep the tuple ID supplied by this capture and all generic arguments.
    unit = {'Adt': {'id': 0, 'generics': EMPTY, 'builtin': 'Tuple'}}
    assert any(q == unit for q in nodes(parser['body']))
    refs = [q for q in nodes(x) if q.get('Untagged') == item_ty]
    assert len(refs) == 27
    for q in refs:
        change(q, 'Untagged', unit)
    body = parser['body']['Structured']
    ls = body['locals']['locals']
    slot = len(ls)
    assert [v['index'] for v in ls] == list(range(slot))
    assert not ls[0]['borrowck_constraints'] and ls[0]['drop_flag_for'] is None
    assert not any(n.get(k) == slot for n in nodes(body) for k in ('Local', 'StorageLive', 'StorageDead'))
    dst = {'kind': {'Local': slot}, 'ty': {'Untagged': unit}}
    change(body['locals'], 'locals', ls + [ls[0] | {'index': slot, 'ty': dst['ty']}])
    block, i = next((b, j) for b in nodes(body['body']) if 'statements' in b
                    for j, stmt in enumerate(b['statements'])
                    if tag(stmt) == 'Call' and stmt['kind']['Call']['call']['args'] is args)
    seq = block['statements']
    stmt = seq[i]
    last = max(n['id'] for n in nodes(body['body']) if 'span' in n and 'id' in n)

    def make(offset, kind):
        return {'span': stmt['span'], 'id': last + offset, 'kind': kind, 'comments_before': []}

    change(args, 1, {'Move': dst})
    env = {'Aggregate': [{'Adt': [unit['Adt'], None, None]}, []]}
    change(block, 'statements', [*seq[:i], make(1, {'StorageLive': slot}), make(2, {'Assign': [dst, env]}),
                                 stmt, make(3, {'StorageDead': slot}), *seq[i+1:]])
    assert not any('FnDef' in q for q in nodes(x))
    return slot


def boundary(doc, change, code):
    assert doc['charon_version'] == '0.1.341' and not doc['has_errors']
    x = doc['translated']
    assert x['crate_name'] == 'b3sum' and x['preset'] == 'Aeneas'
    local(x, INVALID)
    patterns(x, change)
    characters(x, change, code)
    closures(x, change)
    count = cursor(x, change)
    slot = function_item(x, change)
    return dict(cursor_uses=count, fresh=slot, character=ord(code))


def parts(x):
    """The loop occurs inside successful prefix and length checks.
    Collect all of its containing continuations, not just the closest.
    """
    body = local(x, PARSER)['body']['Structured']

    def find(seq, post):
        for i, stmt in enumerate(seq):
            if tag(stmt) == 'Loop':
                yield stmt['kind']['Loop']['statements'], seq[i+1:] + post
            elif tag(stmt) == 'Switch':
                for arm in arms(stmt):
                    yield from find(arm, seq[i+1:] + post)

    (loop, after), = find(body['body']['statements'], [])
    assert len(after) > 1 and all(tag(s) == 'StorageDead' for s in after[:-1]) and after[-1]['kind'] == 'Return'
    return body['locals']['locals'], loop, after


def factor(x):
    """Aeneas cannot mix early return with break here. Replace only an
    exact copy of the *entire* after-loop suffix by a break to that suffix.
    Keep assignments to the return place, calls, drops and their cleanups.
    """
    _, loop, after = parts(x)
    n = len(after)
    changed = []

    def walk(seq):
        for stmt in seq:
            op = tag(stmt)
            assert op != 'Loop'
            if op == 'Switch':
                for arm in arms(stmt):
                    walk(arm)
            if op == 'Return':
                assert stmt is seq[-1] and len(seq) >= n
                assert unlabeled(seq[-n:]) == unlabeled(after)
                changed.append(stmt['id'])
                seq[-n:] = [stmt | {'kind': {'Break': 0}}]
                return

    walk(loop)
    assert len(changed) == len(set(changed)) == 4
    return changed


def recover(x, before):
    """Use only the old labels. Recover the operations from the stored
    after-loop continuation, retaining the branch's own return-site span.
    """
    _, loop, after = parts(x)
    old = parts(before)[1]
    n = len(after)

    def labels(seq):
        for stmt in seq:
            if tag(stmt) == 'Switch':
                for arm in arms(stmt):
                    yield from labels(arm)
            if tag(stmt) == 'Return':
                assert stmt is seq[-1] and len(seq) >= n
                yield stmt['id'], [q['id'] for q in seq[-n:-1]]

    restore = dict(labels(old))
    assert len(restore) == 4

    def walk(seq):
        for stmt in seq:
            if tag(stmt) == 'Switch':
                for arm in arms(stmt):
                    walk(arm)
            if stmt['id'] in restore:
                assert stmt is seq[-1] and stmt['kind'] == {'Break': 0}
                ids = restore.pop(stmt['id'])
                seq[-1:] = [q | {'id': i} for q, i in zip(after[:-1], ids, strict=True)]
                seq.append(stmt | {'kind': 'Return'})
                return

    walk(loop)
    assert not restore


def program(x, atoms):
    """Both files, one atom dictionary. LineFlow checks each switch
    alternative, the entire returned suffix and the loop backedge. No
    internal/temporary result tag for this parser, unlike the reader.
    """
    ls, loop, after = parts(x)
    ret = {'kind': {'Local': 0}, 'ty': ls[0]['ty']}

    def atom(obj):
        return atoms.setdefault(encode(unlabeled(obj)), len(atoms))

    def block(seq):
        pieces, work = [], []

        def flush():
            if work:
                pieces.append(f'(.work {work})')
                work.clear()

        for stmt in seq:
            k, op = stmt['kind'], tag(stmt)
            if op == 'Switch':
                flush()
                sw = k['Switch']
                a, b = arms(stmt)
                branches = [d | {'statements': []} for d in sw['branches']]
                head = stmt | {'kind': {'Switch': sw | {'branches': branches}}}
                assert not any(q.get('Local') == 0 for q in nodes(head))
                pieces.append(f'(.choose {atom(head)} {block(a)} {block(b)})')
            elif op in ('Return', 'Break', 'Continue'):
                flush()
                assert k == ('Return' if op == 'Return' else {op: 0}) and stmt is seq[-1]
                pieces.append({'Return': '.ret', 'Break': '.leave', 'Continue': '.again'}[op])
            elif any(z.get('Local') == 0 for z in nodes(stmt)):
                flush()
                assert sum(z.get('Local') == 0 for z in nodes(stmt)) == 1
                if op == 'Call':
                    assert k['Call']['dest'] == ret
                    i = k['Call']['call']['func']['Regular']['kind']['Fun']
                    assert name(x['fun_decls'][i]) == 'core::result::Impl::from_residual'
                    ok = False
                else:
                    dest, rhs = k['Assign']
                    assert dest == ret
                    ctor, values = rhs['Aggregate']
                    adt, index, field = ctor['Adt']
                    assert adt == ret['ty']['Untagged']['Adt'] and field is None and len(values) == 1
                    assert name(x['type_decls'][adt['id']]) == 'core::result::Result' and index in (0, 1)
                    assert x['type_decls'][adt['id']]['kind']['Enum'][index]['name'] == ('Ok', 'Err')[index]
                    ok = index == 0
                pieces.append(f'(.put {atom(stmt)} {str(ok).lower()})')
            else:
                assert op in ('StorageLive', 'StorageDead', 'Borrowck', 'Assign', 'Call', 'Drop'), op
                work.append(atom(stmt))
        flush()
        tree = '.skip'
        for q in reversed(pieces):
            tree = f'(.seq {q} {tree})'
        return tree

    return f'⟨{block(loop)},\n  {block(after)}⟩'


def validate(source: Path, path: Path, code: str):
    # Exact rollback. In particular reading the adapted file cannot change
    # a Charon integer, switch label, dormant branch, or unwind cleanup.
    raw, stored = source.read_bytes(), path.read_bytes()
    doc, changed = json.loads(raw), json.loads(stored)
    undo = []

    def change(obj, k, value):
        undo.append((obj, k, obj[k]))
        obj[k] = value

    report = boundary(doc, change, code)
    atoms = {}
    original = program(doc['translated'], atoms)
    factored = program(changed['translated'], atoms)
    recover(changed['translated'], doc['translated'])
    assert encode(changed) == encode(doc), 'parser LLBC drift'
    for obj, k, value in reversed(undo):
        obj[k] = value
    assert encode(doc) == encode(json.loads(raw)), 'unaccounted boundary change'
    proof = f'''import Manifest.Flow
namespace ParseFlow
open LineFlow

def original : Program := {original}

def factored : Program := {factored}

theorem checked : original.round = factored.round ∧ factored.round.valid = true :=
  ⟨rfl, rfl⟩

end ParseFlow
'''
    return proof, report | dict(atoms=[sha256(a).hexdigest() for a in atoms], original=sha256(raw).hexdigest(),
                                factored=sha256(stored).hexdigest(), proof=sha256(proof.encode()).hexdigest())


def adapt(source: Path, path: Path, proof: Path, code: str = CODES[0]):
    doc = json.loads(source.read_bytes())
    boundary(doc, lambda obj, k, v: obj.__setitem__(k, v), code)
    factor(doc['translated'])
    # Charon's OCaml reader requires the original field order.
    with path.open('xb') as out:
        out.write(json.dumps(doc, separators=(',', ':'), allow_nan=False).encode())
    plan, record = validate(source, path, code)
    if code == CODES[0]:
        with proof.open('xb') as out:
            out.write(plan.encode())
    assert proof.read_bytes() == plan.encode()
    return record
