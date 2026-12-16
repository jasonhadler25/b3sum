"""Local adaptations for Charon 0.1.341 -> Aeneas b89ab1e.

* Give the sole translated libc a stable crate ordinal on both hosts.
* The two uses of the named &'static 16-byte HEX table are *only*
  reborrowed for shared indexing. Instantiate the literal initializer
  at each use. Aeneas cannot join these global loans at the loop head.
* Expand the formatter's two-byte repeat literal to an array, like its
  other byte literals. No interpreter for Charon's Repeat is needed.
* Make the two opaque std::io::Error::new(&str) boundaries explicit.
  The pinned backend cannot translate a dyn Error type in the *trait
  witness* for the stdlib conversion. No Rust value operand is removed.

These checked edits are part of the extraction boundary, not a verified
LLBC compiler. Keep both files and check exact recovery of the original.
"""
from hashlib import sha256
import json
from pathlib import Path


def nodes(x):
    if isinstance(x, list):
        for v in x:
            yield from nodes(v)
    elif isinstance(x, dict):
        yield x
        for v in x.values():
            yield from nodes(v)


def name(item):
    parts = []
    part = item['item_meta']['name']
    while part:
        node = part['Untagged']
        (k, v), = node['elem'].items()
        parts.append(v[0] if k == 'Ident' else k)
        part = node['parent']
    return '::'.join(reversed(parts))


def item(crate: dict, key: str, expected: str) -> dict:
    value, = [d for d in crate[key] if d and name(d) == expected]
    assert value is crate[key][value['def_id']] and not value['item_meta']['has_errors']
    return value


def local(crate, func):
    f = item(crate, 'fun_decls', 'b3sum::output::' + func)
    meta = f['item_meta']
    assert meta['is_local'] and meta['opacity'] == 'Transparent'
    idx = meta['span']['Untagged']['data']['file_id']
    assert crate['files'][idx]['name'] == {'Local': 'src/output.rs'}
    return f['body']['Structured']


def uint(width, n):
    return {'Untagged': {'kind': {'Integer': {'Unsigned': [width, str(n)]}},
                         'ty': {'Untagged': {'Scalar': {'Integer': {'Unsigned': width}}}}}}


def byte(x):
    n = int(x['Untagged']['kind']['Integer']['Unsigned'][1])
    assert 0 <= n <= 255 and x == uint('U8', n)
    return n


def array(n):
    return {'Array': [uint('U8', 0)['Untagged']['ty'], uint('Usize', n), None]}


def delimiter(crate, change):
    values = []
    # Two copies in the structured AST (with and without the escape mark).
    for node in nodes(local(crate, 'write_formatted_line')['body']):
        if 'Assign' not in node:
            continue
        put = node['Assign']
        op = put[1].get('Use', [{}])[0].get('Const', {}).get('Untagged', {})
        if 'Repeat' not in op.get('kind', {}):
            continue
        value = op['kind']['Repeat']['value']
        repeated = {'value': value, 'count': uint('Usize', 2), 'value_is_sized': None}
        literal = {'Untagged': {'kind': {'Repeat': repeated}, 'ty': {'Untagged': array(2)}}}
        assert put[1] == {'Use': [{'Const': literal}, 'No']} and put[0]['ty'] == literal['Untagged']['ty']
        values.append(byte(value))
        change(put, 1, {'Aggregate': [array(2), [{'Const': value}, {'Const': value}]]})
    assert len(values) == 2 and values[0] == values[1]
    return values


def table(crate):
    target = 'encode_hex_stack::HEX'
    g = item(crate, 'global_decls', 'b3sum::output::' + target)
    f = item(crate, 'fun_decls', 'b3sum::output::' + target)
    assert g['global_kind'] == 'NamedConst' and g['item_meta']['is_local']
    empty = dict(regions=[], types=[], const_generics=[], trait_refs=[])
    call = [{'kind': {'Fun': f['def_id']}, 'generics': empty}, []]
    ty = {'Untagged': {'Ref': ['Static', {'Untagged': array(16)}, 'Shared']}}
    assert g['value'] == {'Untagged': {'kind': {'Call': call}, 'ty': ty}}
    assert f['signature']['output'] == g['ty'] == ty and not f['signature']['inputs']
    init = local(crate, target)
    a, b, c, d, ret = [x['kind'] for x in init['body']['statements']]
    assert (a, b, ret) == ({'StorageLive': 0}, {'StorageLive': 1}, 'Return')
    out, slot = init['locals']['locals']
    assert slot['ty'] == {'Untagged': array(16)} and not slot['borrowck_constraints']
    place, literal = c['Assign']
    assert place == {'kind': {'Local': 1}, 'ty': slot['ty']}
    kind, elements = literal['Aggregate']
    assert kind == array(16) and len(elements) == 16 and all(list(v) == ['Const'] for v in elements)
    values = [byte(e['Const']) for e in elements]
    dest, rhs = d['Assign']
    assert dest == {'kind': {'Local': 0}, 'ty': out['ty']}
    assert rhs['Ref']['place'] == place and rhs['Ref']['kind'] == 'Shared'
    return {'Read': {'kind': {'Global': {'id': g['def_id'], 'generics': empty}}, 'ty': ty}}, slot, literal, rhs['Ref'], values


def only_index(crate, whole, body, ref, i, j):
    """No escaping reference or identity observation. Account for all
    three locals across the *whole* function, including after the loop.
    The element reference must immediately be dereferenced to copy a u8.
    """
    def uses(place, count):
        n = place['kind']['Local']
        assert sum(x.get('Local') == n for x in nodes(whole)) == count
        return [k for k in range(i, j) if any(x.get('Local') == n for x in nodes(body[k]))]

    start, fake, load = uses(ref, 3)
    view = {'kind': {'Projection': [ref, 'Deref']}, 'ty': {'Untagged': array(16)}}
    assert start == i and body[fake]['kind'] == {'Borrowck': {'FakeRead': view}}
    dst, val = body[load]['kind']['Assign']
    assert val['Ref']['place'] == view and val['Ref']['kind'] == 'Shared'
    assert dst['ty'] == {'Untagged': {'Ref': ['Erased', view['ty'], 'Shared']}}
    begin, step = uses(dst, 2)
    assert begin == load
    instruction = body[step]['kind']['Call']
    call, alias = instruction['call'], instruction['dest']
    table, offset = call['args']
    assert table == {'Move': dst}
    u8 = uint('U8', 0)['Untagged']['ty']
    usize = uint('Usize', 0)['Untagged']['ty']
    assert offset['Copy'][0]['ty'] == usize
    regular = call['func']['Regular']
    index = crate['fun_decls'][regular['kind']['Fun']]
    assert name(index) == 'core::array::Impl::index' and not index['item_meta']['is_local']
    assert regular['generics']['types'] == [u8, usize, u8]
    assert regular['generics']['const_generics'] == [uint('Usize', 16)]
    assert alias['ty'] == {'Untagged': {'Ref': ['Erased', u8, 'Shared']}}
    assert uses(alias, 2) == [step, step + 1]
    value, rhs = body[step+1]['kind']['Assign']
    assert value['ty'] == u8 and list(value['kind']) == ['Local']
    copied, _ = rhs['Use'][0]['Copy']
    assert copied == {'kind': {'Projection': [alias, 'Deref']}, 'ty': u8}


def inline_hex(crate, change):
    read, slot, literal, borrow, values = table(crate)
    f = local(crate, 'encode_hex_stack')
    locals_ = f['locals']['locals']
    loop, = [s['kind']['Loop'] for s in f['body']['statements'] if 'Loop' in s['kind']]
    body = loop['statements']
    hits = [(i, s['kind']['Assign'][0]) for i, s in enumerate(body)
            if 'Assign' in s['kind'] and s['kind']['Assign'][1] == {'Use': [read, 'Yes']}]
    assert len(hits) == sum(x == read for x in nodes(f['body'])) == 2
    # LLBC statement IDs are labels here, not branch targets. Allocate
    # distinct IDs for just the additional local storage and literal copies.
    next_id = 1 + max(x['id'] for x in nodes(crate['fun_decls']) if 'id' in x and 'span' in x)
    result, slots = body.copy(), locals_.copy()
    for i, ref in reversed(hits):
        n = ref['kind']['Local']
        assert ref['ty']['Untagged']['Ref'][1:] == [{'Untagged': array(16)}, 'Shared']
        assert i > 0 and body[i-1]['kind'] == {'StorageLive': n}
        j, = [j for j, x in enumerate(body) if x['kind'] == {'StorageDead': n}]
        assert i < j and (i == hits[1][0] or j < hits[1][0]), 'overlapping table loans'
        only_index(crate, f['body'], body, ref, i, j)
        here = body[i]
        idx = len(slots)
        slots.append(slot | {'index': idx, 'span': here['span']})
        addr = {'kind': {'Local': idx}, 'ty': slot['ty']}
        result[j+1:j+1] = [here | {'id': next_id+2, 'kind': {'StorageDead': idx}}]
        result[i:i+1] = [here | {'id': next_id, 'kind': {'StorageLive': idx}},
                         here | {'id': next_id+1, 'kind': {'Assign': [addr, literal]}},
                         here | {'kind': {'Assign': [ref, {'Ref': borrow | {'place': addr}}]}}]
        next_id += 3
    change(f['locals'], 'locals', slots)
    change(loop, 'statements', result)
    return values


def is_str(ty):
    _, pointee, kind = ty['Untagged']['Ref']
    return kind == 'Shared' and pointee['Untagged']['Adt']['builtin'] == 'Str'


def dynamic_box(crate, ty):
    box = ty['Untagged']['Adt']
    assert box['builtin'] == 'Box' and name(crate['type_decls'][box['id']]) == 'alloc::boxed::Box'
    dyn, = box['generics']['types']
    binder = dyn['Untagged']['DynTrait']['binder']
    clauses = binder['params']['trait_clauses']
    assert [name(crate['trait_decls'][c['trait_']['skip_binder']['id']]) for c in clauses] == [
        'core::error::Error', 'core::marker::Send', 'core::marker::Sync']
    assert binder['skip_binder'] == {'Untagged': {'TypeVar': {'Bound': [0, 0]}}}


def error_boundary(crate, change):
    """No inspection of a dyn value. Both forms of stdlib conversion are
    outside the program: we model new directly on its concrete arguments.
    Remove just its type-level witness and now-unused foreign From impl.
    """
    decls = crate['fun_decls']
    new = item(crate, 'fun_decls', 'alloc::io::error::Impl::new')
    assert new['body'] == 'Opaque' and not new['item_meta']['is_local']
    g, sig = new['generics'], new['signature']
    assert not (g['regions'] or g['outlives'] or g['const_generics'] or g['trait_type_constraints'])
    assert len(g['types']) == 1 and not sig['is_unsafe'] and not sig['is_variadic']
    kind, arg = sig['inputs']
    assert name(crate['type_decls'][kind['Untagged']['Adt']['id']]) == 'core::io::error::ErrorKind'
    assert name(crate['type_decls'][sig['output']['Untagged']['Adt']['id']]) == 'core::io::error::Error'
    assert sig['output'] == new['src']['InherentImpl']['self_ty']
    clause, = g['trait_clauses']
    into = clause['trait_']['skip_binder']
    assert name(crate['trait_decls'][into['id']]) == 'core::convert::Into'
    param, box = into['generics']['types']
    assert param == arg == {'Untagged': {'TypeVar': {'Free': 0}}}
    dynamic_box(crate, box)

    conv, = [f for f in decls if f and any('DynTrait' in n for n in nodes(f['signature']))]
    assert name(conv) == 'alloc::boxed::convert::Impl::from'
    assert conv['body'] == 'Opaque' and not conv['item_meta']['is_local']
    string, = conv['signature']['inputs']
    assert is_str(string)
    dynamic_box(crate, conv['signature']['output'])
    ix = conv['src']['TraitImpl']['impl_ref']['id']
    imp = crate['trait_impls'][ix]
    assert name(imp) == 'alloc::boxed::convert::Impl' and not imp['item_meta']['is_local']
    assert name(crate['trait_decls'][imp['impl_trait']['id']]) == 'core::convert::From'
    method, = imp['methods']
    assert method['skip_binder']['id'] == conv['def_id']

    users = ['Impl::check_poison', 'write_all_with']
    target = {'Fun': new['def_id']}
    assert sum(n == target for n in nodes(decls)) == len(users)
    for site in users:
        body = local(crate, site)
        call, = [n['call'] for n in nodes(body) if 'call' in n and
                 n['call']['func'].get('Regular', {}).get('kind') == target]
        k, msg = call['args']
        assert k['Move']['ty'] == kind and is_str(msg['Move']['ty'])
        args = call['func']['Regular']['generics']
        assert not args['regions'] and not args['const_generics']
        ty, = args['types']
        assert is_str(ty)
        proof, = args['trait_refs']
        witness = proof['skip_binder']['Untagged']
        assert witness['trait_decl_ref']['id'] == into['id']
        via = witness['kind']['TraitImpl']
        assert name(crate['trait_impls'][via['id']]) == 'core::convert::Impl'
        sub, = via['generics']['trait_refs']
        assert sub['skip_binder']['Untagged']['kind']['TraitImpl']['id'] == ix
        change(args, 'trait_refs', [])
    change(g, 'trait_clauses', [])
    change(decls, conv['def_id'], None)
    change(crate['trait_impls'], ix, None)
    removed = [{'Fun': conv['def_id']}, {'TraitImpl': ix}]
    ordered = crate['ordered_decls'].copy()
    for key in removed:
        (k, i), = key.items()
        ordered.remove({k: {'NonRec': i}})
    change(crate, 'ordered_decls', ordered)
    for k in ('item_names', 'short_names'):
        change(crate, k, [x for x in crate[k] if x['key'] not in removed])
    assert not any('DynTrait' in n for n in nodes(crate)), 'another dynamic type remains'
    return users


def libc_ordinal(crate, change):
    """Charon may number the locked crate libc#1 instead of libc.
    Rename only the root identifier, in both copies of each item path.
    Never coalesce two namespaces or change references (numeric IDs).
    """
    def root(path):
        node = path['Untagged']
        while node['parent'] is not None:
            node = node['parent']['Untagged']
        return node['elem'].get('Ident')

    roots = []
    origins = set()
    for entry in crate['item_names']:
        ident = root(entry['value'])
        if not ident or ident[0] != 'libc':
            continue
        (kind, i), = entry['key'].items()
        decl = crate[{'Fun': 'fun_decls', 'Global': 'global_decls'}[kind]][i]
        meta = decl['item_meta']
        assert decl['def_id'] == i and not meta['is_local'] and meta['name'] == entry['value']
        file = crate['files'][meta['span']['Untagged']['data']['file_id']]
        origin, sep, _ = file['name']['Local'].partition('/libc-0.2.191/src/unix/')
        assert sep and file['crate_name'] == 'libc', 'review libc source'
        origins.add(origin)
        roots.extend((ident, root(meta['name'])))

    # write and ESPIPE (global + initializer); also RWF_NOWAIT on Linux.
    assert len(origins) == 1 and len(roots) in (6, 10)
    assert len(roots) == sum(n.get('Ident', [None])[0] == 'libc' for n in nodes(crate))
    ordinal = roots[0][1]
    assert type(ordinal) is int and ordinal in (0, 1) and all(r == ['libc', ordinal] for r in roots)
    if ordinal:
        for ident in roots:
            change(ident, 1, 0)
    return ordinal


def adapt(source: Path, dest: Path) -> dict:
    """Fresh input with --no-dedup-serialized-ast. Keep every source
    coordinate, call, writeback and arithmetic instruction. Round-trip
    the output on disk, then undo just the recorded changes.
    """
    raw = source.read_bytes()
    doc = json.loads(raw)
    assert doc['charon_version'] == '0.1.341' and not doc['has_errors']
    crate = doc['translated']
    assert crate['crate_name'] == 'b3sum' and crate['preset'] == 'Aeneas'
    undo = []

    def change(obj, k, value):
        undo.append((obj, k, obj[k]))
        obj[k] = value

    ordinal = libc_ordinal(crate, change)
    delimiter_bytes = delimiter(crate, change)
    table_bytes = inline_hex(crate, change)
    sites = error_boundary(crate, change)
    with dest.open('xb') as f:
        f.write(json.dumps(doc, separators=(',', ':'), allow_nan=False).encode())
    translated = dest.read_bytes()
    assert json.loads(translated) == doc
    for obj, k, value in reversed(undo):
        obj[k] = value
    assert json.loads(raw) == doc, 'unaccounted LLBC edits'
    return {'libc_ordinal': ordinal, 'delimiter': delimiter_bytes, 'hex': table_bytes, 'error_sites': sites,
            'raw_sha256': sha256(raw).hexdigest(), 'adapted_sha256': sha256(translated).hexdigest()}
