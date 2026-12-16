"""Read the two fixed eq_32 integer templates in the locked core crate.

Only a value interpretation: two readable 32-byte arrays, little-endian
loads, independent scratch registers. Not a Rust memory model, machine-code
verifier, register allocator, or proof of constant time. There is no slot
for the answer to a comparison. The executable host check is separate.
"""
from hashlib import sha256
import re


def template(source: str, arm: bool) -> list[str]:
    start = 'pub(crate) fn eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {'
    assert source.count(start) == 1
    body = source.split(start)[1].split('\n}', 1)[0]
    x86 = '#[cfg(all(target_arch = "x86_64", not(miri)))]'
    a64 = '#[cfg(all(target_arch = "aarch64", not(miri)))]'
    head, variants = body.split(x86)
    assert ' '.join(head.split()) == '#[cfg(any(miri, target_arch = "arm", target_arch = "riscv64"))] { eq_32_portable(a, b) }'
    intel, apple = variants.split(a64)
    selected = apple if arm else intel
    lines = [s.strip() for s in selected.splitlines() if s.strip() and not s.strip().startswith('//')]
    assert lines[:4] == ['{', 'let out: u64;' if arm else 'let out: u8;', 'unsafe {', 'core::arch::asm!(']
    regs = ('a0', 'a1', 'b0', 'b1', 't') if arm else ('acc', 'tmp')
    suffix = ['a = in(reg) a.as_ptr(),', 'b = in(reg) b.as_ptr(),',
              *(f'{r} = out(reg) _,' for r in regs),
              'out = lateout(reg) out,' if arm else 'out = lateout(reg_byte) out,',
              'options(pure, readonly, nostack),', ');', '}', 'out != 0', '}']
    assert lines[17:] == suffix
    instructions = lines[4:17]
    assert all(s.startswith('"') and s.endswith('",') for s in instructions)
    return [s[1:-2] for s in instructions]


def loads(ins: list[str], arm: bool) -> list[str]:
    """Accept only the two small straight-line vocabularies used here.
    Emit names from fixed alphabets and checked natural offsets only.
    """
    live = set()
    code = []
    assert len(ins) == 13
    for s in ins[:11]:
        if arm:
            pair = re.fullmatch(r'ldp \{(a[01]|b[01]|t)\}, \{(a[01]|b[01]|t)\}, \[\{([ab])\}(, #16)?\]', s)
            if pair:
                x, y, ptr, hi = pair.groups()
                assert x != y
                off = 16 if hi else 0
                code.extend([f'let {x} := load {ptr} {off} (by decide)', f'let {y} := load {ptr} {off + 8} (by decide)'])
                live.update((x, y))
                continue
            m = re.fullmatch(r'(eor|orr) \{(a[01]|b[01]|t)\}, \{(a[01]|b[01]|t)\}, \{(a[01]|b[01]|t)\}', s)
            assert m, s
            op, dst, x, y = m.groups()
            assert {x, y} <= live
            code.append(f'let {dst} := {x} {"^^^" if op == "eor" else "|||"} {y}')
        else:
            mem = re.fullmatch(r'(mov|xor) \{(acc|tmp)\}, qword ptr \[\{([ab])\}(?: \+ (8|16|24))?\]', s)
            if mem:
                op, dst, ptr, off = mem.groups()
                assert op == 'mov' or dst in live
                rhs = f'load {ptr} {off or 0} (by decide)'
                if op == 'xor':
                    rhs = f'{dst} ^^^ {rhs}'
                code.append(f'let {dst} := {rhs}')
            else:
                m = re.fullmatch(r'(or|xor) +\{(acc|tmp)\}, \{(acc|tmp)\}', s)
                assert m, s
                op, dst, other = m.groups()
                assert {dst, other} <= live
                code.append(f'let {dst} := {dst} {"|||" if op == "or" else "^^^"} {other}')
        live.add(dst)
    acc = 'a0' if arm else 'acc'
    assert acc in live
    assert ins[11:] == (['cmp {a0}, #0', 'cset {out}, eq'] if arm else ['test {acc}, {acc}', 'sete {out}'])
    w = 64 if arm else 8
    code += [f'let equal := decide ({acc} = 0#64)', f'let out : BitVec {w} := if equal then 1#{w} else 0#{w}',
             f'decide (out ≠ 0#{w})']
    return code


def generate(source: str, arm: bool) -> tuple[bytes, dict]:
    instructions = template(source, arm)
    lines = loads(instructions, arm)
    lean = ('module\npublic import Api.Loads\n@[expose] public section\nnamespace CoreDigest\n\n'
            'def eq32 (a b : Operand) : Bool :=\n' + ''.join(f'  {s}\n' for s in lines) + 'end CoreDigest\n').encode()
    return lean, {'instructions': instructions, 'sha256': sha256(lean).hexdigest()}
