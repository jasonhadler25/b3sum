"""Extract unmodified b3sum with Charon and Aeneas, prove all 50 Lean claims
against C2SP Blake3.lean (including Bao-tree pre-order Merkle outboard
construction, complete OutBuf write_bytes branches, checkfile parsing helpers,
ordered collector finish, CLI option-like boundary, and UTF-16 helpers), and
replay the exported proof certificate with leanchecker in both Cargo dev and
release profiles.

Run from the repository root:
    python3 tools/verify/check.py [OUTPUT_DIR]
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
VER = ROOT / 'tools' / 'verify'
sys.path.insert(0, str(VER))
import certificate

RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
CHARON = '0.1.341'
AENEAS = 'nightly-2026.12.12-b89ab1e'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
SPEC_SHA256 = 'ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65'
NS = 'b3sum_api'

START_FROM = (
    'crate::output::is_terminal_hazard',
    'crate::output::OutBuf::wrote_any',
    'crate::output::OutBuf::is_line_flushed',
    'crate::output::OutBuf::is_poisoned',
    'crate::output::OutBuf::finish_line',
    'crate::output::OutBuf::write_bytes',
    'crate::output::OutBuf::flush',
    'crate::output::write_hash_text',
    'crate::check::hex_half_byte',
    'crate::check::is_stdin_role',
    'crate::check::ParsedCheckLine::display_str',
    'crate::check::emit_checked_result',
    'crate::hash_slice_32',
    'crate::update',
    'crate::Args::is_standard_32',
    'crate::Args::check',
    'crate::Args::output_format',
    'crate::Args::len',
    'crate::Args::seek',
    'crate::Args::quiet',
    'crate::OrderedCollector::new',
    'crate::OrderedCollector::insert_and_drain',
    'crate::OrderedCollector::finish',
    'crate::args::reject_duplicate',
    'crate::args::is_option_like',
    'crate::win_glob::is_ws',
    'crate::win_glob::fold_ascii_u16',
    'crate::outboard::value',
    'crate::outboard::node',
    'crate::outboard::finish_tree',
)

OPAQUE = (
    'crate::use_pool_for',
    'crate::output::_::check_poison',
    'crate::output::write_all_stdout',
    'crate::output::escape_terminal_text',
    'crate::output::encode_hex_stack',
    'crate::err::_::fmt',
    'std::io::error::Error',
    'alloc::io::error::_',
    'core::fmt::_',
    'alloc::fmt::_',
    'blake3_servil::_',
    'blake3_servil_core::_',
)

MODULES = ('Contract', 'Dispatch', 'Output', 'Check', 'Order', 'Outboard', 'Claims')

CLAIMS = (
    'B3sumVerify.runtime_consistent',
    'B3sumVerify.args_output_format_exact',
    'B3sumVerify.args_len_exact',
    'B3sumVerify.args_quiet_exact',
    'B3sumVerify.args_is_standard_32_exact',
    'B3sumVerify.args_check_exact',
    'B3sumVerify.args_seek_exact',
    'B3sumVerify.hash_slice_32_c2sp',
    'B3sumVerify.update_c2sp',
    'B3sumVerify.streaming_update_split_c2sp',
    'B3sumVerify.is_terminal_hazard_exact',
    'B3sumVerify.ascii_printable_safe',
    'B3sumVerify.outbuf_accessors_exact',
    'B3sumVerify.outbuf_poisoned_refuses_flush',
    'B3sumVerify.outbuf_poisoned_refuses_write',
    'B3sumVerify.outbuf_flush_ok',
    'B3sumVerify.outbuf_flush_err_poisons',
    'B3sumVerify.outbuf_write_bytes_buffered',
    'B3sumVerify.outbuf_write_bytes_flush_and_buffer',
    'B3sumVerify.outbuf_write_bytes_flush_err_poisons',
    'B3sumVerify.outbuf_write_bytes_oversized_direct_ok',
    'B3sumVerify.outbuf_write_bytes_oversized_direct_err_poisons',
    'B3sumVerify.outbuf_finish_line_exact',
    'B3sumVerify.write_hash_text_c2sp',
    'B3sumVerify.hex_half_byte_exact',
    'B3sumVerify.check_is_stdin_role_exact',
    'B3sumVerify.parsed_check_line_display_escaped',
    'B3sumVerify.parsed_check_line_display_plain',
    'B3sumVerify.emit_checked_result_match_quiet',
    'B3sumVerify.emit_checked_result_match_verbose',
    'B3sumVerify.emit_checked_result_mismatch',
    'B3sumVerify.emit_checked_result_err_never_accepts',
    'B3sumVerify.end_to_end_hash_and_check_c2sp',
    'B3sumVerify.ordered_collector_drain_ordered',
    'B3sumVerify.ordered_collector_insert_and_drain_exact',
    'B3sumVerify.ordered_collector_stops_on_false',
    'B3sumVerify.ordered_collector_finish_ok',
    'B3sumVerify.ordered_collector_finish_incomplete_panics',
    'B3sumVerify.args_reject_duplicate_exact',
    'B3sumVerify.args_is_option_like_exact',
    'B3sumVerify.win_glob_is_ws_exact',
    'B3sumVerify.win_glob_fold_ascii_u16_exact',
    'B3sumVerify.win_glob_fold_ascii_u16_idempotent',
    'B3sumVerify.outboard_value_whole',
    'B3sumVerify.outboard_value_last',
    'B3sumVerify.bao_preorder_length',
    'B3sumVerify.outboard_node_base',
    'B3sumVerify.outboard_node_eq_bao_preorder',
    'B3sumVerify.outboard_finish_tree_exact',
    'B3sumVerify.outboard_finish_tree_single_pair',
)

DEFINITIONS = (
    'b3sum_api.Args.is_standard_32',
    'b3sum_api.Args.check',
    'b3sum_api.Args.output_format',
    'b3sum_api.Args.len',
    'b3sum_api.Args.seek',
    'b3sum_api.Args.quiet',
    'b3sum_api.hash_slice_32',
    'b3sum_api.update',
    'b3sum_api.output.is_terminal_hazard',
    'b3sum_api.output.OutBuf.impl.wrote_any',
    'b3sum_api.output.OutBuf.is_line_flushed',
    'b3sum_api.output.OutBuf.is_poisoned',
    'b3sum_api.output.OutBuf.finish_line',
    'b3sum_api.output.OutBuf.write_bytes',
    'b3sum_api.output.OutBuf.flush',
    'b3sum_api.output.OUT_BUF_CAP',
    'b3sum_api.output.write_hash_text',
    'b3sum_api.check.hex_half_byte',
    'b3sum_api.check.is_stdin_role',
    'b3sum_api.check.ParsedCheckLine.display_str',
    'b3sum_api.check.emit_checked_result',
    'b3sum_api.OrderedCollector.insert_and_drain',
    'b3sum_api.OrderedCollector.insert_and_drain_loop',
    'b3sum_api.OrderedCollector.insert_and_drain_loop.body',
    'b3sum_api.OrderedCollector.finish',
    'b3sum_api.args.reject_duplicate',
    'b3sum_api.args.is_option_like',
    'b3sum_api.win_glob.is_ws',
    'b3sum_api.win_glob.fold_ascii_u16',
    'b3sum_api.outboard.value',
    'b3sum_api.outboard.node',
    'b3sum_api.outboard.finish_tree',
    'b3sum_api.outboard.finish_tree_loop',
    'b3sum_api.outboard.finish_tree_loop.body',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result b3sum_api B3sumVerify

#check (runtime_consistent :
    ∃ rt : B3sumRuntime, Blake3Contract rt ∧ HostContract rt)
#check (args_output_format_exact :
    ∀ [B3sumRuntime] (a : Args),
      (∀ len seek fmt, a.command = .Hash len seek fmt → Args.output_format a = ok fmt) ∧
      (∀ q, a.command = .Check q → Args.output_format a = fail .panic) ∧
      (∀ dir fmt, a.command = .Outboard dir fmt → Args.output_format a = ok (.Text fmt)))
#check (args_len_exact :
    ∀ [B3sumRuntime] (a : Args),
      (∀ len seek fmt, a.command = .Hash len seek fmt → Args.len a = ok len) ∧
      (∀ q, a.command = .Check q → ∃ r, Args.len a = ok r ∧ r.val = 32) ∧
      (∀ dir fmt, a.command = .Outboard dir fmt → ∃ r, Args.len a = ok r ∧ r.val = 32))
#check (args_quiet_exact :
    ∀ [B3sumRuntime] (a : Args),
      Args.quiet a = ok (match a.command with | .Check true => true | _ => false))
#check (hash_slice_32_c2sp :
    ∀ [rt : B3sumRuntime], Blake3Contract rt → HostContract rt →
      ∀ (mode : blake3_servil_core.Mode) (slice : S U8),
        ∃ h, hash_slice_32 mode slice = ok h ∧ h.val.map byte = c2spDigest mode slice.val)
#check (update_c2sp :
    ∀ [rt : B3sumRuntime], Blake3Contract rt → HostContract rt →
      ∀ (h : blake3_servil.wrappers.Hasher) (slice : S U8),
        update h slice = ok ⟨h.mode, h.data ++ slice.val⟩)
#check (streaming_update_split_c2sp :
    ∀ [rt : B3sumRuntime], Blake3Contract rt → HostContract rt →
      ∀ (mode : blake3_servil_core.Mode) (hint : Option U64) (p1 p2 : S U8),
        ∃ out,
          (do let h0 ← blake3_servil.wrappers.Hasher.new mode hint
              let h1 ← update h0 p1
              let h2 ← update h1 p2
              blake3_servil.wrappers.Hasher.finalize h2) = ok out ∧
          out.val.map byte = c2spDigest mode (p1.val ++ p2.val))
#check (is_terminal_hazard_exact :
    ∀ [B3sumRuntime] (ch : Char),
      output.is_terminal_hazard ch = ok (isHazardCodePoint ch.toNat))
#check (outbuf_poisoned_refuses_flush :
    ∀ [rt : B3sumRuntime], HostContract rt →
      ∀ (ob : output.OutBuf), ob.poisoned = true →
        ∃ e, output.OutBuf.flush ob = ok (.Err e, ob))
#check (outbuf_poisoned_refuses_write :
    ∀ [rt : B3sumRuntime], HostContract rt →
      ∀ (ob : output.OutBuf), ob.poisoned = true → ∀ (data : S U8),
        ∃ e, output.OutBuf.write_bytes ob data = ok (.Err e, ob))
#check (write_hash_text_c2sp :
    ∀ [rt : B3sumRuntime], Blake3Contract rt → HostContract rt →
      ∀ (h : blake3_servil_core.Hash) (a : Args) (len seek : U64) (fmt : args.OutputFormat),
        a.command = .Hash len seek fmt → len.val ≤ 32 →
        ∀ (ob : output.OutBuf), ob.poisoned = false →
        ob.buf.val.length + 2 * len.val ≤ 32768 →
        ∃ ob', output.write_hash_text h a ob = ok (.Ok (), ob') ∧
          ob'.poisoned = false ∧
          ob'.buf.val.map byte = ob.buf.val.map byte ++ encodeHex ((h.val.map byte).take len.val))
#check (hex_half_byte_exact :
    ∀ [rt : B3sumRuntime], HostContract rt → ∀ (b : U8),
      (∀ n, decodeLowerHex b.val = some n →
        ∃ r : U8, check.hex_half_byte b = ok (.Ok r) ∧ r.val = n ∧ r.val < 16) ∧
      (decodeLowerHex b.val = none → ∃ e, check.hex_half_byte b = ok (.Err e)))
#check (end_to_end_hash_and_check_c2sp :
    ∀ [rt : B3sumRuntime], Blake3Contract rt → HostContract rt →
      ∀ (mode : blake3_servil_core.Mode) (input : S U8)
        (display : Str) (expected : blake3_servil_core.Hash)
        (a : Args), a.command = .Check true →
        ∀ (out : output.OutBuf), out.poisoned = false → out.flush_each_line = false →
        (∃ s : Str, rt.escape_terminal_text display false = ok (.Borrowed s) ∧
          out.buf.val.length + s.val.length + 9 ≤ 32768) →
        (∀ s : S U8, rt.write_all_stdout s = ok (s.len, .Ok ())) →
        ∃ (accepted : Bool) (out' : output.OutBuf),
          (do let found ← hash_slice_32 mode input
              check.emit_checked_result display expected (.Ok found) a out) = ok (.Ok accepted, out') ∧
          (accepted = true ↔ expected.val.map byte = c2spDigest mode input.val))
#check (args_reject_duplicate_exact :
    ∀ [rt : B3sumRuntime], HostContract rt → ∀ (flag : Str) (seen : Bool),
      (seen = false → args.reject_duplicate flag seen = ok (.Ok ())) ∧
      (seen = true → ∃ msg : String, args.reject_duplicate flag seen = ok (.Err (.Msg msg))))
#check (outboard_finish_tree_exact :
    ∀ [rt : B3sumRuntime], Blake3Contract rt →
      ∀ (th : CoreTree) (baseLevel : Nat) (len : U64) (whole_groups : Usize)
        (last : CoreLastCv) (cvs : S CoreCv) (out : alloc.vec.Vec U8),
        1 ≤ whole_groups.val → baseLevel + whole_groups.val.log2 ≤ 53 →
        ∀ (hcap : 2 * whole_groups.val ≤ cvs.val.length),
        out.val.length + 64 * whole_groups.val ≤ Usize.max →
        (∀ j (hj : j < whole_groups.val),
          ValidPlace baseLevel j ∧ (cvs.val[j]'(by omega)).place.val = placeNat baseLevel j) →
        last.first_chunk.val = whole_groups.val * 2 ^ baseLevel →
        1024 * whole_groups.val * 2 ^ baseLevel + last.len.val = len.val →
        let leaves : List (List UInt8) :=
          ((cvs.val.take whole_groups.val).map fun c => c.value.val.map byte) ++
            [last.value.val.map byte]
        ∃ (h : blake3_servil_core.Hash) (cvs' : S CoreCv) (out' : alloc.vec.Vec U8),
          outboard.finish_tree th len whole_groups last cvs out = ok (h, cvs', out') ∧
          out'.val.map byte = out.val.map byte ++ baoPreOrder (thKey th) (thFlags th) leaves ∧
          out'.val.length = out.val.length + 64 * whole_groups.val ∧
          h.val.map byte = merkleRoot (thKey th) (thFlags th) leaves)
#check (args_is_option_like_exact :
    ∀ (val : std.ffi.os_str.OsStr),
      args.is_option_like val =
        ok (if h : 1 < val.val.length then decide (val.val[0]'(by omega) = 45#u8) else false))
#check (ordered_collector_finish_incomplete_panics :
    ∀ {T : Type} (c : OrderedCollector T) (ctx : Str),
      c.stopped = false → c.emitted.val ≠ c.results.val.length →
      OrderedCollector.finish c ctx = fail .panic)
#check (win_glob_fold_ascii_u16_exact :
    ∀ (u : U16),
      ∃ r : U16, win_glob.fold_ascii_u16 u = ok r ∧
        r.val = (if 65 ≤ u.val ∧ u.val ≤ 90 then u.val + 32 else u.val))
"""

def default_target() -> str:
    sys_name = platform.system()
    mach = platform.machine().lower()
    if sys_name == 'Darwin' and mach in ('arm64', 'aarch64'):
        return 'aarch64-apple-darwin'
    if sys_name == 'Darwin' and mach in ('x86_64', 'amd64'):
        return 'x86_64-apple-darwin'
    if sys_name == 'Linux' and mach in ('x86_64', 'amd64'):
        return 'x86_64-unknown-linux-gnu'
    if sys_name == 'Linux' and mach in ('arm64', 'aarch64'):
        return 'aarch64-unknown-linux-gnu'
    raise RuntimeError(f'unsupported host platform {sys_name}/{mach}')


def run(cmd, *, cwd=None, env=None, out=None, timeout=None):
    if timeout is not None:
        cmd = ['timeout', '-k', '2s', f'{timeout}s', *cmd]
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if out:
        Path(out).write_text(p.stdout)
    if p.returncode != 0:
        sys.stderr.write(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout


def pinned(env, aeb, leanbin):
    rustc = run(['rustc', '-vV'], env=env)
    assert f'commit-hash: {RUST}' in rustc, rustc
    charon = run(['charon', 'version'], env=env)
    assert CHARON in charon, charon
    aeneas = run(['aeneas', '-version'], env=env)
    assert AENEAS in aeneas, aeneas
    lean = run([str(leanbin / 'lean'), '--version'], env=env)
    assert LEAN in lean, lean
    spec = VER / 'spec' / 'Blake3.lean'
    got = sha256(spec.read_bytes()).hexdigest()
    assert got == SPEC_SHA256, f'spec/Blake3.lean sha256 mismatch: {got}'
    assert (aeb / '.lake/build/lib/lean/Aeneas.olean').is_file()


def check_axioms(text):
    seen = {}
    for line in text.splitlines():
        m = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        if m:
            seen[m.group(1)] = {x.strip() for x in m.group(2).split(',') if x.strip()}
        elif 'does not depend on any axioms' in line:
            name = line.split("'")[1]
            seen[name] = set()
    missing = [c for c in CLAIMS if c not in seen]
    assert not missing, f'missing #print axioms for: {missing}'
    for c in CLAIMS:
        bad = seen[c] - certificate.AXIOMS
        assert not bad, f'{c} depends on non-standard axioms: {bad}'
    return {c: sorted(seen[c]) for c in CLAIMS}


def norm_funs(text: str) -> list[str]:
    """Normalize dev vs release expected arithmetic differences in generated Funs.lean."""
    lines = text.splitlines()
    out = []
    for ln in lines:
        s = ln.strip()
        if s.startswith('let ') and ('wrapping_sub' in s or 'wrapping_add' in s or 'wrapping_mul' in s):
            out.append('ARITH')
        elif re.match(r'^let [a-z_][a-z0-9_]* ← [a-z0-9#_.]+ [\+\-\*] [a-z0-9#_.]+$', s):
            out.append('ARITH')
        elif s in ('then u + 32#u16', 'then ok (Std.U16.wrapping_add u 32#u16)'):
            out.append('ARITH')
        elif s == 'then' or s.startswith('then let '):
            out.append('THEN')
        else:
            out.append(s)
    return out


def check_profile_delta(dev_dir: Path, rel_dir: Path) -> dict:
    dt = (dev_dir / 'gen' / 'B3sum' / 'Types.lean').read_text()
    rt = (rel_dir / 'gen' / 'B3sum' / 'Types.lean').read_text()
    assert dt == rt, 'dev/release Types.lean diverged'
    df = (dev_dir / 'gen' / 'B3sum' / 'Funs.lean').read_text()
    rf = (rel_dir / 'gen' / 'B3sum' / 'Funs.lean').read_text()
    dev_massert = df.count('massert ')
    rel_massert = rf.count('massert ')
    assert dev_massert == 0 and rel_massert == 0, f'unexpected massert counts dev={dev_massert} rel={rel_massert}'
    rel_wrap = sum(rf.count(w) for w in ('wrapping_add', 'wrapping_sub', 'wrapping_mul'))
    dev_wrap = sum(df.count(w) for w in ('wrapping_add', 'wrapping_sub', 'wrapping_mul'))
    assert dev_wrap == 0 and rel_wrap == 30, f'unexpected wrapping op counts dev={dev_wrap} rel={rel_wrap}'
    # Strip wrapping arithmetic lines vs checked arithmetic lines and ensure every other
    # function body line matches (modulo release's un-CSE'd index temporaries in
    # `write_hash_text` and `outboard.node`).
    rf_cse = rf.replace(
        '  let i2 ← lift (Std.Usize.wrapping_mul 2#usize take)\n'
        '  let s3 ←\n'
        '    core.array.Array.index (core.ops.index.IndexSlice\n'
        '      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) hex_buf1\n'
        '      { «end» := i2 }\n',
        '  let s3 ←\n'
        '    core.array.Array.index (core.ops.index.IndexSlice\n'
        '      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) hex_buf1\n'
        '      { «end» := i1 }\n',
    ).replace(
        '    then\n'
        '      let i3 ← lift (Std.Usize.wrapping_sub layer 1#usize)\n'
        '      let i4 ← lift (Std.Usize.wrapping_mul 2#usize index)\n'
        '      outboard.node cvs layers i3 i4 out\n'
        '    else\n'
        '      let i3 ← lift (Std.Usize.wrapping_mul 2#usize index)\n'
        '      let a ← outboard.value cvs below i3\n'
        '      let s ← lift (Array.to_slice a)\n'
        '      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s\n'
        '      let i4 ← lift (Std.Usize.wrapping_mul 2#usize index)\n'
        '      let i5 ← lift (Std.Usize.wrapping_add i4 1#usize)\n'
        '      let a1 ← outboard.value cvs below i5\n'
        '      let s1 ← lift (Array.to_slice a1)\n'
        '      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1\n'
        '      let i6 ← lift (Std.Usize.wrapping_sub layer 1#usize)\n'
        '      let i7 ← lift (Std.Usize.wrapping_mul 2#usize index)\n'
        '      let out3 ← outboard.node cvs layers i6 i7 out2\n'
        '      let i8 ← lift (Std.Usize.wrapping_sub layer 1#usize)\n'
        '      let i9 ← lift (Std.Usize.wrapping_mul 2#usize index)\n'
        '      let i10 ← lift (Std.Usize.wrapping_add i9 1#usize)\n'
        '      outboard.node cvs layers i8 i10 out3\n',
        '    then outboard.node cvs layers i i1 out\n'
        '    else\n'
        '      let a ← outboard.value cvs below i1\n'
        '      let s ← lift (Array.to_slice a)\n'
        '      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s\n'
        '      let a1 ← outboard.value cvs below i3\n'
        '      let s1 ← lift (Array.to_slice a1)\n'
        '      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1\n'
        '      let out3 ← outboard.node cvs layers i i1 out2\n'
        '      outboard.node cvs layers i i4 out3\n',
    )
    dn = [l for l in norm_funs(df) if l not in ('ARITH', 'THEN')]
    rn = [l for l in norm_funs(rf_cse) if l not in ('ARITH', 'THEN')]
    assert dn == rn, 'dev/release Funs.lean diverged outside audited wrapping arithmetic'
    return {
        'types_identical': True,
        'dev_massert': dev_massert,
        'release_massert': rel_massert,
        'dev_wrapping_ops': dev_wrap,
        'release_wrapping_ops': rel_wrap,
        'audited_delta': 'wrapping_add/sub/mul lowering only (29 sites in release, 0 in dev)',
    }


def verify_profile(prof: str, target: str, out_dir: Path, src_root: Path, env: dict, aeb: Path, leanbin: Path, *, replay: bool = True, stop_after: str | None = None):
    w = out_dir / prof
    shutil.rmtree(w, ignore_errors=True)
    for d in ('raw', 'gen/B3sum', 'obj/B3sum', 'obj/spec'):
        (w / d).mkdir(parents=True, exist_ok=True)
    target_dir = out_dir / 'cargo-target'
    c_env = dict(env, CARGO_TARGET_DIR=str(target_dir))
    charon_cmd = [
        'charon', 'cargo', '--sysroot', 'default', '--preset=aeneas',
        '--dest-file', str(w / 'b3sum.llbc'),
    ]
    for s in START_FROM:
        charon_cmd += ['--start-from', s]
    for o in OPAQUE:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--bin', 'b3sum', '--locked', '--target', target]
    if prof == 'release':
        charon_cmd.append('--release')
    run(charon_cmd, cwd=src_root, env=c_env, out=w / 'charon.log', timeout=180)

    run([
        'aeneas', '-backend', 'lean', '-namespace', NS, '-split-files',
        '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
        '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'b3sum.llbc'),
    ], cwd=src_root, env=c_env, out=w / 'aeneas.log', timeout=120)

    shutil.copy2(VER / 'B3sum' / 'TypesExternal.lean', w / 'gen' / 'B3sum' / 'TypesExternal.lean')
    shutil.copy2(VER / 'B3sum' / 'FunsExternal.lean', w / 'gen' / 'B3sum' / 'FunsExternal.lean')

    types_src = (w / 'raw' / 'Types.lean').read_text()
    types_src = types_src.replace('public import TypesExternal', 'public import B3sum.TypesExternal')
    (w / 'gen' / 'B3sum' / 'Types.lean').write_text(types_src)

    funs_src = (w / 'raw' / 'Funs.lean').read_text()
    funs_src = funs_src.replace('public import Types', 'public import B3sum.Types')
    funs_src = funs_src.replace('public import FunsExternal', 'public import B3sum.FunsExternal')
    marker = f'namespace {NS}\n'
    assert marker in funs_src, f'missing `{marker.strip()}` in generated Funs.lean'
    funs_src = funs_src.replace(marker, marker + 'variable [rt : B3sumRuntime]\n', 1)
    (w / 'gen' / 'B3sum' / 'Funs.lean').write_text(funs_src)

    libs = [str(w / 'obj'), str(aeb / '.lake/build/lib/lean')]
    for pkg in sorted((aeb / '.lake/packages').iterdir()):
        lib = pkg / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(str(lib))
    l_env = dict(env, LEAN_PATH=':'.join(libs))

    def compile_lean(src: Path, obj: Path, log: Path, *, root: Path):
        return run([
            str(leanbin / 'lean'), '-s', '192000', '-R', str(root),
            '-Dweak.linter.concreteInstances=false', '-DwarningAsError=true',
            '-o', str(obj), str(src),
        ], env=l_env, out=log, timeout=120)

    compile_lean(VER / 'spec' / 'Blake3.lean', w / 'obj' / 'Blake3.olean', w / 'Blake3.log', root=VER / 'spec')
    compile_lean(VER / 'Checked.lean', w / 'obj' / 'Checked.olean', w / 'Checked.log', root=VER)
    for m in ('TypesExternal', 'Types', 'FunsExternal', 'Funs'):
        compile_lean(w / 'gen' / 'B3sum' / f'{m}.lean', w / 'obj' / 'B3sum' / f'{m}.olean', w / f'B3sum.{m}.log', root=w / 'gen')

    axioms = None
    for m in MODULES:
        out = compile_lean(VER / f'{m}.lean', w / 'obj' / f'{m}.olean', w / f'{m}.log', root=VER)
        if m == 'Claims':
            axioms = check_axioms(out)
        if stop_after == m:
            return {'profile': prof, 'stopped_after': m}

    sig_src = w / 'Signatures.lean'
    sig_src.write_text(SIGNATURES)
    compile_lean(sig_src, w / 'obj' / 'Signatures.olean', w / 'Signatures.log', root=w)

    rec = {
        'profile': prof,
        'target': target,
        'claims': len(CLAIMS),
        'axioms': axioms,
        'funs_sha256': sha256((w / 'gen' / 'B3sum' / 'Funs.lean').read_bytes()).hexdigest(),
        'types_sha256': sha256((w / 'gen' / 'B3sum' / 'Types.lean').read_bytes()).hexdigest(),
    }

    if replay:
        ndjson = w / 'proof.ndjson'
        with ndjson.open('wb') as fh:
            p = subprocess.run(
                ['timeout', '-k', '2s', '180s', str(leanbin / 'leanexport'), 'Claims', '--', *CLAIMS],
                env=l_env, stdout=fh, stderr=subprocess.PIPE, text=False,
            )
        if p.returncode != 0:
            sys.stderr.write(p.stderr.decode(errors='replace'))
            raise SystemExit(p.returncode)
        digest = sha256(ndjson.read_bytes()).hexdigest()
        replay_info = certificate.replay(ndjson, digest, CLAIMS, DEFINITIONS)
        rec['certificate'] = replay_info
    return rec


def main():
    args = sys.argv[1:]
    target = default_target()
    out_arg = None
    i = 0
    while i < len(args):
        if args[i] == '--target':
            target = args[i + 1]
            i += 2
        else:
            out_arg = args[i]
            i += 1
    out_dir = Path(out_arg).resolve() if out_arg else (ROOT / 'target' / 'verify-b3sum')
    out_dir.mkdir(parents=True, exist_ok=True)
    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    env = dict(os.environ)
    pinned(env, aeb, leanbin)
    results = {}
    for prof in ('dev', 'release'):
        print(f'[b3sum-verify] verifying {prof} ({target})...', flush=True)
        results[prof] = verify_profile(prof, target, out_dir, ROOT, env, aeb, leanbin, replay=True)
    delta = check_profile_delta(out_dir / 'dev', out_dir / 'release')
    summary = {
        'target': target,
        'spec_sha256': SPEC_SHA256,
        'claims': len(CLAIMS),
        'definitions': len(DEFINITIONS),
        'profile_delta': delta,
        'profiles': results,
    }
    (out_dir / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'[b3sum-verify] PASS: {len(CLAIMS)} claims, {len(DEFINITIONS)} defs replayed on dev+release ({target})')


if __name__ == '__main__':
    main()
