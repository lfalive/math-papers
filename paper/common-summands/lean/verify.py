"""Rebuild the common-shift estimates in a fresh directory with Lean and Mathlib 4.36.0.

Run under lake env python verify.py in a matching Mathlib environment, or pass
--tools PATH for a directory containing lean-4.36.0-windows/ and leancheck/.
"""
from pathlib import Path
import argparse
import hashlib
import os
import re
import subprocess
import tempfile
import urllib.request

ROOT = Path(__file__).resolve().parent
CHECK = {
    "JSelect": "swaps bin_step scaled keep_ratio swap_sets lower_sum frequency common",
    "JScale": "twins_pos weight prime_cap short",
    "JLarge": "cap gain quota",
    "JSieve": "Triple.rate_bounds Triple.test_values Triple.test_zero Triple.test_sq Triple.tens_bound Triple.wt_nn Triple.pair_eq Triple.covariance Triple.pair_sum Triple.large_sieve Triple.total_eq Triple.moment_eq Triple.trunc_keeps_half",
    "JWheel": "Wheel.wt_nn Wheel.total_eq Wheel.moment_eq Wheel.trunc_keeps_half Wheel.mass_le Wheel.small",
    "JLoss": "large_factors removed",
    "JRows": "Triple.disc_bound Triple.prop Triple.apply_sieve",
    "JRadius": "radii overhead_small",
    "JMass": "Triple.cubic Triple.enough Triple.rows_cap",
    "JBatch": "few left coprime_shift popular many short_batch",
    "JTransfer": "expand patterns drop",
    "JArbitrary": "combine good_bound discarded arbitrary"
}


REV = 'fb0278707b463bf45a8361daec61519f67ee7032'
INPUTS = {
    'RoughShiftExceptionalSet': ('PriceInput', 'bc58f288d74451050e2d0c00ffc65185a3eae7ef4e90ba1b658f5689097ace3b'),
    'RoughFifthJointExceptions': ('FifthInput', 'fc2ec307a58ab9d5f1fbe3cf1dc0d1032860231a02f04b89eb299d3d239e143b'),
    'JointshiftJointShortWindow': ('WindowInput', '33d8a7f4eadbdd58bda10a016a739ee65004c659a660433447fdbb16d6c93ca0'),
    'JointshiftCheapDensityCap': ('CapInput', '8ec51df3416c557dafd4dd0a43dcdebad529644857741a6a9a5d3ec099ebb5ca'),
    'JointshiftMissDensity': ('MissInput', 'f810cf22fbd8287f7f660f506b9ca59ba4baa42ce928e2f298e2f8f29a120b2d'),
}


def interfaces(directory):
    """Prove the equality of the propositions using Lean, without copying proofs."""
    tests = []
    for module, (target, digest) in INPUTS.items():
        if str(directory) == 'fetch':
            url = ('https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/'
                   + REV + '/lean/Conjectures/Goldbach/' + module + '.lean')
            with urllib.request.urlopen(url, timeout=60) as f:
                data = f.read()
        else:
            data = (directory / (module+'.lean')).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError('Unexpected source: '+module)
        text = data.decode('utf-8')
        header = 'theorem Conjectures.Goldbach.' + module + ' : (by'
        statement = text.split(header, 1)[1].split(') := by', 1)[0]
        proof = ('by\n  simp only [ShiftBatch.WindowInput, ShiftBatch.Late, ShiftBatch.shifts]\n'
                 '  congr! 15') if target == 'WindowInput' else 'rfl'
        if target == 'FifthInput':
            proof = 'by\n  simp only [ShiftBatch.FifthInput, ShiftBatch.sparse]\n  congr! 15'
        # The published types locally bind some unused definitions.
        tests.append('set_option linter.unusedVariables false in\nexample : ShiftBatch.' +
                     target + ' = (by' + statement + ') := ' + proof + '\n')
        print('Checking interface:', module, digest, flush=True)
    return '\n'.join(tests)


def verify():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--tools', type=Path)
    arg.add_argument('--replay', action='store_true', help='also run leanchecker on local declarations')
    arg.add_argument('--interfaces', type=Path, help='fetch or path to the five published .lean files')
    opts = arg.parse_args()
    env = os.environ.copy()
    lean = 'lean'
    if opts.tools:
        tools = opts.tools.resolve()
        lean = tools / 'lean-4.36.0-windows/bin/lean.exe'
        packages = tools / 'leancheck/.lake/packages'
        libs = [p / '.lake/build/lib/lean' for p in packages.iterdir() if p.is_dir()]
    else:
        libs = [Path(p).resolve() for p in env.get('LEAN_PATH', '').split(os.pathsep) if p]
        lean = Path(subprocess.check_output([lean, '--print-prefix'], text=True).strip()) / 'bin' / (
            'lean.exe' if os.name == 'nt' else 'lean')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if 'version 4.36.0,' not in version:
        raise RuntimeError(version)
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix='common-shifts-') as d:
        env['LEAN_PATH'] = os.pathsep.join(map(str, [d, *libs]))
        count = 0
        for name in ['PrimePairSieve', *CHECK]:
            keys = CHECK.get(name, '')
            path = ROOT / (name + '.lean')
            if name == 'PrimePairSieve' and not path.exists():
                path = ROOT.parents[2] / 'Minimum' / path.name
            source = path.read_bytes()
            print(path.name, hashlib.sha256(source).hexdigest(), flush=True)
            if re.search(rb'\b(sorry|admit|axiom|native_decide|bv_decide)\b', source):
                raise ValueError(path.name)
            tests = ''.join('#print axioms ShiftBatch.' + k + '\n' for k in keys.split())
            if name == 'JArbitrary' and opts.interfaces:
                tests += '\n' + interfaces(opts.interfaces)
            (Path(d) / path.name).write_bytes(source + b'\n' + tests.encode())
            cmd = [lean, '-j2', '-s131072', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
                   '-DmaxHeartbeats=4000000', '-DmaxSynthPendingDepth=3', '-o', name+'.olean', path.name]
            r = subprocess.run(cmd, cwd=d, env=env, encoding='utf-8', stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=600)
            print(r.stdout, end='', flush=True)
            if r.returncode or 'warning:' in r.stdout or 'error:' in r.stdout:
                raise RuntimeError(name)
            for key in keys.split():
                m = re.search(r"'ShiftBatch\." + re.escape(key) +
                    r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", r.stdout)
                if not m or (m[1] and set(m[1].split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}):
                    raise ValueError(key)
                count += 1
            if opts.replay:
                checker = lean.with_name('leanchecker' + lean.suffix)
                # Run serially to limit peak working set.
                check = subprocess.run([checker, '-v', name], cwd=d, env=env, timeout=600,
                                       encoding='utf-8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                print(check.stdout, end='', flush=True)
                if check.returncode or f'replaying {name}' not in check.stdout:
                    raise RuntimeError('Replay failed for ' + name)
        print(f'OK: one prerequisite, {len(CHECK)} modules, {count} axiom checks.')


if __name__ == '__main__':
    verify()
