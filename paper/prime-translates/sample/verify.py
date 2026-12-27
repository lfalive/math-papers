"""Rebuild the prime bank sampling estimates in a fresh directory with Lean and Mathlib 4.36.0.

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

ROOT = Path(__file__).resolve().parent
PREREQS = "PrimePairSieve DenseWindow DyadicMinimum CriticalMoment BankBarrier BankFamilies LocalObstruction".split()
CHECK = {
    "MDraw": "one_draw power_lower",
    "MForce": "surv single_surv pot_mean pot_bounds",
    "MExp": "exp_descent lower_tail",
    "MOrbit": "Shell.pos Shell.cost Shell.mem Shell.sub Shell.size",
    "MHit": "hit_sub hit_bound hits",
    "MMean": "reciprocal_exp start comparison",
    "MLimit": "Sequence.slack Sequence.enough Sequence.growth Shell.weight_pos Shell.rate_nn Shell.buffer Sequence.margin block_score",
    "MShells": "reserve estimate",
    "MSharp": "scales typical",
    "MCells": "cell_self cell_eq cell_shell cells_shell cells_disjoint cells_cover compatible_cell",
    "MCount": "factor_count allowed_count avoid_count cell_size comp_size",
    "MSeries": "rate_cell profile_eq finite_euler",
    "MMono": "affine total mass_mod enlarge increasing",
    "MBenchmark": "primes_good primes_two euler_bound finite_bound euler_limit initial room sampling"
}


def source_for(name):
    path = ROOT / (name + '.lean')
    if name in PREREQS and not path.exists():
        path = ROOT.parent / path.name
    source = path.read_bytes()
    # Use only the required upstream portions, without unrelated problem statements.
    for base, stop, ns in [('CriticalMoment', b'lemma packet_limit ', 'Critical'),
                           ('LocalObstruction', b'lemma slice_deficit ', 'PrimeBank')]:
        if name == base and stop in source:
            source = source.partition(stop)[0].rstrip() + b'\n\nend PrimePairSieve.' + ns.encode() + b'\n'
    return source


def verify():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--tools', type=Path)
    arg.add_argument('--replay', action='store_true', help='also run leanchecker on local declarations')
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
    with tempfile.TemporaryDirectory(prefix='sample-prime-') as d:
        env['LEAN_PATH'] = os.pathsep.join(map(str, [d, *libs]))
        count = 0
        for name in [*PREREQS, *CHECK]:
            keys = CHECK.get(name, '')
            path = ROOT / (name + '.lean')
            source = source_for(name)
            print(path.name, hashlib.sha256(source).hexdigest(), flush=True)
            if re.search(rb'\b(sorry|admit|axiom|native_decide|bv_decide)\b', source):
                raise ValueError(path.name)
            tests = ''.join('#print axioms Pool.' + k + '\n' for k in keys.split())
            (Path(d) / path.name).write_bytes(source + b'\n' + tests.encode())
            cmd = [lean, '-j2', '-s131072', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
                   '-DmaxHeartbeats=4000000', '-DmaxSynthPendingDepth=3', '-o', name+'.olean', path.name]
            r = subprocess.run(cmd, cwd=d, env=env, encoding='utf-8', stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=600)
            print(r.stdout, end='', flush=True)
            if r.returncode or 'warning:' in r.stdout or 'error:' in r.stdout:
                raise RuntimeError(name)
            for key in keys.split():
                m = re.search(r"'Pool\." + re.escape(key) +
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
        print(f'OK: {len(PREREQS)} prerequisites, {len(CHECK)} sampling modules, {count} sampling axiom checks.')


if __name__ == '__main__':
    verify()
