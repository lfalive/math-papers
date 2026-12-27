"""Rebuild the prime-pair transfer in a fresh directory with Lean and Mathlib 4.36.0.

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
CHECK = {
    'PBase': 'standard second initial atSum atDiff atLeft atMul remove seed agreeOnFactors',
    'PWitness': 'rows test smallPair',
    'PFirst': 'model anchor extendPrime factor_data firstBlock',
    'PTransfer': 'onGood proper onPrimes cancelScale extendAll classification diagonal',
}


def verify():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--tools', type=Path)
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
    with tempfile.TemporaryDirectory(prefix='strict-prime-pairs-') as d:
        env['LEAN_PATH'] = os.pathsep.join(map(str, [d, *libs]))
        count = 0
        for name, keys in CHECK.items():
            path = ROOT / (name + '.lean')
            source = path.read_bytes()
            print(path.name, hashlib.sha256(source).hexdigest(), flush=True)
            if re.search(rb'\b(sorry|admit|axiom|native_decide|bv_decide)\b', source):
                raise ValueError(path.name)
            tests = ''.join('#print axioms PrimeLaw.' + k + '\n' for k in keys.split())
            (Path(d) / path.name).write_bytes(source + b'\n' + tests.encode())
            cmd = [lean, '-j2', '-s131072', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
                   '-DmaxHeartbeats=4000000', '-DmaxSynthPendingDepth=3', '-o', name+'.olean', path.name]
            r = subprocess.run(cmd, cwd=d, env=env, encoding='utf-8', stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=600)
            print(r.stdout, end='', flush=True)
            if r.returncode or 'warning:' in r.stdout or 'error:' in r.stdout:
                raise RuntimeError(name)
            for key in keys.split():
                m = re.search(r"'PrimeLaw\." + key +
                    r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", r.stdout)
                if not m or (m[1] and set(m[1].split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}):
                    raise ValueError(key)
                count += 1
        print(f'OK: {len(CHECK)} modules, {count} axiom checks.')


if __name__ == '__main__':
    verify()
