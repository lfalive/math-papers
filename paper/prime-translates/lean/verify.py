"""Rebuild the finite variational bounds in a fresh directory with Lean and Mathlib 4.36.0.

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
    "BFibre": "cost_pos reciprocal fibre",
    "BPerm": "Profile.square_integrable Profile.weight same_weight weight_average append_apply append_vol",
    "BSimplex": "slice simplex",
    "BAdjacent": "Profile.T_int Profile.T_sq admissible_sq adjacent cost_bound",
    "BWeighted": "coef_step coef_nonneg energy_nonneg shift_mass weighted",
    "BRank": "rank_bound exponential",
    "BAtom": "Mark.pos Mark.compact Mark.atom_cont atom_ne Mark.atom_compact Mark.atom_sq Mark.single Mark.len_int energy_atom flat single_eq load_succ load_zero",
    "BDensity": "Mark.int Mark.avg_int Mark.mom_int Mark.mean_nn Mark.moment_nn normSq_nn decay_nn decay_le decay_step trial_end trial_profile",
    "BError": "ramp_err decayed_err trial_T trial_error",
    "BMass": "total_pos bound_shift loss used_load energy_lower",
    "BVariation": "big_mass small_defect comparison",
    "BWindow": "base_cont base_nn base_supp base_compact core normalizer mark_density cap_bound density_bound",
    "BBounds": "density_supp density_interval avg_bound moment_bound square_inv sq_bound",
    "BScale": "boost_pos boost_quad limit_bounds budget_bounds budget_cost budget_err cost_scale",
    "BAttain": "parameters trial_comparison attainable necessary",
    "BShell": "Shell.step_sum Shell.step_symm Shell.kernel_symm Shell.column_sum Shell.spectrum_sum Shell.inverse_one Shell.cancel Shell.reconstruct Shell.injective",
    "BOptimal": "Shell.size_pos Shell.uniform_sum Shell.uniform_spectrum Shell.tangent Shell.tangent_eq Shell.affine_sum Shell.optimal Shell.equality"
}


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
    with tempfile.TemporaryDirectory(prefix='bank-degree-') as d:
        env['LEAN_PATH'] = os.pathsep.join(map(str, [d, *libs]))
        count = 0
        for name, keys in CHECK.items():
            path = ROOT / (name + '.lean')
            source = path.read_bytes()
            print(path.name, hashlib.sha256(source).hexdigest(), flush=True)
            if re.search(rb'\b(sorry|admit|axiom|native_decide|bv_decide)\b', source):
                raise ValueError(path.name)
            tests = ''.join('#print axioms Bank.' + k + '\n' for k in keys.split())
            (Path(d) / path.name).write_bytes(source + b'\n' + tests.encode())
            cmd = [lean, '-j2', '-s131072', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
                   '-DmaxHeartbeats=4000000', '-DmaxSynthPendingDepth=3', '-o', name+'.olean', path.name]
            r = subprocess.run(cmd, cwd=d, env=env, encoding='utf-8', stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=600)
            print(r.stdout, end='', flush=True)
            if r.returncode or 'warning:' in r.stdout or 'error:' in r.stdout:
                raise RuntimeError(name)
            for key in keys.split():
                m = re.search(r"'Bank\." + re.escape(key) +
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
        print(f'OK: {len(CHECK)} modules, {count} axiom checks.')


if __name__ == '__main__':
    verify()
