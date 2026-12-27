"""Rebuild the prime-pair classification in a fresh directory with Lean and Mathlib 4.36.0.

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
    "PBase": "standard side_odd side_mul second initial atSum atDiff atLeft atMul remove seed agreeOnFactors",
    "PWitness": "test rows smallPair",
    "PFirst": "model two_coprime four_coprime anchor timesTwo timesFour vanishing extendPrime factor_data firstBlock",
    "PTransfer": "onGood proper onPrimes cancelScale extendAll classification diagonal",
    "PSums": "Sift.mem_box Sift.mem_sqbox Sift.mass_one Sift.mass_card Sift.vol_nonneg Sift.sift_prime Sift.square_tail Sift.vol_le_mass Sift.vol_log Sift.vol_share Sift.mass_four Sift.mass_twelve",
    "PResidue": "Sift.mem_strip Sift.strip_mul Sift.count_strip Sift.strip_error",
    "POrthogonal": "Sift.abs_mu Sift.sq_mu Sift.invert Sift.inner Sift.orthogonal Sift.wave_prime Sift.ampl_prime",
    "PPair": "Sift.regroup Sift.pair_error Sift.double_abs Sift.wave_pair",
    "PSieve": "Sift.mem_pool Sift.weighted_error Sift.mean_square Sift.large_pool Sift.estimate",
    "PTail": "Sift.modulus_sq Sift.modulus_high Sift.modulus_pos Sift.modulus_dvd Sift.odds_sum Sift.all_sum Sift.sum_small Sift.sum_large Sift.cost",
    "PMark": "Sift.properties Sift.prime_card Sift.weak_bound Sift.exception_sum Sift.crude Sift.prefix_bound Sift.suffix_bound Sift.combined Sift.control_one Sift.control_even",
    "PExclude": "Sift.minus_residue Sift.choose_outside Sift.good_of_exclusions Sift.prime_avoid",
    "PBounds": "Sift.eighthRoot Sift.root_log Sift.error_budget Sift.large_avoid",
    "PPrime": "Sift.pool_one Sift.dyadic_pi Sift.moderate Sift.prime_choice Sift.prime_step",
    "PProgression": "Sift.even_totient Sift.pool_pnt Sift.eventual_mass Sift.progression",
    "PLift": "Sift.scale_cover Sift.scale_four Sift.cover_factor Sift.power_data Sift.lift_residue Sift.good_of_lift Sift.lift_large Sift.power_step strict_solutions with_one_diagonal all_pairs",
    "OStart": "OddPairs.initial",
    "OModels": "OddPairs.square_law OddPairs.flat_odd OddPairs.flat_mul OddPairs.flat_law OddPairs.mark_mul OddPairs.exotic_law",
    "OSeed": "OddPairs.atSum OddPairs.atDiff OddPairs.atLeft OddPairs.atMul OddPairs.remove OddPairs.seed OddPairs.agreeOnFactors",
    "OFirst": "OddPairs.Match.base OddPairs.timesTwo OddPairs.timesFour OddPairs.vanishing OddPairs.extendPrime OddPairs.factor_data OddPairs.firstBlock OddPairs.onGood OddPairs.onPrimes",
    "OTwice": "OddPairs.choose_anchor OddPairs.twice_large",
    "OExtend": "OddPairs.Match.small OddPairs.matching_sum OddPairs.Match.agree",
    "OZero": "OddPairs.vanish_at_odd_primes OddPairs.degenerate OddPairs.Degenerate.pair",
    "OClass": "OddPairs.identify OddPairs.classification OddPairs.Agrees.pair OddPairs.strict_iff OddPairs.one_diagonal OddPairs.all_iff",
    "OBlock": "OddPairs.block_one OddPairs.block_mul OddPairs.witness_mul OddPairs.Degenerate.zero OddPairs.forced_zero OddPairs.block_prime_power OddPairs.dyadic_iff",
    "OSingle": "OddPairs.Agrees.strict OddPairs.single_pair OddPairs.single_and_diagonal OddPairs.exotic_except OddPairs.exotic_fails OddPairs.unit_counterexample"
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
                m = re.search(r"'PrimeLaw\." + re.escape(key) +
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
