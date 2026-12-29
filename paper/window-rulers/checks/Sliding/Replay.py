"""Lean 4.36.0 replay. Put lean and Mathlib on PATH and LEAN_PATH, respectively."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile
import time

ROOT=Path(__file__).resolve().parent
TARGETS=["PrimePairSieve.Sparse.Sliding."+s for s in ("all24","reserved24")]
PARTS=28
MODULES=["SlidingDigits","SlidingPrime","SlidingRows","SlidingAnchor","SlidingGlue"]
MODULES.extend(f"Cells/Sliding{i:02}" for i in range(PARTS))
MODULES.extend(['SlidingAll','SlidingBatch'])


def configure(cache):
    env=os.environ.copy()
    libraries=[str(cache)]
    if env.get('LEAN_PATH'):libraries.append(env['LEAN_PATH'])
    env['LEAN_PATH']=os.pathsep.join(libraries)
    tool=shutil.which('lean',path=env['PATH'])
    if not tool:raise RuntimeError('Lean 4.36.0 required')
    return tool,env


def replay(cache,kernel):
    tool,env=configure(cache)
    def run(args):
        result=subprocess.run([tool]+args,cwd=ROOT,env=env,stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        report=result.stdout.decode('utf8','replace')
        if report:print(report[:2000],flush=True)
        result.check_returncode()
        return report
    assert "4.36.0" in run(['--version'])
    (cache/'Cells').mkdir()
    flags=['-j1','-M4100','-DwarningAsError=true','-DautoImplicit=false',
           '-DrelaxedAutoImplicit=false']
    started=time.perf_counter()
    total=0
    for name in MODULES:
        print(f"{time.perf_counter()-started:.1f}s {name}",flush=True)
        src=ROOT/f'{name}.lean'
        report=run([*flags,'-R',str(ROOT),'-o',str(cache/f'{name}.olean'),str(src)])
        ax=re.findall(r"depends on axioms:\s*\[(.*?)\]",report,re.S)
        assert len(ax)==src.read_text('utf8').count('#print axioms ')
        for entry in ax:
            assert not ({a.strip() for a in entry.split(',')}-{'propext','Classical.choice','Quot.sound'})
        total+=len(ax)
    assert total==8 and TARGETS[-1] in report
    print(f"PASS {total} axiom checks at {time.perf_counter()-started:.1f}s",flush=True)
    if kernel:
        for name in MODULES:
            mod=name.replace('/','.')
            script=('import LeanChecker\nopen Lean\n#eval show IO Unit from do\n'
                    f'  let name := "{mod}"\n  replayFromImports name.toName\n'
                    '  IO.println ("replayed " ++ name)\n')
            (cache/'ReplayOne.lean').write_bytes(script.encode())
            log=run(['-j1','-M4100',str(cache/'ReplayOne.lean')])
            assert 'replayed '+mod in log
    print(f"PASS {len(MODULES)} modules at {time.perf_counter()-started:.1f}s",flush=True)


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel',action='store_true',help='also run LeanChecker on every module')
    args=parser.parse_args()
    if not __debug__:raise RuntimeError("assertions required")
    with tempfile.TemporaryDirectory(prefix='packed-windows-') as raw:
        replay(Path(raw),args.kernel)
