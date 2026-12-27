"""Recheck the ranked pair budget from the public score table.
Usage: python -B RankFromScores.py path/to/finite/checks
Requires the same Torch + NVRTC setup as RankLists19.py.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import numpy as np

def inputs(path, src):
    n = 1<<19
    t,m,e,g,k,w,z = np.loadtxt(src/'Scores19.tsv.gz',dtype=np.int64).T
    targets=np.arange(n,2*n,2)
    assert np.array_equal(t,targets[targets%3!=0])
    a = np.zeros((n//2,5),np.uint64)
    b = np.zeros_like(a)
    p = np.zeros((n//2,2,2),np.uint64)
    ii=(t-n)//2
    a[ii,:4]=np.stack([m,e,g,k],axis=1)
    b[ii,:2]=np.stack([m,w],axis=1)
    p[ii,0,:]=np.stack([m,z],axis=1)
    # Only the two parity totals enter weights(), never the individual classes.
    for name,table in [('row19',a),('moment19',b),('parity19',p)]:
        np.save(path/(name+'.npy'),table)

def main():
    assert __debug__
    source=Path(sys.argv[1]).resolve()
    sys.path.insert(0,str(source))
    import RankLists19 as rl
    import RankMeans19 as rm
    with TemporaryDirectory(dir=Path.cwd(), prefix='rr19_') as d:
        path=Path(d)
        inputs(path,source)
        rl.ge.initialize()
        for cls in (1,2):
            rl.run(path,cls,False)
            rm.certify(path,cls)
            (path/f'rank19_{cls}.npz').unlink()
        print('OK',flush=True)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use assertions')
    main()
