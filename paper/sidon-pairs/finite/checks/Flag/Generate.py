"""Optional search for a rational certificate via Clarabel.

Usage: python -B Generate.py new-dual.txt
This is not part of the trusted verification procedure.
"""
import sys
from math import sqrt
from pathlib import Path
import clarabel
import numpy as np
from scipy.sparse import csc_matrix
from Check import Linear, Q, system, check, positive_semidefinite

def find(s, dynamic=True):
    kinds = [clarabel.ZeroConeT(len(s.equalities)),
             clarabel.NonnegativeConeT(len(s.inequalities))]
    A = s.equalities + s.inequalities
    for W in s.blocks:
        kinds.append(clarabel.PSDTriangleConeT(len(W)))
        for j in range(len(W)):
            for i in range(j+1):
                A.append(Linear(W[i][j])*(1 if i==j else sqrt(2)))
    ii, jj, vv = [], [], []
    rhs = np.zeros(len(A))
    for i,row in enumerate(A):
        for j,v in row.items():
            if j < 0:
                rhs[i] = float(v)
            elif v:
                ii.append(i)
                jj.append(j)
                vv.append(float(-v))
    mat = csc_matrix((vv, (ii,jj)), shape=(len(A), s.size))
    q = np.zeros(s.size)
    for j,x in s.target.items():
        q[j] = float(x)
    params = clarabel.DefaultSettings()
    params.max_iter = 200
    params.verbose = False
    params.tol_gap_abs = params.tol_gap_rel = params.tol_feas = 1e-9
    params.max_threads = 1
    params.dynamic_regularization_enable = dynamic
    result = clarabel.DefaultSolver(csc_matrix((s.size,s.size)), q, mat, rhs, kinds, params).solve()
    return iter(result.z)


def round_solution(s, it):
    den = 10**12
    out = [str(den)]
    for _ in s.equalities:
        out.append(str(round(next(it)*den)))
    for _ in s.inequalities:
        out.append(str(max(0, round(next(it)*den))))
    for block in s.blocks:
        n = len(block)
        W = [[0]*n for _ in range(n)]
        for j in range(n):
            for i in range(j+1):
                z = round(next(it)*den/(1 if i==j else sqrt(2)))
                W[i][j] = W[j][i] = z
        step = 1
        while True:
            try:
                positive_semidefinite(W)
                break
            except AssertionError:
                for i in range(n):
                    W[i][i] += step
                step *= 2
        out.append(' '.join(str(W[i][j]) for j in range(n) for i in range(j+1)))
    return out


def main(path):
    s = system(18)
    rows = round_solution(s, find(s))
    data = list(map(int, ' '.join(rows).split()))
    results = [check(system(h), data) for h in range(19)]
    print([int(r*10**9) for r in results])
    assert min(results) >= Q(1,1000)
    with path.open('x', encoding='ascii', newline='\n') as f:
        f.write('\n'.join(rows)+'\n')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main(Path(sys.argv[1]))
