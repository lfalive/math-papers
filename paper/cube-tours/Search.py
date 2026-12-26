"""Optional numerical search for the certificates, outside the verification."""
from math import comb
from pathlib import Path
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from scipy.optimize import linprog
from Cube14 import check, D, d

L = 10**13

def corners():
    return np.array([[sum((-1)**j*comb(m,j)*comb(d-m,k-j)
                          for j in range(k+1))/comb(d,k) for k in range(1,d+1)]
                     for m in range(d+1)])


def constraints(i, base):
    rows = []
    for m in range(d+1):
        if m*D*D >= d*i*i:
            rows.append(base[m])
            continue
        for f in range(1, d-m+1):
            p = ((d*i*i-m*D*D)/(f*D*D))**0.5
            if p >= 1:
                continue
            w = np.array([comb(f,j)*p**j*(1-p)**(f-j) for j in range(f+1)])
            rows.append(w @ base[m:m+f+1])
    return np.array(rows)


def find():
    base = corners()
    best = 10**100
    for i in range(4400, 6534):
        A = constraints(i, base)
        sol = linprog(np.ones(d), A, -np.ones(len(A)), bounds=(0, None))
        if not sol.success:
            continue
        c = [0]+[max(0, round(L*a/comb(d,j))) for j,a in enumerate(sol.x,1)]
        value = max(A @ np.array([c[j]*comb(d,j) for j in range(1,d+1)]))
        c[0] = int(-value-10**6)
        if c[0] <= 0:
            continue
        cost = sum(comb(d,j)*c[j] for j in range(d+1))//c[0]
        if cost*1001 >= best*1000:
            continue
        require_cost, tests = check(i,c)
        if require_cost != cost:
            raise ValueError(i)
        best = cost
        yield i,c


if __name__ == "__main__":
    path = Path(__file__).with_name("candidate-polynomials.txt")
    if path.exists():
        raise SystemExit(f"Move the existing {path.name} before another search.")
    rows = [" ".join(map(str, [i, *c])) for i,c in find()]
    with path.open("x",encoding="ascii") as out:
        out.write("\n".join(rows)+"\n")
    print(len(rows), "polynomials in", path.name)
