"""Optional floating-point search for a nested sequence of polynomials.

The solver sees a sample of cardinalities at each scale. Layers.py
independently verifies all integer cardinalities, with no solver needed.
"""
from math import ceil, comb
import os
from pathlib import Path
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from Layers import D, S, d, layer_sum

indices = list(range(6528, 4399, -16))
base = np.array([[sum((-1)**j*comb(m,j)*comb(d-m,k-j) for j in range(k+1))/comb(d,k)
                  for k in range(d+1)] for m in range(d+1)])


def extremals(target):
    yield from base[ceil(target):]
    for m in range(ceil(target)):
        for f in range(ceil(target)-m, d-m+1):
            p = ((target-m)/f)**0.5
            weights = [comb(f,j)*p**j*(1-p)**(f-j) for j in range(f+1)]
            yield np.array(weights) @ base[m:m+f+1]


def samples(rows):
    part = linprog(np.ones(d), rows[:,1:], -np.ones(len(rows)), bounds=(0,None))
    if not part.success:
        raise RuntimeError(part.message)
    end = max(15, 2*ceil(part.fun+2))
    if end < 100:
        return range(1, end+1)
    return set(range(1,40)) | {r*end//100 for r in range(1,101)}


def solve():
    # Coefficient variables are normalized by binomial(d,k).
    n = len(indices)
    width = n*(d+1)
    coeffs = np.arange(width).reshape(n, d+1)
    cost = width+np.arange(n)
    row, col, values, rhs = [], [], [], []
    scale = 10**6

    def add(data, bound):
        for key, value in data.items():
            if abs(value)>1e-18:
                row.append(len(rhs))
                col.append(key)
                values.append(value)
        rhs.append(bound)

    previous = (2/3)**0.5
    for j,i in enumerate(indices):
        t = i/D
        gain = previous**d-t**d
        previous = t
        c = coeffs[j]
        if j+1<n:
            for v,w in zip(c,coeffs[j+1]):
                add({v:-1,w:1},0)
        matrix = np.array(list(extremals(d*t*t)))
        for point in matrix:
            add(dict(zip(c,point)),0)
        for size in samples(matrix):
            data = [-size*(size-1)] + [size]*d
            form = dict(zip(c,data))
            form[cost[j]] = -1
            if j+1<n:
                form.update((k,-v) for k,v in zip(coeffs[j+1],data))
            add(form,-scale*gain*max(size-2,0))

    A = coo_matrix((values,(row,col)),shape=(len(rhs),width+n)).tocsr()
    result = linprog(np.r_[np.zeros(width),np.ones(n)], A, rhs, bounds=(0,None))
    if not result.success:
        raise RuntimeError(result.message)
    return result.x[coeffs]/scale


def integral(values):
    rows = []
    previous = [0]*(d+1)
    for i,vector in reversed(list(zip(indices,values))):
        row = [max(round(S*v/comb(d,j)),0) for j,v in enumerate(vector)]
        row[0] -= 10**6
        row = [max(x,y) for x,y in zip(row,previous)]
        row[0] = max(row[0],previous[0]+10**4)
        rows.append([i,*row])
        previous = row
    return list(reversed(rows))


if __name__ == "__main__":
    path = Path(__file__).with_name("candidate-layers.txt")
    if path.exists():
        raise SystemExit(f"Move the existing {path.name} before another search.")
    result = integral(solve())
    with path.open("x",encoding="ascii") as file:
        for row in result:
            print(*row,file=file)
    print(path.name, "exact upper bound:", layer_sum(path))
