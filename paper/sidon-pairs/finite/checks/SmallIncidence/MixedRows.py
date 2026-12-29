"""One colour of every target divisible by three. No cached row data."""
from pathlib import Path
import sys
import math
import time

import numpy as np
from scipy.fft import rfft

HERE = Path(__file__).resolve().parent
CHECKS = HERE.parent
sys.path[:0] = [str(CHECKS), str(CHECKS / "Flag")]
import GoldEnergy as ge
import DeletionPhase as dp
from SmallRows import points
from Phase19 import N, BATCH
from GoldEnergy import api, V, C, get, put

def energy_source(size, bound):
    raw = SOURCE(size, bound)
    change = b"if constexpr (NN==4*BOUND)y=value*x;"
    assert raw.count(change) == 1
    return raw.replace(change, b"if ((tid%NN)%3==(js[row]-1)%3)y=value*x;")


SOURCE = ge.source


def transform_source(n):
    raw = (CHECKS / "Phase19.cu").read_bytes()
    for src, dest in [
        (b"x=3*(i%N)+(2*(j-1))%3", b"x=3*(i%N)"),
        (b"x<N/4 || y<N/4", f"x<{n//4} || y<{n//4}".encode()),
        (b"j<=87381", b"j==0"),
        (b"fabs(x)<100 && fabs(y)<100", b"fabs(x)<2000 && fabs(y)<2000"),
    ]:
        assert raw.count(src) == 1
        raw = raw.replace(src, dest)
    return raw


def phase(run, labels, counts):
    pr, w, u, X, F, J, T, D = run.ptr
    n = len(labels)
    assert 0 < n <= BATCH and np.all(counts > 0)
    put(J, np.array([labels, counts], np.uint32).T.copy())
    for p, b in ((T, 4*n), (D, 16*n)):
        api(ge.cuda.cuMemsetD8_v2, p, 0, C.c_size_t(b))

    def fire(name, blocks, *args):
        params = (V*len(args))(*(C.addressof(p) for p in args))
        api(ge.cuda.cuLaunchKernel, run.F[name], blocks, 1, 1, 128, 1, 1, 0, None, params, None)

    fire("rows", N*n//128, X, pr, J, T)
    for p in (0, 1):
        if p:
            fire("pack", N*n//128, X, F, u)
        fire("first", N*n//2048, X, w)
        fire("second", N*n//1024, X, w)
        fire("last", N*n//1024, X, w, F, D, C.c_uint(p))
    assert np.array_equal(get(T, np.empty(n, np.uint32)), counts)
    z = get(D, np.empty((n, 4), np.uint32))
    assert int(z.max()) < 2_000_000_000
    return z


def ceil(a,b):
    return (a+b-1)//b


def direct(pr, j):
    x = points(pr, j)
    x = x[x % 3 == 0] // 3
    a = np.bincount(x, minlength=N)
    f = rfft(a)
    r = np.rint(np.fft.irfft(np.abs(f)**2)).astype(np.int64)
    y = np.r_[f[:-1], f[-1:0:-1]]
    u = np.abs(y / len(x))**3
    return (len(x), int(r @ r), int((r*r) @ r), int(r[1:].max()),
            np.array([u.mean(), u[::2].mean()]) * 1e12)


def verify(k):
    n = 1 << k
    t0 = time.perf_counter()
    pr = ge.primebits(n)
    pr[1] = 0
    labels = np.arange((n//2+2)//3*3, n, 3, dtype=np.uint32)
    ref = set(np.linspace(0,len(labels)-1,17,dtype=int))
    ge.source = energy_source
    try:
        eng = ge.Run(1 << 20, n//4, BATCH, pr)
    finally:
        ge.source = SOURCE
    caps = [0]*5
    minimum = n
    with eng:
        prev = dp.kernel
        dp.kernel = transform_source
        try:
            ph = dp.Phase(pr, np.ones(N//2+1, np.float64))
        finally:
            dp.kernel = prev
        try:
            for start in range(0,len(labels),BATCH):
                a = labels[start:start+BATCH]
                lengths, energy, peak, cubes, _ = eng.run(a)
                assert np.all((lengths % 2 == 0) & (lengths < 20000))
                fl = phase(ph, a, lengths//2)[:, :2]
                for r, label in enumerate(a):
                    m = int(lengths[r])//2
                    e, d, g = int(energy[r]), int(cubes[r]), int(peak[r])
                    minimum = min(minimum,m)
                    line = [ceil(10**9*e,6*m**4),ceil(10**15*d,8*m**6),
                            ceil(10**9*g,2*m*m),int(fl[r,0])+1000,int(fl[r,1])+1000]
                    caps = list(map(max,caps,line))
                    if start+r in ref:
                        count, e0,d0,g0,F = direct(pr,int(label))
                        assert (count,6*e0,8*d0) == (m,e,d) and 2*g0<=g
                        assert np.max(np.abs(F-fl[r]))<1.001
                if start % (BATCH*512) == 0:
                    print(k,start,len(labels),minimum,caps,round(time.perf_counter()-t0,2),flush=True)
        finally:
            ph.stop()
    from fractions import Fraction as Q
    m,E,D,T,G = {
        16:(714,'78.285','97.122','161.1','321.532'),
        17:(1278,'38.649','48.042','79.4','169.388'),
        18:(2328,'19.024','23.176','37.9','87.194'),
    }[k]
    assert minimum>=m and caps[0]<=Q(E)*1000 and caps[1]<=Q(D)**2*1000
    assert caps[2]<=Q(G)*1000 and max(caps[3:])<=Q(T)*10**6
    print("RESULT",k,len(labels),minimum,caps,round(time.perf_counter()-t0,2),flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    assert all(ge.P % q for q in range(2, math.isqrt(ge.P)+1))
    assert pow(ge.G, (ge.P-1)//2, ge.P) == ge.P-1
    ge.initialize()
    try:
        for k in (16,17,18):
            verify(k)
    finally:
        api(ge.cuda.cuDevicePrimaryCtxRelease_v2, 0)
