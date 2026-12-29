"""Pure three-term frequency caps on the same cyclic lattice as MixedRows.py."""
import numpy as np
from MixedRows import CHECKS, dp, ge, N, BATCH, phase, api, points
from scipy.fft import rfft, irfft


def transform_source(n):
    raw = (CHECKS / "Phase19.cu").read_bytes()
    for src, dest in [
        (b"x<N/4 || y<N/4", f"x<{n//4} || y<{n//4}".encode()),
        (b"j<=87381", b"j==0"),
        (b"fabs(x)<100 && fabs(y)<100", b"fabs(x)<2000 && fabs(y)<2000"),
    ]:
        assert raw.count(src) == 1
        raw = raw.replace(src, dest)
    return raw


def verify(k):
    n = 1 << k
    pr = ge.primebits(n)
    pr[1] = 0
    labels = np.arange(n//2,n,dtype=np.uint32)
    labels = labels[labels%3 != 0]
    refs = set(np.linspace(0,len(labels)-1,17,dtype=int))
    raw = 2*irfft(rfft(pr,2*n)*rfft(pr[:n//4],2*n))
    counts = np.rint(raw[labels-1]).astype(np.int64)
    assert counts.min()>=714
    prev = dp.kernel
    dp.kernel = transform_source
    try:
        ph = dp.Phase(pr, np.ones(N//2+1,np.float64))
    finally:
        dp.kernel = prev
    best = 0
    try:
        for st in range(0,len(labels),BATCH):
            l = labels[st:st+BATCH]
            fl = phase(ph,l,counts[st:st+BATCH])[:, :2]
            best=max(best,int(fl.max()))
            for pos,j in enumerate(l):
                if st+pos in refs:
                    x = points(pr,int(j))
                    assert np.all(x%3 == (2*(int(j)-1))%3)
                    f = rfft(np.bincount(x//3,minlength=N)) / len(x)
                    u = np.abs(np.r_[f[:-1], f[-1:0:-1]])**3
                    val = np.array([u.mean(),u[::2].mean()])*1e12
                    assert np.max(np.abs(val-fl[pos]))<1.001
            if st%(1024*BATCH)==0:
                print(k,st,len(labels),best,flush=True)
    finally:
        ph.stop()
    assert best+1000 <= {16:1611,17:794,18:379}[k]*100000
    print("RESULT",k,len(labels),best+1000,flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    ge.initialize()
    try:
        for k in (16,17,18):
            verify(k)
    finally:
        api(ge.cuda.cuDevicePrimaryCtxRelease_v2,0)
