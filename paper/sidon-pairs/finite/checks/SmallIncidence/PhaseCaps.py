"""Three-term cosine bounds on full rows, lattice (p-1)/2."""
from MixedRows import dp, ge, N, BATCH, phase, api
import numpy as np
from scipy.fft import rfft, irfft


def verify(k):
    n = 1 << k
    pr = ge.primebits(n)
    pr[1] = 0
    labels = np.arange(n//2,n,dtype=np.uint32)
    refs = set(np.linspace(0,len(labels)-1,17,dtype=int))
    raw = 2*irfft(rfft(pr,2*n)*rfft(pr[:n//4],2*n))
    counts = np.rint(raw[labels-1]).astype(np.int64)
    assert counts.min()>={16:714,17:1278,18:2328}[k]
    coeff = dp.generate(pr)
    assert N==1<<19 and coeff.shape==(N//2+1,)
    assert 1024<=coeff.min()<=coeff.max()<=16384
    u = coeff.astype(float)/4096
    ph = dp.Phase(pr,u)
    best = 0
    try:
        for st in range(0,len(labels),BATCH):
            l = labels[st:st+BATCH]
            fl = phase(ph,l,counts[st:st+BATCH])
            best=max(best,int((fl @ np.array([2,1,2,1],np.int64)).max()))
            for pos,j in enumerate(l):
                if st+pos in refs:
                    v = dp.reference(pr,int(j),u)
                    assert np.max(np.abs(v-fl[pos]))<1.001
            if st%(1024*BATCH)==0:
                print(k,st,len(labels),best,flush=True)
    finally:
        ph.stop()
    assert best+6000 <= {16:1113,17:534,18:260}[k]*600000
    print("RESULT",k,len(labels),best+6000,flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    ge.initialize()
    try:
        for k in (16,17,18):
            verify(k)
    finally:
        api(ge.cuda.cuDevicePrimaryCtxRelease_v2,0)
