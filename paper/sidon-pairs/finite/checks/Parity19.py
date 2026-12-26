"""Parity restrictions in a double-endpoint equation. See Parity19.md."""
import sys,time
from pathlib import Path
import numpy as np
import GoldEnergy as ge
from SmallRows import points
from scipy.fft import rfft,irfft
n=1<<19
N=2*n
def run(path):
    pr=ge.primebits(n);pr[1]=0
    sizes=np.load(path/'row19.npy')[:,0]
    rows=np.arange(n//2,n)
    src=ge.source
    ans=np.zeros((len(rows),2,2),np.int64)
    start=time.perf_counter()
    for parity in (0,1):
        def choose(length,bound):
            s=src(length,bound)
            assert s.count(b'data[tid]=q;')==1
            s=s.replace(b'data[tid]=q;',b'''
            if(j%3==0) {
                if(((i%3==0?i:other)&1)!=@PAR@) q=0;
            } else if((j&1) && (i&1)!=@PAR@) q=0;
            data[tid]=q;''')
            return s.replace(b'@PAR@',str(parity).encode()).replace(b'if constexpr (NN==4*BOUND)y=value*x;',b'''
            U j=js[row];
            if(j%3==0 ? (tid%NN)%3==(j-1)%3 : ((j&1)||((tid&1)==1))) y=value*x;''')
        ge.source=choose
        run=ge.Run(N,n//4,64,pr)
        ge.source=src
        use=rows if not parity else rows[(rows%2==1)|(rows%3==0)]
        for z in range(0,len(use),64):
            js=use[z:z+64]
            table=np.stack(run.run(js),axis=1)
            ix=js-n//2
            ss=(js%2==0)|(js%3==0)
            div=np.where(ss,8,1)
            cells=table[:,3].astype(np.int64)
            assert np.all(cells%div==0)
            ans[ix,parity,1]=cells//div
            ans[ix,parity,0]=table[:,0].astype(np.int64)//np.where(ss,2,1)
            if z%16384==0:
                print(parity,z,round(time.perf_counter()-start,2),flush=True)
                for k in range(4):
                    j=int(js[k])
                    x=points(pr,j)
                    if j%3==0:x=x[x%3==0]
                    x=x[x%2==parity]
                    f=np.rint(irfft(abs(rfft(np.bincount(x,minlength=N)))**2)).astype(np.int64)
                    m,t=ans[j-n//2,parity]
                    assert m==len(x) and t==int((f*f)@f)
        run.stop()
    same=(rows%2==0)&(rows%3!=0)
    ans[same,1]=ans[same,0]
    m,c=ans.sum(axis=1).T
    assert np.array_equal(m*np.where(rows%3==0,2,1),sizes)
    check(ans)
    rate=c*1e12/m.astype(float)**6
    for sub in [rows%3!=0,rows%3==0]:
        print('peak',rate[sub].max(),(2*rows[sub])[np.argmax(rate[sub])],(ans[sub,:,0].max(1)/m[sub]).max())
    return ans

def check(ans):
    assert ans.shape==(n//2,2,2)
    for m,k in ans.sum(axis=1).tolist():
        assert 4222<=m<=20000 and 25*10**12*k<=432*m**6
    print('PASS parity',len(ans))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    ge.initialize()
    path=Path(sys.argv[1])
    tab=run(path)
    np.save(path/'parity19.npy',tab)
