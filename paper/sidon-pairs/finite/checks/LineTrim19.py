"""Unconditional trimmed row moment bounds on a fixed subfamily."""
import numpy as np,time,sys
from pathlib import Path
import GoldEnergy as ge
from fractions import Fraction as F
from Pad19 import R,T,E
from Score19 import weights
from SmallRows import points
N=1<<19
def trim(path,tab,threshold):
    base=np.load(path/'row19.npy')
    pr=ge.primebits(N);pr[1]=0
    rows=np.arange(N//2,N)[tab>=threshold]
    src=ge.source
    def expose(n,b):
        s=src(n,b)
        assert s.count(b'L value=L(x)*x;')==1
        return s.replace(b'L value=L(x)*x;',b'data[tid]=x;L value=L(x)*x;').replace(b'NN==4*BOUND',b'true')
    ge.source=expose
    run=ge.Run(2*N,N//4,32,pr)
    ge.source=src
    r=np.zeros((len(rows),5),np.int64)
    start=time.perf_counter()
    def cap(val,total,exponent,m):
        cum=np.cumsum(np.sort(val)[:32])
        return max(-(-10**12*(total-int(z))//(m-t)**exponent) for t,z in enumerate([0]+cum.tolist()))
    for i in range(0,len(rows),32):
        js=rows[i:i+32]
        ref=base[js-N//2]
        raw=np.stack(run.run(js),axis=1)
        assert np.array_equal(raw[:,:4],ref[:,:4])
        sums=ge.get(run.data,np.empty((len(js),2*N),np.uint32))
        for l,j in enumerate(js):
            m,e,g,k,_=map(int,raw[l])
            x=points(pr,int(j))
            assert len(x)==m
            ends=2*x+1
            flag=(ends<N)&(ends>N//2)&(tab[np.clip(ends-N//2,0,N//2-1)]>=threshold)
            u=flag|np.isin(j-1-x,x[flag])
            r[i+l]=[m,0,cap([],e,4,m),cap([],k,6,m),-(-g*10**12//(m-32)**2)]
            if not u.any():continue
            mat=(x[u][:,None]+x[None,:]).astype(np.int32)
            lo,hi=int(mat.min()),int(mat.max())
            mat-=lo
            f=sums[l,lo:hi+1].astype(np.int64)
            cnt1=np.bincount(mat.reshape(-1),minlength=len(f))
            cnt2=np.bincount(mat[:,u].reshape(-1),minlength=len(f))
            clean=f-2*cnt1+cnt2
            assert clean.min()>=0 and int((f-clean).sum())==m*m-(m-int(sum(u)))**2
            coeff=2-u.astype(np.int64)
            ss=(f+clean)[mat]@coeff
            dd=(f*f+f*clean+clean*clean)[mat]@coeff
            r[i+l,1:4]=[u.sum(),cap(ss,e,4,m),cap(dd,k,6,m)]
        if i%512==0:print(i,len(rows),time.perf_counter()-start,flush=True)
    run.stop()
    print(r.min(0),r.max(0),len(rows))
    return r

def moments(path,units,table):
    all_rows=np.load(path/'row19.npy')
    rows=all_rows[units>=32]
    mixed=all_rows[units<0]
    assert len(mixed)==87381
    for full,_,peak,_,_ in mixed.tolist():
        assert full%2==0 and full>=2*4275
        assert 2*10**9*peak<=42296*full**2
    assert (len(rows),5)==table.shape==(9183,5)
    assert np.array_equal(rows[:,0],table[:,0])
    assert np.all(table[:,2]<=9431000) and np.all(table[:,3]<=129)
    for u,e,g,_,_ in rows.tolist():
        k=F(10**6,u)
        peak=F(10**6*g,u*u)
        assert 4510<=u<=7184 and k>8*R*F(4510,4478)**2
        assert 2*k*E+7*peak*T<=9505
        val=(16*(2110+R**2)-6*k*R)/10
        assert val**3>=(k*peak)**2*F('69.12')
    print('PASS',len(rows),'moments')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    path=Path(sys.argv[1])
    tab=weights(path)
    ge.initialize()
    moments(path,tab,trim(path,tab,32))
