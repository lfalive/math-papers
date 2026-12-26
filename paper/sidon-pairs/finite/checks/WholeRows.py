"""Complete two-row prime incidences and parity moments in lower bands."""
from pathlib import Path
import numpy as np
import sys,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
from SmallInputs import config
from SmallRows import points
import GoldEnergy as ge
from scipy.fft import rfft,irfft

def pair(k,path):
    import torch
    n=1<<k
    p=ge.primebits(n)
    p[1]=0
    targets=np.arange(n,2*n,2)
    primes=2*np.flatnonzero(p)+1
    p0=np.zeros(2*n+1,np.bool_)
    p0[primes]=True
    m=config(k)[0]
    sizes=np.load(path/f'row{k}.npy')[:,0].astype(np.int64)
    assert sizes.min()>=m and sizes.max()<=20000
    # Rows are indexed by even targets. Columns are odd primes > 3.
    h=len(targets)
    w=((len(primes)+63)//64)*64
    packed=np.zeros((3,h,w//8),np.uint8)
    for j in range(0,h,128):
        t=targets[j:j+128,None]
        y=primes
        z=t-y
        v=p0[z.clip(min=0)]
        op=v&((z<n//2)|(y<n//2))
        assert np.array_equal(op.sum(1),sizes[j:j+128])
        x=(t+y)//3
        a=t-x
        tr=((t+y)%3==0)&p0[x]&p0[a.clip(min=0)]&((a<n//2)|(x<n//2))
        for q,mat in enumerate((op,v,tr)):
            z=np.packbits(mat,axis=1)
            packed[q,j:j+128,:z.shape[1]]=z
    inc=4096
    def chunk(i):
        return [torch.as_tensor(np.unpackbits(mat[i:i+inc],axis=1),device='cuda',dtype=torch.int8) for mat in packed]
    peak=torch.zeros((3,h),device='cuda',dtype=torch.int64)
    mm=torch.as_tensor(sizes,device='cuda')
    start=time.perf_counter()
    for i in range(0,h,inc):
        a,b,c=chunk(i)
        x=mm[i:i+inc,None]
        for j in range(0,i+1,inc):
            u,v,w=(a,b,c) if i==j else chunk(j)
            y=mm[None,j:j+inc]
            def mmul(a,b):return torch._int_mm(a,b.T)
            common=mmul(a,u)
            triple=mmul(a,w)+mmul(c,u)
            f=mmul(a,v)
            g=mmul(b,u) if i!=j else f.T
            if i==j:
                assert np.array_equal(common.diagonal().cpu().numpy(),sizes[i:i+inc])
                assert torch.equal(common.diagonal(),f.diagonal())
                for ar in (common,triple,f):ar.fill_diagonal_(0)
            if j==0:
                r=(i//inc+3)%inc
                for mat,l,z in ((common,a,u),(f,a,v),(g,b,u)):
                    ids=np.flatnonzero(l[r].cpu().numpy())
                    count=z.cpu().numpy()[:,ids].sum(1)
                    if i==0:count[r]=0
                    assert np.array_equal(count,mat[r].cpu().numpy())
            def add(slot,mat,den,num,ix):
                val=(mat.long()*num+den-1)//den
                sl=peak[slot,ix:ix+inc]
                torch.maximum(sl,val.amax(dim=1),out=sl)
            for slot,mat,num in ((0,common,m*10**6),(1,triple,m*500000)):
                add(slot,mat,x*y,num,i)
                if i!=j:add(slot,mat.T,y.T*x.T,num,j)
            add(2,f,x*x,m*10**6,i)
            if i!=j:add(2,g.T,y.T*y.T,m*10**6,j)
            del common,triple,f,g,u,v,w
        del a,b,c
        if i%(4*inc)==0:print(k,i,peak.amax(dim=1).tolist(),round(time.perf_counter()-start,2),flush=True)
    out=peak.cpu().numpy()
    np.save(path/f'gramAll{k}.npy',out)
    print('Gram',k,out.max(1),targets[out.argmax(1)],flush=True)

def parity(k,path):
    n=1<<k
    N=1<<20
    pr=ge.primebits(n);pr[1]=0
    sizes=np.load(path/f'row{k}.npy')[:,0]
    rows=np.arange(n//2,n)
    src=ge.source
    ans=np.zeros((len(rows),2,2),np.int64)
    start=time.perf_counter()
    for parity in (0,1):
        def choose(length,bound):
            s=src(length,bound)
            assert s.count(b'data[tid]=q;')==1 and s.count(b'if constexpr (NN==4*BOUND)y=value*x;')==1
            s=s.replace(b'data[tid]=q;',b'if((j&1)&&(i&1)!=@PAR@)q=0;data[tid]=q;')
            return s.replace(b'@PAR@',str(parity).encode()).replace(b'if constexpr (NN==4*BOUND)y=value*x;',
              b'if((js[row]&1)||(tid&1)) y=value*x;')
        ge.source=choose
        run=ge.Run(N,n//4,64,pr)
        ge.source=src
        use=rows if not parity else rows[rows%2==1]
        for z in range(0,len(use),64):
            js=use[z:z+64]
            table=np.stack(run.run(js),axis=1)
            ix=js-n//2
            ss=js%2==0
            div=np.where(ss,8,1)
            cells=table[:,3].astype(np.int64)
            assert np.all(cells%div==0)
            ans[ix,parity,1]=cells//div
            ans[ix,parity,0]=table[:,0].astype(np.int64)//np.where(ss,2,1)
            if z%16384==0:
                print(k,parity,z,round(time.perf_counter()-start,2),flush=True)
                for j in js[:4]:
                    x=points(pr,int(j))
                    x=x[x%2==parity]
                    f=np.rint(irfft(abs(rfft(np.bincount(x,minlength=N)))**2)).astype(np.int64)
                    m,t=ans[j-n//2,parity]
                    assert m==len(x) and t==int((f*f)@f)
        run.stop()
    ans[rows%2==0,1]=ans[rows%2==0,0]
    a,b=ans.sum(axis=1).T
    assert np.array_equal(a,sizes)
    np.save(path/f'parAll{k}.npy',ans)
    val=[-(-4*10**15*int(u)//int(v)**6) for v,u in zip(a,b)]
    print('Parity',k,max(val),2*rows[np.argmax(val)],flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    ge.initialize()
    for k in (18,17,16):
        pair(k,Path(sys.argv[1]))
        parity(k,Path(sys.argv[1]))
