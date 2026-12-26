"""Prime support in the off-diagonal bound. See PrimeCover19.md.
GPU kernel reuses the exact modular transform in GoldEnergy.
"""
import sys,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import numpy as np
import GoldEnergy as ge
from GoldEnergy import C,V,api
n=1<<19
N=2*n
B=n//4
cap=256
base=ge.source

def broad(length,bound):
    s=base(length,bound)
    assert s.count(b'atomicAdd(cubes+row,y);atomicAdd(over+row,exc);')==1
    assert s.count(b'if constexpr (NN==4*BOUND)y=value*x;')==1
    s=s.replace(b'if constexpr (NN==4*BOUND)y=value*x;',b'''
    U pos=tid%NN+1;
    if(pos>js[row] && pos-js[row]<BOUND && L(4222000)*x>L(@CUT@)*cnt[row]*cnt[row]){
        L i=atomicAdd(over+row,1ull);
        if(i<@CAP@) cubes[row*@CAP@+i]=(L(x)<<32)+(pos-js[row]);
    }''')
    return s.replace(b'atomicAdd(cubes+row,y);atomicAdd(over+row,exc);',b'').replace(b'@CAP@',str(cap).encode()).replace(b'@CUT@',str(cut).encode())

# Store one record for each positive difference whose unrestricted
# count exceeds the desired threshold. The other sign reverses the pair.
def collect(path,rows):
    sizes=np.load(path/'row19.npy')
    ge.source=broad
    g=ge.Run(N,B,48,pr)
    ge.source=base
    api(ge.cuda.cuMemFree_v2,g.third)
    g.third=ge.alloc(8*cap*g.bs)
    tab=[]
    t0=time.perf_counter()
    for j in range(0,len(rows),g.bs):
        js=rows[j:j+g.bs]
        res=np.stack(g.run(js),axis=1)
        assert np.array_equal(res[:,:3],sizes[js-n//2,:3])
        cnt=res[:,4].astype(np.int64)
        assert cnt.max()<=cap
        pack=ge.get(g.third,np.empty((len(js),cap),np.uint64))
        pairs=pack[np.arange(cap)[None,:]<cnt[:,None]]
        d=pairs%(1<<32)
        num=pairs>>32
        m=np.repeat(res[:,0],cnt)
        t=np.repeat(js,cnt)
        allow=cut*m*m//4222000
        assert np.all((0<d)&(d<B)&(d%3==0)&(num>allow)&(num%2==0))
        assert int(max(num,default=0))<=2048
        tab.append(np.stack([t,d,num,allow],axis=1).astype(np.uint32))
        if j%12288==0:
            print('gather',j,round(time.perf_counter()-t0,2),flush=True)
    g.stop()
    return np.concatenate(tab)

# x, h-x and all other odd numbers are represented by zero-based odd indices.
# x and its mate at difference d are either both small or both large.
kernel=br'''
using U=unsigned int;
extern "C" __global__ void verify(const U *tab,const unsigned char *pr,U *bad){
    const U *row=tab+blockIdx.x*4;
    const U j=row[0],d=row[1],num=row[2],limit=row[3],tid=threadIdx.x;
    __shared__ U w[2048];
    __shared__ U cnt;
    if(tid==0)cnt=0;
    __syncthreads();
    for(U a=tid;a+d<131072;a+=256){
        if(pr[a] && pr[j-1-a] && pr[a+d] && pr[j-1-a-d]){
            U i=atomicAdd(&cnt,2);
            if(i<2048){ w[i]=a; w[i+1]=j-1-a-d; }
        }
    }
    __syncthreads();
    if(cnt!=num){if(tid==0)bad[blockIdx.x]=0xffffffffu;return;}
    // h=t/2, with t and t+2*d distinct from the incoming target 2*j.
    for(U h=393216+j%3+3*tid;h+d<524288;h+=768){
        if(h==j || h+d==j)continue;
        U left=num-limit;
        for(U k=0;k<num;k++){
            U a=w[k];
            if(h<=a || !pr[h-1-a]){
                if(!--left)break;
            }
        }
        if(left)atomicMax(bad+blockIdx.x,h);
    }
}
'''

def verify(arr):
    g=ge.compile_module(kernel)
    fun=V()
    api(ge.cuda.cuModuleGetFunction,C.byref(fun),g,b'verify')
    chunk=8192
    dev=ge.alloc(chunk*16)
    pb=ge.alloc(pr)
    bad=ge.alloc(chunk*4)
    args=(V*3)(C.addressof(dev),C.addressof(pb),C.addressof(bad))
    start=time.perf_counter()
    for pos in range(0,len(arr),chunk):
        a=arr[pos:pos+chunk]
        ge.put(dev,a)
        api(ge.cuda.cuMemsetD8_v2,bad,0,C.c_size_t(len(a)*4))
        api(ge.cuda.cuLaunchKernel,fun,len(a),1,1,256,1,1,0,None,args,None)
        res=ge.get(bad,np.empty(len(a),np.uint32))
        if res.max()!=0:
            i=res.argmax()
            raise AssertionError((a[i].tolist(),int(res[i])))
        if pos%(chunk*32)==0:
            print('verify',pos,len(arr),round(time.perf_counter()-start,2),flush=True)
    for p in (dev,bad,pb):api(ge.cuda.cuMemFree_v2,p)
    api(ge.cuda.cuModuleUnload,g)

def check_examples(path,tab):
    """Independent integer checks of selected complete pairs of translates."""
    import math
    from Family19 import prime
    p=prime()
    ix=np.arange(7*n//4,2*n,2)
    for r,size,good in ((1,21845,4743),(2,21846,4735)):
        t=ix[ix%3==r]
        assert len(t)==size and p[t-3].sum()==good
        for k,bound in [(18,9877),(19,9903)]:
            assert 10000*math.comb(size-good,k)<(10000-bound)*math.comb(size,k)
    a=np.load(path/'row19.npy')
    chosen=[0,len(tab)//7,len(tab)//3,len(tab)-1,tab[:,1].argmax(),
            tab[:,2].argmax(),(tab[:,2]-tab[:,3]).argmax()]
    for idx in chosen:
        j,d,x,allowed=map(int,tab[idx])
        target=2*j
        t=np.flatnonzero(p[:n//2]&p[target:target-n//2:-1])
        endpoints=np.concatenate((t,target-t))
        ss=np.intersect1d(endpoints,endpoints-2*d)
        assert len(ss)==x and len(endpoints)==a[j-n//2,0]
        assert allowed==cut*len(endpoints)**2//4222000
        u=np.arange(3*n//2+2*(j%3),2*n-2*d,6)
        u=u[(u!=target)&(u+2*d!=target)]
        for pos in range(0,len(u),1024):
            z=u[pos:pos+1024,None]-ss[None,:]
            assert np.all(p[np.maximum(z,0)].sum(axis=1)<=allowed)
    print('Independent endpoint checks',len(chosen))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    path=Path(sys.argv[1])
    cut=100
    rows=np.arange(3*n//4,n)
    rows=rows[rows%3!=0]
    assert len(rows)==87381
    ge.initialize()
    pr=ge.primebits(n)
    pr[1]=0
    arr=collect(path,rows)
    print('pairs',len(arr),arr.max(0),flush=True)
    assert arr.shape==(10074318,4)
    check_examples(path,arr)
    verify(arr)
    print('PASS',cut,len(rows),len(arr))
