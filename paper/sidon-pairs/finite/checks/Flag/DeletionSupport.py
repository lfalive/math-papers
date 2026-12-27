"""Nonzero prime-restricted support excess via integer modular convolution."""
from pathlib import Path
import math,sys,time
import numpy as np
from contextlib import ExitStack
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
import GoldEnergy as ge
from GoldEnergy import C,V,api
from SmallInputs import config

base=ge.source
CAP=2048
def collect(k,cut):
    m, *_, G=config(k)
    n=1<<k
    B=n//4
    pr=ge.primebits(n)
    pr[1]=0
    # Replace only the unused cubic and excess outputs of the standard engine.
    def broad(length,bound):
        s=base(length,bound)
        old=b'if constexpr (NN==4*BOUND)y=value*x;'
        final=b'atomicAdd(cubes+row,y);atomicAdd(over+row,exc);'
        assert s.count(old)==s.count(final)==1
        s=s.replace(old,b'''
        U pos=tid%NN+1;
        if(pos>js[row] && pos-js[row]<2*BOUND && L(@S@)*x>L(@CUT@)*cnt[row]*cnt[row]){
            L i=atomicAdd(over+row,1ull);
            if(i<@CAP@) cubes[row*@CAP@+i]=(L(x)<<32)+(pos-js[row]);
        }''')
        return s.replace(final,b'').replace(b'@CAP@',str(CAP).encode()).replace(b'@CUT@',str(cut).encode()).replace(b'@S@',str(1000*m).encode())
    ge.source=broad
    try:
        run=ge.Run(1<<20,B,48,pr)
    finally:
        ge.source=base
    tab=[]
    sizes=[]
    t0=time.perf_counter()
    rows=np.arange(n//2,n,dtype=np.uint32)
    with run as g,ExitStack() as stack:
        # Run owns its original buffer through its context. Reserve extra space here.
        g.third=ge.alloc(8*CAP*g.bs)
        stack.callback(api,ge.cuda.cuMemFree_v2,g.third)
        for j in range(0,len(rows),g.bs):
            js=rows[j:j+g.bs]
            r=np.stack(g.run(js),axis=1).astype(np.int64)
            sizes.append(r[:,0])
            cnt=r[:,4]
            assert np.all((r[:,0]>=m)&(r[:,0]<16000)) and cnt.max()<=CAP
            assert np.all(10**6*G.denominator*r[:,2]<=G.numerator*r[:,0]**2)
            pack=ge.get(g.third,np.empty((len(js),CAP),np.uint64))
            pairs=pack[np.arange(CAP)[None,:]<cnt[:,None]]
            d=pairs%(1<<32)
            num=pairs>>32
            M=np.repeat(r[:,0],cnt)
            t=np.repeat(js,cnt)
            allow=cut*M*M//(1000*m)
            assert np.all((0<d)&(d<2*B)&(num>allow))
            tab.append(np.stack([t,d,num,allow],axis=1).astype(np.uint32))
            if j%12288==0:
                print('gather',j,round(time.perf_counter()-t0,2),flush=True)
    arr=np.concatenate(tab)
    print('totals',len(rows),len(arr),arr.max(0),np.bincount(arr[:,0]).max(),np.unique(arr[:,1]%3,return_counts=True),np.bincount(arr[:,0]%3),flush=True)
    assert len(arr)=={17:2707924,18:10943134}[k]
    return arr,np.concatenate(sizes)

kernel=br'''
using U=unsigned int;
extern "C" __global__ void make(const U *js,const unsigned char *pr,U *list){
    U j=js[blockIdx.x],tid=threadIdx.x;
    U *v=list+blockIdx.x*16384;
    __shared__ U cnt;
    if(!tid)cnt=0;
    __syncthreads();
    for(U x=tid;x<NN/4;x+=256){
        if(pr[x]&&pr[j-1-x]){
           U l=atomicAdd(&cnt,2);
           if(l+2<16384){v[l+1]=x;v[l+2]=j-1-x;}
        }
    }
    __syncthreads();
    if(!tid)*v=cnt;
}
extern "C" __global__ void verify(const U *tab,const unsigned char *pr,const U *nonprime,const U *list,U *bad){
    const U *row=tab+blockIdx.x*5;
    U j=row[0],d=row[1],num=row[2],limit=row[3],tid=threadIdx.x;
    const U *v=list+row[4]*16384;
    __shared__ U w[2048];
    __shared__ U where[2048];
    __shared__ U cnt;
    if(tid==0)cnt=0;
    __syncthreads();
    for(U x=tid;x<v[0];x+=256){
        U a=v[x+1],b=a+d;
        if(b<j && (b<NN/4 || j-1-b<NN/4) && pr[b] && pr[j-1-b]){
            U i=atomicAdd(&cnt,1);
            if(i<2048){ w[i]=a; U base=NN+NN/2-1-a; where[i]=(base%4)*(NN/2)+base/4; }
        }
    }
    __syncthreads();
    if(cnt!=num || cnt>2048){if(tid==0)bad[blockIdx.x]=0xffffffffu;return;}
    U need=num-limit;
    for(U h=NN/2+4*tid;h+d<NN;h+=1024){
        U sums=0;
        U anchor=(h-NN/2)/4;
        U upto=min(num,240u);
        bool pass=false;
        for(U k=0;k+15<upto;k+=16){
            #pragma unroll
            for(U l=0;l<16;l++) sums+=nonprime[where[k+l]+anchor];
            if((sums&255)>=need && ((sums>>8)&255)>=need &&
               ((sums>>16)&255)>=need && (sums>>24)>=need){pass=true;break;}
        }
        if(pass)continue;
        for(U u=h;u<h+4 && u+d<NN;u++){
            if(u==j || u+d==j)continue;
            U left=need;
            for(U k=0;k<num;k++){
                U a=w[k];
                if(u<=a || !pr[u-1-a]){
                    if(!--left)break;
                }
            }
            if(left)atomicMax(bad+blockIdx.x,u);
        }
    }
}
'''
def verify(k,arr,sizes):
    n=1<<k
    pr=ge.primebits(n);pr[1]=0
    assert sizes.max()<16383
    with ExitStack() as ex:
        g=ge.compile_module(f'#define NN {n}u\n'.encode()+kernel)
        ex.callback(api,ge.cuda.cuModuleUnload,g)
        def alloc(x):
            p=ge.alloc(x)
            ex.callback(api,ge.cuda.cuMemFree_v2,p)
            return p
        def launch(name,k,*args):
            fun=V()
            api(ge.cuda.cuModuleGetFunction,C.byref(fun),g,name)
            pars=(V*len(args))(*(C.addressof(x) for x in args))
            api(ge.cuda.cuLaunchKernel,fun,k,1,1,256,1,1,0,None,pars,None)
        chunk=8192
        dev=alloc(chunk*20)
        tmp=alloc(2048*16384*4)
        tv=alloc(2048*4)
        pb=alloc(pr)
        # Four consecutive composite indicators per 32-bit word.
        # Check at most 240 summands before the exact fallback, so no byte overflows.
        p=np.pad(pr,(n,4))
        loss=sum(((1-p[i:i+2*n]).astype(np.uint32)<<(8*i)) for i in range(4))
        npb=alloc(np.ascontiguousarray(loss.reshape(-1,4).T))
        bad=alloc(chunk*4)
        t0=time.perf_counter()
        skips=[]
        for pos in range(0,len(arr),chunk):
            a=arr[pos:pos+chunk]
            cuts=range(0,len(a),2048) if np.unique(a[:,0]).size>2048 else [0]
            for l in cuts:
                b=a if len(cuts)==1 else a[l:l+2048]
                js,idx=np.unique(b[:,0],return_inverse=True)
                gbuf=np.ascontiguousarray(np.c_[b,idx],np.uint32)
                ge.put(tv,js)
                launch(b'make',len(js),tv,pb,tmp)
                ge.put(dev,gbuf)
                api(ge.cuda.cuMemsetD8_v2,bad,0,C.c_size_t(len(b)*4))
                launch(b'verify',len(b),dev,pb,npb,tmp,bad)
                res=ge.get(bad,np.empty(len(b),np.uint32))
                assert res.max()<n
                if res.max():
                    for v in np.flatnonzero(res):skips.append((pos+l+v,int(res[v])))
            if pos%(chunk*64)==0:
                print('verify',pos,len(arr),round(time.perf_counter()-t0,2),len(skips),flush=True)
    print('time',time.perf_counter()-t0,'skips',len(skips),flush=True)
    return skips


def certify(k,cut,arr,sizes,skips):
    n=1<<k
    scale={16:714,17:1278,18:2328}[k]*1000
    p=np.ones(2*n+1,dtype=np.bool_)
    p[:2]=False
    for prime in range(2,math.isqrt(2*n)+1):
        if p[prime]:p[prime**2::prime]=False
    p[2:4]=False
    # Recompute every shift of every flagged pair, plus five spot checks.
    counts={}
    skips=dict(skips)
    for pos in sorted(set(skips) | set(np.linspace(0,len(arr)-1,5,dtype=np.int64))):
        j,d,num,limit=map(int,arr[pos])
        i=2*j
        t=np.flatnonzero(p[:n//2]&p[i:i-n//2:-1])
        ends=np.r_[t,i-t]
        m=len(ends)
        assert m==sizes[j-n//2] and limit==cut*m*m//scale
        ss=np.intersect1d(ends,ends-2*d)
        assert len(ss)==num
        h=np.arange(n//2,n-d)
        h=h[(h!=j)&(h+d!=j)]
        if not len(h):
            assert pos not in skips
            continue
        val=np.concatenate([p[np.maximum(2*hh[:,None]-ss[None,:],0)].sum(1)
                            for hh in np.array_split(h,32)]).astype(np.int64)
        hits=h[val>limit]
        assert int(max(hits,default=0))==skips.get(pos,0)
        excess=2*int(np.maximum(0,scale*val-cut*m*m).sum())
        counts[j]=counts.get(j,0)+excess
    print('exceptional pairs',len(skips),'max ratio',
          max((num/(1000*int(sizes[j-n//2])**2) for j,num in counts.items()),default=0))
    bound={17:60,18:34}[k]
    assert len(skips)=={17:107,18:34}[k]
    assert all(num<=bound*int(sizes[j-n//2])**2 for j,num in counts.items())


def verify_band(k):
    cut={17:110,18:100}[k]
    assert all(ge.P%q for q in range(2,math.isqrt(ge.P)+1))
    assert pow(ge.G,(ge.P-1)//2,ge.P)==ge.P-1
    arr,sizes=collect(k,cut)
    assert sizes.shape==(1<<(k-1),) and arr[:,2].max()<=2048
    skips=verify(k,arr,sizes)
    certify(k,cut,arr,sizes,skips)
    print('PASS support',k,len(arr),len(skips))
    return sizes


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    ge.initialize()
    for k in (17,18):
        verify_band(k)
