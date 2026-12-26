"""Prime support in the off-diagonal bound. See Pad19.md.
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
cap=1024
base=ge.source

def broad(length,bound):
    s=base(length,bound)
    assert s.count(b'atomicAdd(cubes+row,y);atomicAdd(over+row,exc);')==1
    assert s.count(b'if constexpr (NN==4*BOUND)y=value*x;')==1
    s=s.replace(b'if constexpr (NN==4*BOUND)y=value*x;',b'''
    U pos=tid%NN+1;
    if(pos>js[row] && pos-js[row]<2*BOUND && L(4222000)*x>L(@CUT@)*cnt[row]*cnt[row]){
        L i=atomicAdd(over+row,1ull);
        if(i<@CAP@) cubes[row*@CAP@+i]=(L(x)<<32)+(pos-js[row]);
    }''')
    return s.replace(b'atomicAdd(cubes+row,y);atomicAdd(over+row,exc);',b'').replace(b'@CAP@',str(cap).encode()).replace(b'@CUT@',str(divisor).encode())

# Store one record for each positive difference whose unrestricted
# count exceeds the desired threshold. The other sign reverses the pair.
def collect(path,rows,cut,pr):
    global divisor
    divisor=cut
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
        assert np.all((0<d)&(d<2*B)&(d%3==0)&(num>allow))
        assert int(max(num,default=0))<=2048
        tab.append(np.stack([t,d,num,allow],axis=1).astype(np.uint32))
        if j%12288==0:
            print('gather',j,round(time.perf_counter()-t0,2),flush=True)
    g.stop()
    return np.concatenate(tab)


kernel=br'''
using U=unsigned int;
extern "C" __global__ void make(const U *js,const unsigned char *pr,U *list){
    U j=js[blockIdx.x],tid=threadIdx.x;
    U *v=list+blockIdx.x*10240;
    __shared__ U cnt;
    if(!tid)cnt=0;
    __syncthreads();
    for(U x=tid;x<131072;x+=256){
        if(pr[x]&&pr[j-1-x]){
           U l=atomicAdd(&cnt,2);
           if(l+2<10240){v[l+1]=x;v[l+2]=j-1-x;}
        }
    }
    __syncthreads();
    if(!tid)*v=cnt;
}
extern "C" __global__ void verify(const U *tab,const unsigned char *pr,const U *nonprime,const U *list,U *bad){
    const U *row=tab+blockIdx.x*5;
    const U j=row[0],d=row[1],num=row[2],limit=row[3],tid=threadIdx.x;
    const U *v=list+row[4]*10240;
    __shared__ U w[2048];
    __shared__ U where[2048];
    __shared__ U cnt;
    const U hbase=262144+(j-262144)%3;
    if(tid==0)cnt=0;
    __syncthreads();
    for(U x=tid;x<v[0];x+=256){
        U a=v[x+1],b=a+d;
        if(b<j && (b<131072 || j-1-b<131072) && pr[b] && pr[j-1-b]){
            U i=atomicAdd(&cnt,1);
            if(i<2048){ w[i]=a; U base=524288+hbase-1-a; where[i]=(base%12)*87382+base/12; }
        }
    }
    __syncthreads();
    if(cnt!=num){if(tid==0)bad[blockIdx.x]=0xffffffffu;return;}
    U need=num-limit;
    for(U h=262144+(j-262144)%3+12*tid;h+d<524288;h+=3072){
        U sums=0;
        U anchor=(h-hbase)/12;
        U upto=min(num,240u);
        bool pass=false;
        for(U k=0;k+15<upto;k+=16){
            #pragma unroll
            for(U l=0;l<16;l++)
                sums+=nonprime[where[k+l]+anchor];
            if((sums&255)>=need && ((sums>>8)&255)>=need &&
               ((sums>>16)&255)>=need && (sums>>24)>=need){pass=true;break;}
        }
        if(pass)continue;
        for(U u=h;u<h+12 && u+d<524288;u+=3){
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
def verify(arr,sizes,pr):
    g=ge.compile_module(kernel)
    def launch(name,k,*args):
        fun=V()
        api(ge.cuda.cuModuleGetFunction,C.byref(fun),g,name)
        pars=(V*len(args))(*(C.addressof(x) for x in args))
        api(ge.cuda.cuLaunchKernel,fun,k,1,1,256,1,1,0,None,pars,None)
    chunk=8192
    dev=ge.alloc(chunk*20)
    tmp=ge.alloc(2048*10240*4)
    tv=ge.alloc(2048*4)
    pb=ge.alloc(pr)
    p=np.pad(pr,(n,12))
    loss=sum(((1-p[3*i:3*i+2*n]).astype(np.uint32)<<(8*i)) for i in range(4))
    npb=ge.alloc(np.ascontiguousarray(np.pad(loss,(0,8)).reshape(-1,12).T))
    bad=ge.alloc(chunk*4)
    t0=time.perf_counter()
    skips=[]
    for pos in range(0,len(arr),chunk):
        a=arr[pos:pos+chunk]
        js,idx=np.unique(a[:,0],return_inverse=True)
        if len(js)>2048:
            # If there are few heavy differences per row, process this block in smaller pieces.
            cuts=range(0,len(a),2048)
        else:cuts=[0]
        for l in cuts:
            b=a if len(cuts)==1 else a[l:l+2048]
            js,idx=np.unique(b[:,0],return_inverse=True)
            gbuf=np.ascontiguousarray(np.c_[b,idx],np.uint32)
            ge.put(tv,js)
            launch(b'make',len(js),tv,pb,tmp)
            assert (sizes[js-n//2,0]<10239).all()
            ge.put(dev,gbuf)
            api(ge.cuda.cuMemsetD8_v2,bad,0,C.c_size_t(len(b)*4))
            launch(b'verify',len(b),dev,pb,npb,tmp,bad)
            res=ge.get(bad,np.empty(len(b),np.uint32))
            assert res.max()<n
            if res.max():
                for v in np.flatnonzero(res):skips.append((pos+l+v,int(res[v])))
                if len(skips)>5000:raise AssertionError((len(skips),skips[:3],pos))
        if pos%(chunk*512)==0:
            print('verify',pos,len(arr),round(time.perf_counter()-t0,2),len(skips),flush=True)
    for p in (dev,bad,pb,npb,tmp,tv):api(ge.cuda.cuMemFree_v2,p)
    api(ge.cuda.cuModuleUnload,g)
    print('time',time.perf_counter()-t0)
    return skips

def certify(arr,skips,sizes):
    # The compressed GPU test reports the last exceptional shift for each
    # row/difference. Re-evaluate every shift of that pair in original units.
    from Family19 import prime
    p=prime()
    counts={}
    skips=dict(skips)
    for pos in sorted(set(skips) | set(np.linspace(0,len(arr)-1,5,dtype=np.int64))):
        j,d,num,limit=map(int,arr[pos])
        i=2*j
        t=np.flatnonzero(p[:n//2]&p[i:i-n//2:-1])
        ends=np.r_[t,i-t]
        m=len(ends)
        assert m==sizes[j-n//2,0] and limit==90*m*m//4222000
        ss=np.intersect1d(ends,ends-2*d)
        assert len(ss)==num
        h=np.arange(n//2+(j-n//2)%3,n-d,3)
        h=h[(h!=j)&(h+d!=j)]
        if not len(h):
            assert pos not in skips
            continue
        val=np.concatenate([p[np.maximum(2*hh[:,None]-ss[None,:],0)].sum(1)
                            for hh in np.array_split(h,128)]).astype(np.int64)
        hits=h[val>limit]
        assert int(max(hits,default=0))==skips.get(pos,0)
        excess=2*int(np.maximum(0,4222000*val-90*m*m).sum())
        print('sample',i,2*d,m,num,limit,val.max(),len(hits),excess,flush=True)
        counts[j]=counts.get(j,0)+excess
    print('exceptional pairs',len(skips),'max ratio',
          max((num/(1000*int(sizes[j-n//2,0])**2) for j,num in counts.items()),default=0))
    assert all(2*num<=13*int(sizes[j-n//2,0])**2 for j,num in counts.items())

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    path=Path(sys.argv[1])
    rows=np.arange(n//2,n);rows=rows[rows%3!=0]
    ge.initialize()
    pr=ge.primebits(n)
    pr[1]=0
    sizes=np.load(path/'row19.npy')
    arr=collect(path,rows,90,pr)
    assert len(rows)==174763 and len(arr)==46406028
    print('pairs',len(arr),arr.max(0),flush=True)
    skips=verify(arr,sizes,pr)
    certify(arr,skips,sizes)
    print('PASS',90,len(rows),len(arr))
