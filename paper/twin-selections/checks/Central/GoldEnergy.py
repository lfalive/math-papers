# Deterministic modular convolution, Python 3 + NumPy + the CUDA runtime compiler.
import ctypes as C, sys, os, time, math, argparse
from contextlib import ExitStack
import numpy as np
from pathlib import Path
HERE=Path(__file__).resolve().parent
P=167772161
G=3
def pair(x):
    return f'{x}u,{(x<<32)//P}u'
def source(N,bound):
    body=[]
    for m in [16,8,4,2]:
        body.append(f'if constexpr (K>={m}) {{')
        for j in range(0,16,m):
            body.append(f'if constexpr (K>{j}) {{')
            for k in range(m//2):
                a,b=j+k,j+k+m//2
                x=pow(G,(P-1)//m*k,P)
                xin=pow(x,-1,P)
                expr='t' if k==0 else f'mulw(t,inv?make_uint2({pair(xin)}):make_uint2({pair(x)}))'
                body.append(f'{{U u=v[{a}],z=v[{b}],t=normal(u+2*P-z);v[{a}]=normal(u+z);v[{b}]={expr};}}')
            body.append('}')
        body.append('}')
    scale=pow(2,32,P)*pow(N,-1,P)%P
    return (f'#define NN {N}\n#define BOUND {bound}\n'+
        (HERE/'GoldEnergy.cu').read_text().replace('@BODY@','\n'.join(body))
        .replace('@PINV@',str((-pow(P,-1,2**32))%(2**32))).replace('@SCALE@',pair(scale))).encode()
def api(f,*args):
    ret=f(*args)
    if ret: raise RuntimeError(f'{f.__name__} failed ({ret})')
V=C.c_void_p
def initialize():
    global cuda,rtc,ctx
    root=os.environ.get('CUDA_DLL_DIR')
    if os.name=='nt':
        if root:
            os.environ['PATH']=root+os.pathsep+os.environ['PATH']
            C.WinDLL(str(Path(root)/'nvrtc-builtins64_130.dll'))
        cuda=C.WinDLL('nvcuda.dll')
        rtc=C.WinDLL(str(Path(root)/'nvrtc64_130_0.dll') if root else 'nvrtc64_130_0.dll')
    else:
        cuda=C.CDLL('libcuda.so.1')
        rtc=C.CDLL('libnvrtc.so')
    api(cuda.cuInit,0)
    ctx=V()
    api(cuda.cuDevicePrimaryCtxRetain,C.byref(ctx),0)
    api(cuda.cuCtxSetCurrent,ctx)
def compile_module(src):
    p=V()
    api(rtc.nvrtcCreateProgram,C.byref(p),src,b'GoldEnergy.cu',0,None,None)
    try:
        obj=_compile_image(p)
    finally:
        api(rtc.nvrtcDestroyProgram,C.byref(p))
    m=V()
    api(cuda.cuModuleLoadData,C.byref(m),obj)
    return m

def _compile_image(p):
    # Build for the current CUDA device
    maj=C.c_int();mn=C.c_int()
    api(cuda.cuDeviceGetAttribute,C.byref(maj),75,0)
    api(cuda.cuDeviceGetAttribute,C.byref(mn),76,0)
    opts=[b'--std=c++17',f'-arch=sm_{maj.value}{mn.value}'.encode()]
    r=rtc.nvrtcCompileProgram(p,len(opts),(C.c_char_p*len(opts))(*opts))
    n=C.c_size_t()
    api(rtc.nvrtcGetProgramLogSize,p,C.byref(n))
    log=C.create_string_buffer(n.value)
    api(rtc.nvrtcGetProgramLog,p,log)
    if log.value:print(log.value.decode(),flush=True)
    if r:raise RuntimeError(r)
    api(rtc.nvrtcGetCUBINSize,p,C.byref(n))
    obj=C.create_string_buffer(n.value)
    api(rtc.nvrtcGetCUBIN,p,obj)
    return obj
def put(ptr,x):
    assert x.flags.c_contiguous
    api(cuda.cuMemcpyHtoD_v2,ptr,V(x.ctypes.data),C.c_size_t(x.nbytes))
def get(ptr,x):
    assert x.flags.c_contiguous
    api(cuda.cuMemcpyDtoH_v2,V(x.ctypes.data),ptr,C.c_size_t(x.nbytes))
    return x
def alloc(x):
    ptr=V()
    api(cuda.cuMemAlloc_v2,C.byref(ptr),C.c_size_t(x if isinstance(x,int) else x.nbytes))
    if not isinstance(x,int):
        try:
            put(ptr,x)
        except BaseException:
            api(cuda.cuMemFree_v2,ptr)
            raise
    return ptr
def sync():api(cuda.cuCtxSynchronize)
def roots(N):
    root=pow(G,(P-1)//N,P)
    assert pow(root,N//2,P)==P-1
    a=np.empty(N,np.uint64)
    a[0]=1;k=1
    while k<N:
        a[k:k*2]=a[:k]*pow(root,k,P)%P
        k*=2
    b=np.empty((N,2),np.uint32)
    b[:,0]=a
    b[:,1]=(a<<32)//P
    return b
def primebits(limit):
    a=np.ones(limit,np.uint8)
    a[0]=0
    for p in range(3,math.isqrt(limit*2)+1,2):
        if a[p//2]:a[p*p//2::p]=0
    return a
class Run:
    def __init__(self,N,bound,bs,pr):
        self.N,self.bs=N,bs
        with ExitStack() as pending:
            self.mod=compile_module(source(N,bound))
            pending.callback(api,cuda.cuModuleUnload,self.mod)
            def reserve(value):
                ptr=alloc(value)
                pending.callback(api,cuda.cuMemFree_v2,ptr)
                return ptr
            self.F={}
            for name in ['rows','forward1','forward2','mid','inverse2','inverse1','energy']:
                f=V()
                api(cuda.cuModuleGetFunction,C.byref(f),self.mod,name.encode())
                self.F[name]=f
            w=roots(N)
            self.w,self.wi=reserve(w),reserve(np.roll(w[::-1],1,axis=0))
            self.pr=reserve(pr)
            self.js=reserve(bs*4)
            self.cnt=reserve(bs*4)
            self.data=reserve(bs*N*4)
            self.value=reserve(bs*8)
            self.peak=reserve(bs*4)
            self.mass=reserve(bs*8)
            self.third=reserve(bs*8)
            self.over=reserve(bs*8)
            self._resources=pending.pop_all()

    def stop(self):
        self._resources.close()

    def __enter__(self):
        return self

    def __exit__(self,exc_type,exc,tb):
        self.stop()

    def run(self,js,profile=False):
        n=len(js)
        assert 0<n<=self.bs and self.N*n<2**32
        put(self.js,np.asarray(js,dtype=np.uint32))
        for x,sz in [(self.value,8),(self.cnt,4),(self.peak,4),(self.mass,8),(self.third,8),(self.over,8)]:api(cuda.cuMemsetD8_v2,x,0,C.c_size_t(n*sz))
        total=self.N*n
        def kernel(key,b,*ptr):
            pars=(V*len(ptr))(*(C.addressof(p) for p in ptr))
            if profile:sync();t=time.perf_counter()
            api(cuda.cuLaunchKernel,self.F[key],b,1,1,256,1,1,0,None,pars,None)
            if profile:sync();print(key,round((time.perf_counter()-t)*1000,3),'ms',flush=True)
        kernel('rows',total//256,self.data,self.pr,self.js,self.cnt)
        kernel('forward1',total//4096,self.data,self.w)
        kernel('forward2',total//4096,self.data,self.w)
        kernel('mid',total//(32*(self.N//16384)),self.data,self.w,self.wi)
        kernel('inverse2',total//4096,self.data,self.wi)
        kernel('inverse1',total//4096,self.data,self.wi)
        kernel('energy',total//256,self.data,self.value,self.peak,self.mass,self.js,self.third,self.over,self.cnt)
        counts=get(self.cnt,np.empty(n,np.uint32))
        if not np.array_equal(get(self.mass,np.empty(n,np.uint64)),counts.astype(np.uint64)**2):raise ValueError("mass mismatch")
        return counts,get(self.value,np.empty(n,np.uint64)),get(self.peak,np.empty(n,np.uint32)),get(self.third,np.empty(n,np.uint64)),get(self.over,np.empty(n,np.uint64))
def reference(pr,j,b,N):
    from scipy.fft import rfft,irfft
    a=np.flatnonzero(pr[:b]&pr[j-1:j-1-b:-1])
    w=np.bincount(np.concatenate((a,j-1-a))%N,minlength=N)
    c=np.rint(irfft(rfft(w)**2)).astype(np.int64)
    m=int(w.sum());e=int(c@c)
    z=c.copy()
    if N==1<<20:z[(j-1)%N]=0
    if N==4*b:
        return m,e,int(z.max()),int((c*c)@c),int(np.maximum(0,7690000*z-134*m*m).sum())
    return m,e,int(z.max())
def check20(store):
    if store.shape != (1<<19,5):raise ValueError("shape")
    v=h=0
    for i,row in enumerate(store):
        m,e,peak,cube,z=map(int,row)
        if not (7690<=m<=35000 and e*10**8<=468*m**4 and
                cube*10**16<=556**2*m**6 and 10000*z<=1035*1000*m*m):
            raise ArithmeticError((i,m,e,cube,z))
        if cube*int(store[v,0])**6>int(store[v,3])*m**6:v=i
        if z*int(store[h,0])**2>int(store[h,4])*m**2:h=i
    for name,i in (("third",v),("excess",h)):
        print(name,2**20+2*i,store[i].tolist())

def check_band(k,batch=64,save=None,pause=0.0):
    initialize()
    if not __debug__:raise RuntimeError("Do not disable assertions.")
    assert all(P%q for q in range(2,math.isqrt(P)+1))
    N=1<<k;M=N if k==20 else N//2;b=N//4;pr=primebits(N)
    assert k in (20,21,22)
    assert int(pr[:b].sum())*2<=400000
    total=N//2
    store=np.empty((total,5 if k==20 else 3),np.uint64)
    start=time.perf_counter()
    with Run(M,b,batch,pr) as run:
        for step in range(0,total,batch):
            js=np.arange(total+step,min(N,total+step+batch),dtype=np.uint32)
            m,e,peak,cube,over=run.run(js)
            if np.any(m==0) or np.any(peak==0) or np.any(peak>2*m) or np.any(m%2):
                raise ValueError(f'bad counts near {total+step}')
            chunk=store[step:step+len(js)]
            chunk[:,0]=m;chunk[:,1]=e;chunk[:,2]=peak
            if k==20:
                if np.any(m>35000):raise ArithmeticError("outside cubic range")
                chunk[:,3]=cube;chunk[:,4]=over
            if pause:time.sleep(pause)
            if (step+len(js))%65536==0 or step+len(js)==total:
                t=step+len(js)
                x=store[:t]
                ratios=x[:,1]/x[:,0].astype(float)**4
                print('k',k,'checked',t,'time',round(time.perf_counter()-start,2),
                    'low',x[:,0].min(),'peak ratio x 1e6',round(float(ratios.max())*1e6,9),
                    'at',2*(total+int(ratios.argmax())),flush=True)
    for i in [0,total//5,total//3,total//2,total-1]:
        check=reference(pr,i+total,b,M)
        if tuple(map(int,store[i]))!=check: raise ValueError(f"reference mismatch at {2*(i+total)}")
    if save: np.save(save,store)
    low=int(store[:,0].min());hi=int(store[:,0].max())
    z=min(range(total),key=lambda i: int(store[i,0]))
    v=0
    for u in range(total):
        if int(store[u,1])*int(store[v,0])**4>int(store[v,1])*int(store[u,0])**4:v=u
    print('band',k,'all rows',total,'min-max',low,hi,'at min',2*(total+z),
        'max ratio n=',2*(total+v),'m,E,peak=',store[v].tolist(),flush=True)
    if k==20:
        check20(store)
    if k==21:
        u=0
        for i in range(total):
            if int(store[i,2])*int(store[u,0])**2>int(store[u,2])*int(store[i,0])**2:u=i
        if low<13882 or hi>110000 or 10**9*int(store[v,1])>2430*int(store[v,0])**4:
            raise ArithmeticError("row input failed")
        if 50*13882*int(store[u,2])>9*int(store[u,0])**2:
            raise ArithmeticError("secondary peak failed")
        print("max normalized secondary peak",store[u].tolist(),2*(total+u),13882*int(store[u,2])/int(store[u,0])**2)
    if k==22 and not (low>=25384 and int(store[v,1])*10**7 <= 13*int(store[v,0])**4):
        raise ArithmeticError('target inequality failed')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--band',type=int,choices=[20,21,22],required=True)
    p.add_argument('--save',help='optional array of endpoint counts, energies and peaks')
    p.add_argument('--pause',type=float,default=0.0)
    opt=p.parse_args()
    check_band(opt.band,save=opt.save,pause=opt.pause)
