// Extension of HighRows.cu to three adjacent low-prime slabs.
// Q_t replaces Q_{t-2} after reading it. Keep the spectra in a rotating pair.
extern "C" {
__global__ void step3(U* data,const U* recent,U* two,const U* a,const U* b,
                       const U* c,const uint2* wf,const uint2* wi){
    U i=index();
    U x=dft32(data[i],wf);
    U z=normal(product(a[i],x)+product(b[i],recent[i]));
    z=normal(z+product(c[i],two[i]));
    two[i]=x;
    data[i]=dft32(z,wi);
}
__global__ void direct3(const U* a,const U* b,const U* c,const U* q0,const U* q1,
                         const U* q2,const U* q3,L* stats){
    U j=index(),r=U(stats[2]);
    U x=__popc(~(a[j]|matching(q0,q1,r,j)))
       +__popc(~(b[j]|matching(q1,q2,r,j)))
       +__popc(~(c[j]|matching(q2,q3,r,j)));
    accumulate(stats+3,x);
}
// In addition to the total mass, check the even-degree mass (evaluation at -1).
__global__ void parity3(const U* mask, L* stats){
    U j=index();
    accumulate(stats+4,__popc((~mask[j])&0x55555555u));
}
__global__ void result3(const U* data,U* tail,L* stats){
    U i=index();
    U a=unscale(data[i]),b=unscale(data[i+H]);
    U x=a+tail[i];
    tail[i]=b;
    accumulate(stats+1,L(a)+b);
    accumulate(stats+5,(i&1)?0:L(a)+b);
    L m=(L(x)<<32)|i;
    #pragma unroll
    for(int s=16;s;s/=2){
        L u=__shfl_down_sync(~0u,m,s);
        m=m<u?m:u;
    }
    if(threadIdx.x%32==0)atomicMin(stats+2,m);
}
}
