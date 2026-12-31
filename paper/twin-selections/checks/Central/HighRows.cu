// Uses GoldEnergy.cu through the first radix-128 layer definition.
// NN = 2^26, product of three 128s and one 32.
constexpr U H=NN/2, D=H/32;

INL U product(U x,U y) {
    U q=x*y*PINV;
    return __umulhi(x,y)+__umulhi(q,P)+(q!=0);
}
INL U dft32(U x,const uint2* w){
    const U r=threadIdx.x%32;
    x=__shfl_sync(~0u,x,__brev(r)>>27);
    #pragma unroll
    for(int i=1;i<=16;i*=2){
        U y=__shfl_xor_sync(~0u,x,i);
        U a=(r&i)?y:x,b=(r&i)?x:y;
        b=mulw(b,w[(r&(i-1))*(NN/(2*i))]);
        x=normal((r&i)?a+2*P-b:a+b);
    }
    return x;
}
INL U index(){return blockIdx.x*blockDim.x+threadIdx.x;}
INL U unscale(U x){
    x=mulw(x,make_uint2(@SCALE@));
    return x<P?x:x-P;
}
INL void accumulate(L* ptr,L x){
    #pragma unroll
    for(int s=16;s;s/=2)x+=__shfl_down_sync(~0u,x,s);
    if(threadIdx.x%32==0 && x)atomicAdd(ptr,x);
}
extern "C" {
#define LAYER(key,inv,stride) __global__ void key(U* x,const uint2* w){__shared__ U s[4096];outer<inv,NN,stride>(x,w,s);}
LAYER(f1,false,NN/128)
LAYER(f2,false,NN/16384)
LAYER(f3,false,32)
LAYER(i1,true,NN/128)
LAYER(i2,true,NN/16384)
LAYER(i3,true,32)
__global__ void roots(uint2* wf,uint2* wi,const U* pow){
    U i=index();
    U x=L(pow[i%8192])*pow[8192+i/8192]%P;
    uint2 z=make_uint2(x,(L(x)<<32)/P);
    wf[i]=z;
    wi[(-i)&(NN-1)]=z;
}
// Bits set at composites, for q=lo+2*i. The first multiple
// is at least p^2. Threads distribute hits of small primes.
__global__ void sieve(U* mask,const U* primes,U count,U skip,U threads,L lo){
    U k=skip+index()/threads;
    if(k>=count)return;
    L p=primes[k],sq=p*p;
    if(sq>=lo+NN)return;
    U i=sq>=lo?(sq-lo)/2:((p-lo%p)*((p+1)/2))%p;
    for(L j=i+p*(index()%threads);j<H;j+=p*threads)
        atomicOr(mask+j/32,1u<<(j%32));
}
__global__ void init(U* data,const U* mask,L* stats){
    U i=index();
    U x=mask[i/32];
    data[i]=1^((x>>(i%32))&1u);
    data[i+H]=0;
    if(i%32==0)atomicAdd(stats,L(__popc(~x)));
}
__global__ void save(U* data,const uint2* wf){
    U i=index();
    data[i]=dft32(data[i],wf);
}
// At time t, form P_0 Q_t + P_1 Q_{t-1} and remember Q_t.
__global__ void step(U* data,U* last,const U* a,const U* b,const uint2* wf,const uint2* wi){
    U i=index();
    U x=dft32(data[i],wf);
    U z=normal(product(a[i],x)+product(b[i],last[i]));
    last[i]=x;
    data[i]=dft32(z,wi);
}
__global__ void result(const U* data,U* tail,L* stats){
    U i=index();
    U a=unscale(data[i]),b=unscale(data[i+H]);
    U x=a+tail[i];
    tail[i]=b;
    accumulate(stats+1,L(a)+b);
    L m=(L(x)<<32)|i;
    #pragma unroll
    for(int s=16;s;s/=2){
        L u=__shfl_down_sync(~0u,m,s);
        m=m<u?m:u;
    }
    if(threadIdx.x%32==0)atomicMin(stats+2,m);
}
// 32 Q bits beginning at r-32*j-31 (least significant first).
INL U matching(const U* now,const U* old,U r,U j){
    U start=r+H-32*j-31;
    U k=start/32;
    U a=k<D?old[k]:now[k-D];
    if(start%32==0)return __brev(a);
    U b=k+1<D?old[k+1]:now[k+1-D];
    return __brev(__funnelshift_r(a,b,start%32));
}
__global__ void direct(const U* a,const U* b,const U* q,const U* prev,const U* prev2,L* stats){
    U j=index(),r=U(stats[2]);
    U x=__popc(~(a[j]|matching(q,prev,r,j)))+__popc(~(b[j]|matching(prev,prev2,r,j)));
    accumulate(stats+3,x);
}
}
