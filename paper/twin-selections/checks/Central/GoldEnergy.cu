// Exact cyclic convolution. W is a multiplier and its Shoup quotient.
// All butterflies keep their results in [0,2P); 4P fits in one word.
using U = unsigned int;
using L = unsigned long long;
constexpr U P = 167772161u;
constexpr U PINV = @PINV@u;
#define INL __device__ __forceinline__
INL U normal(U a) { return a >= 2*P ? a-2*P : a; }
INL U mulw(U a, uint2 w) {
    const U q=__umulhi(a,w.y);
    return w.x*a - q*P;
}
INL U square_mont(U a) {
    U q=a*a*PINV;
    return __umulhi(a,a) + __umulhi(q,P) + (q!=0);
}
template<bool inv,int K> INL void fft(U (&v)[K]) {
    @BODY@
}
template<int R> INL int rev(int i) {return __brev(i)>>(R==16?28:29);}
template<bool inv> INL U twiddle(U v, const uint2 *table, U exp) {
    return mulw(v,table[exp]);
}

// First two layers. Thread groups of 8 warps perform 32 radix-128 DFTs.
// K is the stride within one such transform. Rows consist of N entries.
template<bool inv,int N,int K>
INL void outer(U *array, const uint2 *w, U *s) {
    const U tid=threadIdx.x,l=tid&31,r=tid>>5;
    const U block=blockIdx.x;
    const U base=(block/(K/32))*(128*K);
    const U t=(block%(K/32))*32+l;
    U *data=array+base+t;
    U v[16];
    if(!inv) {
        #pragma unroll
        for(int j=0;j<16;j++) v[j]=data[(r+8*j)*K];
        fft<false,16>(v);
        #pragma unroll
        for(int k=0;k<16;k++) {
            int a=rev<16>(k);
            s[a*256+tid]=twiddle<false>(v[k],w,(r*a)*(N/128));
        }
        __syncthreads();
        #pragma unroll
        for(int h=0;h<2;h++) {
            U b[8];
            int a=r+8*h;
            #pragma unroll
            for(int j=0;j<8;j++) b[j]=s[(a*8+j)*32+l];
            fft<false,8>(b);
            #pragma unroll
            for(int k=0;k<8;k++) {
                int ix=a+16*rev<8>(k);
                data[ix*K]=twiddle<false>(b[k],w,t*ix*(N/(128*K)));
            }
        }
    } else {
        #pragma unroll
        for(int h=0;h<2;h++) {
            U b[8];
            int a=r+8*h;
            #pragma unroll
            for(int j=0;j<8;j++) {
                int ix=a+16*j;
                b[j]=twiddle<true>(data[ix*K],w,t*ix*(N/(128*K)));
            }
            fft<true,8>(b);
            #pragma unroll
            for(int k=0;k<8;k++) {
                int j=rev<8>(k);
                s[(a*8+j)*32+l]=twiddle<true>(b[k],w,(a*j)*(N/128));
            }
        }
        __syncthreads();
        #pragma unroll
        for(int a=0;a<16;a++) v[a]=s[a*256+tid];
        fft<true,16>(v);
        #pragma unroll
        for(int k=0;k<16;k++) data[(r+8*rev<16>(k))*K]=v[k];
    }
}

// Last layer and the pointwise square. Exactly one inverse scaling per row.
template<int N> INL void middle(U *array,const uint2 *wf,const uint2 *wi,U *s) {
    constexpr int M=N/16384, J=M/8;
    U tid=threadIdx.x,r=tid&7,row=tid>>3;
    U *data=array+blockIdx.x*(32*M);
    U v[J];
    #pragma unroll
    for(int j=0;j<J;j++) v[j]=data[row*M+r+8*j];
    fft<false,J>(v);
    U *b0=s+(row>>2)*(4*M)+8*(row&3);
    #pragma unroll
    for(int k=0;k<J;k++) {
        int a=rev<J>(k);
        b0[32*a+(r^(a&7))]=twiddle<false>(v[k],wf,r*a*(N/M));
    }
    __syncwarp();
    #pragma unroll
    for(int h=0;h<J/8;h++){
        int a=r+8*h;
        U b[8],c[8];
        #pragma unroll
        for(int j=0;j<8;j++) b[j]=b0[32*a+(j^r)];
        fft<false,8>(b);
        #pragma unroll
        for(int k=0;k<8;k++) c[rev<8>(k)]=square_mont(b[k]);
        fft<true,8>(c);
        __syncwarp();
        #pragma unroll
        for(int k=0;k<8;k++) {
            int j=rev<8>(k);
            b0[32*a+(j^r)]=twiddle<true>(c[k],wi,j*a*(N/M));
        }
    }
    __syncwarp();
    #pragma unroll
    for(int a=0;a<J;a++) v[a]=b0[32*a+(r^(a&7))];
    fft<true,J>(v);
    #pragma unroll
    for(int k=0;k<J;k++) data[row*M+r+8*rev<J>(k)]=v[k];
}

extern "C" {
#define ROUTINE(n,v,fn) __global__ void n(U *X,const uint2 *w) {__shared__ U s[4096];outer<v,NN,fn>(X,w,s);}
ROUTINE(forward1,false,NN/128)
ROUTINE(forward2,false,NN/16384)
ROUTINE(inverse1,true,NN/128)
ROUTINE(inverse2,true,NN/16384)
__global__ void mid(U *X,const uint2 *w,const uint2 *wi) {__shared__ U s[4096];middle<NN>(X,w,wi,s);}

// n=2j, x=2d+1, n-x=2(j-1-d)+1. We include both endpoints.
__global__ void rows(U *data,const unsigned char *pr,const U *js,U *cnt){
    U tid=blockIdx.x*blockDim.x+threadIdx.x;
    U row=tid/NN,i=tid%NN;
    U j=js[row], other=(j-1-i)&(NN-1);
    U q=0;
    if(i<BOUND) q+=pr[i]&pr[j-1-i];
    if(other<BOUND) q+=pr[other]&pr[j-1-other];
    data[tid]=q;
    #pragma unroll
    for(int h=16; h; h>>=1)q+=__shfl_down_sync(~0u,q,h);
    if((threadIdx.x&31)==0 && q>0)atomicAdd(cnt+row,q);
}
__global__ void energy(U *data,L *sum,U *peak,L *mass, const U *js,L *cubes,L *over,const U *cnt){
    U tid=blockIdx.x*blockDim.x+threadIdx.x;
    U row=tid/NN;
    U x=mulw(data[tid],make_uint2(@SCALE@));
    x=x<P?x:x-P;
    L value=L(x)*x;L y=0;
    if constexpr (NN==4*BOUND)y=value*x;
    U acc=x;
    if constexpr (NN==(1u<<20)) { if(tid%NN==(js[row]-1)%NN) x=0; }
    L bound=L(134)*cnt[row]*cnt[row];
    L ac=L(7690000)*x;L exc=(NN==4*BOUND && ac>bound)?ac-bound:0;
    #pragma unroll
    for(int h=16;h;h>>=1) {
        exc+=__shfl_down_sync(~0u,exc,h);
        acc+=__shfl_down_sync(~0u,acc,h);
        value+=__shfl_down_sync(~0u,value,h);y+=__shfl_down_sync(~0u,y,h);
        x=max(x,__shfl_down_sync(~0u,x,h));
    }
    if((threadIdx.x&31)==0){
        atomicAdd(sum+row,value);atomicAdd(cubes+row,y);atomicAdd(over+row,exc);
        atomicAdd(mass+row,(L)acc);
        atomicMax(peak+row,x);
    }
}
}
