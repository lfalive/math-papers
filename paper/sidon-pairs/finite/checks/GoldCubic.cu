// Fixed point evaluation of the absolute third moment. Q30 roots and Q14 data.
using U=unsigned;
using L=unsigned long long;
using I=long long;
using V=int2;
#define INL __device__ __forceinline__
INL V plusv(V a,V b) {return make_int2(a.x+b.x,a.y+b.y);}
INL V minusv(V a,V b) {return make_int2(a.x-b.x,a.y-b.y);}
INL V mulv(V a,V b){
    I x=I(a.x)*b.x-I(a.y)*b.y, y=I(a.x)*b.y+I(a.y)*b.x;
    return make_int2((x+(1LL<<29))>>30,(y+(1LL<<29))>>30);
}
template<int K> INL void fft(V (&v)[K]) {
    @BODY@
}
template<int R> INL int rev(int i){return __brev(i)>>(R==16?28:29);}
template<int K> INL void outer(V *array,const V *w,V *s){
    const U tid=threadIdx.x,l=tid&31,r=tid>>5,block=blockIdx.x;
    const U base=(block/(K/32))*(128*K);
    const U t=(block%(K/32))*32+l;
    V *data=array+base+t;
    V v[16];
    #pragma unroll
    for(int j=0;j<16;j++)v[j]=data[(r+8*j)*K];
    fft<16>(v);
    #pragma unroll
    for(int k=0;k<16;k++){
        int a=rev<16>(k);
        s[a*256+tid]=mulv(v[k],w[(r*a)*(NN/128)]);
    }
    __syncthreads();
    #pragma unroll
    for(int h=0;h<2;h++){
        V b[8]; int a=r+8*h;
        #pragma unroll
        for(int j=0;j<8;j++) b[j]=s[(a*8+j)*32+l];
        fft<8>(b);
        #pragma unroll
        for(int k=0;k<8;k++) {
            int ix=a+16*rev<8>(k);
            data[ix*K]=mulv(b[k],w[t*ix*(NN/(128*K))]);
        }
    }
}
// Exact upper bound: sqrt gives only an initial guess, checked before use.
INL L cube(V v,U *err){
    L z=L(I(v.x)*v.x)+L(I(v.y)*v.y);
    L t=L(sqrt(double(z)));
    t+=L(t*t<z);
    if(t*t<z || t>2147483647ULL) atomicExch(err,1);
    L a=z*t,b=__umul64hi(z,t);
    return ((a>>42)|(b<<22))+1;
}
extern "C" {
__global__ void rows(V *X,const unsigned char *pr,const U *js,U *cnt){
    U tid=blockIdx.x*blockDim.x+threadIdx.x;
    U row=tid/NN,i=tid%NN;
    U j=js[row], other=(j-1-i)&(NN-1);
    U q=0;
    if(i<BOUND) q+=pr[i]&pr[j-1-i];
    if(other<BOUND) q+=pr[other]&pr[j-1-other];
    X[tid]=make_int2(q<<14,0);
    #pragma unroll
    for(int h=16;h;h>>=1) q+=__shfl_down_sync(~0u,q,h);
    if((threadIdx.x&31)==0 && q>0) atomicAdd(cnt+row,q);
}
__global__ void forward1(V *X,const V *w) {__shared__ V s[4096];outer<NN/128>(X,w,s);}
__global__ void forward2(V *X,const V *w) {__shared__ V s[4096];outer<NN/16384>(X,w,s);}
__global__ void measure(V *X,const V *w,L *total,L *even,U *err){
    __shared__ V s[4096];
    constexpr int M=NN/16384,J=M/8;
    const U tid=threadIdx.x,r=tid&7,row=tid>>3;
    V *data=X+blockIdx.x*(32*M);
    V v[J];
    #pragma unroll
    for(int j=0;j<J;j++) v[j]=data[row*M+r+8*j];
    fft<J>(v);
    V *b0=s+(row>>2)*(4*M)+8*(row&3);
    #pragma unroll
    for(int k=0;k<J;k++) {
        int a=rev<J>(k);
        b0[32*a+(r^(a&7))]=mulv(v[k],w[r*a*(NN/M)]);
    }
    __syncwarp();
    L value=0;
    #pragma unroll
    for(int h=0;h<J/8;h++){
        int a=r+8*h;
        V b[8];
        #pragma unroll
        for(int j=0;j<8;j++) b[j]=b0[32*a+(j^r)];
        fft<8>(b);
        #pragma unroll
        for(int k=0;k<8;k++) value+=cube(b[k],err);
    }
    #pragma unroll
    for(int h=16;h;h>>=1) value+=__shfl_down_sync(~0u,value,h);
    // After the two outer layers, the block order is (k mod 128, floor(k/128) mod 128).
    const U item=blockIdx.x/(16384/32);
    if((threadIdx.x&31)==0){
        atomicAdd(total+item,value);
        if((blockIdx.x/(128/32))%2==0) atomicAdd(even+item,value);
    }
}
}
