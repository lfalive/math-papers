using V=double2;
using U=unsigned;
constexpr U N=1<<19;
#define INL __device__ __forceinline__
INL V mul(V a,V b){return make_double2(a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x);}
template<int M> INL void fft(V (&a)[M],const V *w){
    #pragma unroll
    for(int m=M;m>1;m/=2){
        #pragma unroll
        for(int h=0;h<M/2;h++){
            int j=h%(m/2), i=h/(m/2)*m+j, k=i+m/2;
            V v=a[i], z=a[k];
            a[i]=make_double2(v.x+z.x,v.y+z.y);
            V b=make_double2(v.x-z.x,v.y-z.y);
            a[k]=j?mul(b,w[(N/m)*j]):b;
        }
    }
}
template<int J> INL int rev(U k) {return __brev(k)>>(J==16?28:29);}
// An in-place decimation in frequency of 8J rows of L columns.
template<int J,int L> INL void outer(V *X,const V *w,V *s){
    const U l=threadIdx.x%16, r=threadIdx.x/16;
    const U t=(blockIdx.x%(L/16))*16+l;
    V *p=X+(blockIdx.x/(L/16))*8*J*L+t;
    V a[J];
    #pragma unroll
    for(int j=0;j<J;j++) a[j]=p[(r+8*j)*L];
    fft(a,w);
    #pragma unroll
    for(int k=0;k<J;k++){
        int h=rev<J>(k);
        s[(8*h+r)*16+l]=mul(a[k],w[r*h*(N/(8*J))]);
    }
    __syncthreads();
    #pragma unroll
    for(int h=r;h<J;h+=8){
        V b[8];
        #pragma unroll
        for(int j=0;j<8;j++) b[j]=s[(8*h+j)*16+l];
        fft(b,w);
        #pragma unroll
        for(int k=0;k<8;k++){
            int ix=h+J*rev<8>(k);
            p[ix*L]=mul(b[k],w[t*ix*(N/(8*J*L))]);
        }
    }
}
extern "C" {
__global__ void rows(V *X,const unsigned char *prime,const uint2 *js,U *cnt){
    const U i=blockIdx.x*blockDim.x+threadIdx.x, h=i/N;
    U j=js[h].x,x=3*(i%N)+(2*(j-1))%3,y=j-1-x;
    U b=(x<j && (x<N/4 || y<N/4) && prime[x] && prime[y])?1:0;
    X[i]=make_double2(double(b)/js[h].y,0);
    #pragma unroll
    for(int t=16;t;t>>=1) b+=__shfl_down_sync(~0u,b,t);
    if((threadIdx.x%32)==0 && b>0) atomicAdd(cnt+h,b);
}
__global__ void first(V *X,const V *w){__shared__ V s[2048];outer<16,4096>(X,w,s);}
__global__ void second(V *X,const V *w){__shared__ V s[1024];outer<8,64>(X,w,s);}
__global__ void pack(V *X,const double *F,const double *u){
    const U i=blockIdx.x*blockDim.x+threadIdx.x,k=i%N;
    const U j=i-k+((2*k)%N);
    X[i]=make_double2(F[i]*u[k],F[j]/(u[k]*u[k]));
}
__global__ void last(V *X,const V *w,double *F,U *caps,U pass){
    __shared__ V s[1024];
    const U a=threadIdx.x%8, row=threadIdx.x/8, b=16*blockIdx.x+row;
    const U ix=b/8192, low=(b/64)%128+128*(b%64);
    V v[8];
    #pragma unroll
    for(int t=0;t<8;t++) v[t]=X[b*64+a+8*t];
    fft(v,w);
    #pragma unroll
    for(int k=0;k<8;k++){
        U h=rev<8>(k);
        s[64*row+8*h+(a^h)]=mul(v[k],w[a*h*(N/64)]);
    }
    __syncwarp();
    #pragma unroll
    for(int t=0;t<8;t++) v[t]=s[64*row+8*a+(t^a)];
    fft(v,w);
    #pragma unroll
    for(int k=0;k<8;k++){
        U j=low+8192*(a+8*rev<8>(k));
        double x=v[k].x,y=v[k].y;
        if(!pass){
            double t=x*x+y*y;
            F[ix*N+j]=t*__dsqrt_rn(t);
        }else if(j<=87381){
            double z=1e12/N;
            U *out=caps+ix*4+(j?2:0);
            if(!(fabs(x)<100 && fabs(y)<100)){atomicExch(out,0xffffffffu);}
            else{
                atomicMax(out,__double2uint_ru(fmax(0.,x*z)));
                atomicMax(out+1,__double2uint_ru(fmax(0.,y*z)));
            }
        }
    }
}
}
