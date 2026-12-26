/* Complete finite test after GaussianTrace.bounded_iff and unit normalization.
   Compile with leanc -O3 -DRADIUS=4096 Representatives.c -o check.exe.
   No floating-point arithmetic. Only rational-prime norms are accepted. */
#ifndef RADIUS
#define RADIUS 4096
#endif
#if RADIUS < 1 || RADIUS > 4096
#error RADIUS outside certified arithmetic range
#endif
#define LIMIT (RADIUS*RADIUS)
#define SIEVE (1<<26)
#define OPTIONS 2048
extern int printf(const char *, ...);
typedef struct { int x,y; } G;
typedef long long I;
static G add(G a,G b) {return (G){a.x+b.x,a.y+b.y};}
static G sub(G a,G b) {return (G){a.x-b.x,a.y-b.y};}
static G mul(G a,G b) {return (G){a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x};}
static G sq(G a) {return mul(a,a);}
static I norm(G a) {return (I)a.x*a.x+(I)a.y*a.y;}
static G val(G z,G u,G v) {return add(sq(z),mul(u,v));}
static int root(int n) {
    int a=0,b=16385;
    while (a+1<b) {int k=(a+b)/2;if(k*k<=n)a=k;else b=k;}
    return a;
}
static unsigned char composite[(SIEVE>>3)+1];
static int prime(I n) {
    return n>=2 && n<=SIEVE && !(composite[n>>3]&(1u<<(n&7)));
}
static G x[OPTIONS],a[OPTIONS],c[OPTIONS],base[OPTIONS];
static int count;
static I total,hits,triangular,trials,swaps;
static int most;
static G hard[3];
static int prepare(void) {
    for(int q=2;q*q<=SIEVE;++q)
        if(prime(q))for(int j=q*q;j<=SIEVE;j+=q) composite[j>>3]|=1u<<(j&7);
    G units[4]={{1,0},{0,1},{-1,0},{0,-1}};
    G r={1,1};
    for(int n=0;n<=81;++n)
      for(int i=-9;i<=9;++i)for(int j=-9;j<=9;++j)if(i*i+j*j==n)
        for(int l=0;l<4;++l){
          int k=count++;
          if(k>=OPTIONS)return 0;
          x[k]=(G){i,j};a[k]=units[l];
          c[k]=mul(units[(4-l)%4],sub(r,sq(x[k])));
          if(norm(sub(val(x[k],a[k],c[k]),r)))return 0;
        }
    int m=count;
    if(2*m>OPTIONS)return 0;
    for(int k=0;k<m;++k) {
        x[m+k]=x[k]; a[m+k]=c[k]; c[m+k]=a[k];
        if(norm(sub(val(x[m+k],a[m+k],c[m+k]),r)))return 0;
    }
    count=2*m;
    return 1;
}
/* The second value is base[k] + (u-a[k])*v. Recheck successes by
   direct substitution, independently of the inner-loop expansion. */
static int test(G z,G u,int tri,int minV,int maxV) {
    for(int k=0;k<count;++k)base[k]=sub(sq(sub(z,x[k])),mul(sub(u,a[k]),c[k]));
    int b=root(maxV);
    for(int i=-b;i<=b;++i) {
      int hi=root(maxV-i*i);
      for(int j=-hi+((i+hi)&1);j<=hi;j+=2) {
        G v={i,j};
        if(norm(v)<minV || norm(val(z,u,v))>LIMIT)continue;
        ++total;triangular+=tri;
        int k=0;
        for(;k<count;++k) {
          G q=add(base[k],mul(sub(u,a[k]),v));
          if(prime(norm(q))) {
            G check=val(sub(z,x[k]),sub(u,a[k]),sub(v,c[k]));
            if(norm(sub(q,check)) || !prime(norm(check)))return 0;
            ++hits;
            break;
          }
        }
        if(k==count){
          printf("unresolved (%d,%d) (%d,%d) (%d,%d)\n",z.x,z.y,u.x,u.y,v.x,v.y);
          return 0;
        }
        swaps+=k>=count/2;
        trials+=k+1;
        if(k+1>most){most=k+1;hard[0]=z;hard[1]=u;hard[2]=v;}
      }
    }
    return 1;
}
int main(void) {
    if(!prepare())return 1;
    /* N(z)<=R, N(u)<=2R, N(u)N(v)<=4R^2. Triangular N(v)<=2N(z).
       Squares, products, coordinates before norm all fit signed 32 bits.
       The largest possible |u-a| is <174, |v-c|<5880. Use 64-bit norms. */
    int h=root(RADIUS), b=root(2*RADIUS);
    for(int m=1;m<=h;++m)for(int n=(m+1)&1;n<=h;n+=2) {
      G z={m,n};int Z=(int)norm(z);
      if(Z>RADIUS)continue;
      if(!test(z,(G){0,0},1,0,2*Z))return 2;
      for(int i=1;i<=b;++i)for(int j=i&1;j<=b;j+=2) {
        G u={i,j};int U=(int)norm(u);
        if(U<2*Z || U>2*RADIUS)continue;
        if(!test(z,u,0,U,4*LIMIT/U))return 2;
      }
    }
    printf("N(Q) <= %d. First Q = 1+i. Both norms rational primes.\n",LIMIT);
    printf("representatives %lld triangular %lld verified %lld trials %lld\n",total,triangular,hits,trials);
    printf("second family %lld\n",swaps);
    printf("maximum %d of %d at (%d,%d) (%d,%d) (%d,%d)\n",most,count,
        hard[0].x,hard[0].y,hard[1].x,hard[1].y,hard[2].x,hard[2].y);
    return total!=hits;
}
