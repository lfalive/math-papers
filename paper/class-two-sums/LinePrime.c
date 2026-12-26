// One deterministic line per target, both normalized norms prime.
#ifndef SIDE
#define SIDE 4096
#endif
#define LIMIT 2048
#define CAP (11*(SIDE+LIMIT+10)*(SIDE+LIMIT+10))
#if CAP > 2000000000LL
#error input range too large
#endif
extern int printf(const char *, ...);
extern int fflush(void *);
typedef struct { int r, d, e; } Seed;
static const Seed opts[2][8]={
 {{0,-1,1},{1,-3,2},{0,-5,1},{-1,-3,2},{2,-3,1},{-2,-3,1},{3,-1,2},{3,-5,2}},
 {{1,-3,1},{2,-3,1},{1,-2,1},{-1,-4,1},{1,-5,1},{-1,-3,1},{-1,-1,1},{-2,-3,1}}
};
static unsigned char bad[(CAP>>3)+1];
static int prime(int n){return n>=2 && !(bad[n>>3] & (1u<<(n&7)));}
static int norm(int j,int x,int y){return x*x+j*x*y+(5+4*j)*y*y;}
static int ok(int n){return n%2 && n%3;}
static int choice[6][6], count[16], xs[16][2*LIMIT+1];
static Seed s[16];
int main(void){
 for(int p=2;p*p<=CAP;++p)if(prime(p))
  for(int q=p*p;q<=CAP;q+=p)bad[q>>3]|=1u<<(q&7);
 for(int j=0;j<2;++j){
  for(int a=0;a<16;++a){
   s[a]=opts[j][a%8]; if(a>=8)s[a].d+=6;
   int r=s[a].r,d=s[a].d,e=s[a].e;
   count[a]=0;
   for(int k=0;k<=2*(LIMIT/e);++k){
    int t=(k&1)? (k+1)/2: -k/2, x=r+e*t, f=norm(j,x,d);
    if(f%e)return 2;
    if(prime(f/e))xs[a][count[a]++]=x;
   }
  }
  for(int x=0;x<6;++x)for(int y=0;y<6;++y){
   int a=0;
   for(;a<8;++a){
    int r=s[a].r,d=s[a].d,e=s[a].e;
    if(ok(norm(j,r,d)/e)&&ok(norm(j,r,d+6)/e)&&ok(norm(j,x-r,y-d)))break;
   }
   if(a==8)return 3;
   choice[x][y]=a;
  }
  int total=0,miss=0,twice=0,worst=-1,wx=0,wy=0,wi=0,wa=0,c32=0,c128=0,c512=0;
  for(int y=-SIDE;y<=SIDE;++y)for(int x=-SIDE;x<=SIDE;++x){
   int a=choice[(x%6+6)%6][(y%6+6)%6];
   if(s[a].d==y)a+=8;
   int v=y-s[a].d, h=(5+4*j)*v*v;
   if(!v)return 4;
   int k=0,i=0;
   for(;k<count[a];++k){
    i=xs[a][k];int u=x-i;
    if(prime(u*(u+j*v)+h))break;
   }
   if(k==count[a]){if(++miss<=4)printf("miss %d %d\n",x,y);continue;}
   int delta=i-s[a].r;
   if(delta<0)delta=-delta;
   if(worst<delta){worst=delta;wx=x;wy=y;wi=i;wa=a;}
   c32+=delta<=32;c128+=delta<=128;c512+=delta<=512;
   ++total; twice+=s[a].e==2;
  }
  int wd=s[wa].d,we=s[wa].e;
  printf("D%d side=%d checked=%d solved=%d misses=%d e2=%d\n",j?35:5,SIDE,(2*SIDE+1)*(2*SIDE+1),total,miss,twice);
  printf("abs(e*t) <=32:%d <=128:%d <=512:%d max=%d\n",c32,c128,c512,worst);
  printf("max witness x=%d y=%d r=%d d=%d e=%d t=%d i=%d F=%d G=%d\n",wx,wy,s[wa].r,wd,we,(wi-s[wa].r)/we,wi,norm(j,wi,wd)/we,norm(j,wx-wi,wy-wd));
  fflush((void*)0);
  if(miss)return 1;
 }
 return 0;
}
