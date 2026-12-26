"""Exact extension with (3,t-3), including the case of a second nonzero colour."""
from math import comb
from concurrent.futures import ProcessPoolExecutor
from Rank19 import red,P,m,F

from RankThree19 import Trial,up,sqrt,T

class Extra(Trial):
    """A fixed special row. The original solo bound (c=3) also covers c<=2."""
    def __init__(self,lo,w,prev):
        super().__init__(lo,w,prev)
        self.c=2

    def extra(self,s):
        v,a=self.cap(s)
        f,h=F(2*a,16*P),F(v,P*120)
        q=T/self.al**2
        J=F(915)/self.al**5
        U=F(10**6,4275)*q-q**2
        assert 0<J<U
        val=(sqrt((f+h)*U) if U*f<=J*(f+h) else sqrt(f*J)+sqrt(h*(U-J)))
        return F(252,4275)+1440*(q+val)/10**6

    def budget(self,s,lim,verbose=False):
        return super().budget(s,lim-up(self.extra(s)),verbose)

    def pairs(self):
        base=super().pairs()[0]
        return base+224*T*self.prev/self.w/self.al/10**6+F(15,4275),0,0

def evaluate(task):
    l,lo=task
    w,r=red(l,lo,cosine=True,reserve=True)
    if l==16:
        trial=Extra(lo,w,w*r)
        assert trial.budget(F(1),3*P//4)[0]
        assert trial.prove(F('.46'),F('.0001'))
    print(l,lo,int(w*P),-(-w*r*P//1) if r else 0,flush=True)
    return w,r

def check():
    prob=F(m*182,10**7)
    tail=(1+15*prob/F(m-32,m)**2)**8/16**6
    loss=F(32*comb(17,2)*3,4*m)+F(12*17+4*34+4,m)
    assert tail<F(1,30000) and loss<F(6,7)
    print('tail, loss',float(tail),float(loss),flush=True)
    al=F(m-30,m)
    tail_one=(1+15*prob/al**2)**8/16**4
    fixed=49+96+66+198+32+64+128+256
    assert fixed==889 and fixed+48*comb(16,2)//2<m
    assert tail_one<F(1,100)
    print('one mixed, tail',float(tail_one),flush=True)
    n=1<<19
    pr=bytearray([1])*(2*n);pr[:2]=bytes(2)
    for p in range(2,1025):
        if pr[p]:pr[p*p::p]=bytes((2*n-1-p*p)//p+1)
    for a in (1,2):
        targets=[v for v in range(n,2*n,2) if v%3==a]
        good=sum(pr[v-3] for v in targets if 2*(v-3)>=2*n)
        for size in (17,18):
            portion=1-F(comb(len(targets)-good,size),comb(len(targets),size))
            print(a,size,good,len(targets),int(portion*10**8),flush=True)
            assert portion>(F(9856,10000) if size==17 else F(9888,10000))
    tasks=[(l,i) for i in range(18) for l in (17,16) if i<=l]
    with ProcessPoolExecutor(1) as pool:results=list(pool.map(evaluate,tasks))
    print('min',*[min(int(w*P) for w,r in results if bool(r)==a) for a in [False,True]])
    assert min(w for w,r in results if r is None)>F(1,3000)
    assert min(w for w,r in results if r is not None)>F(1,25)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    check()
