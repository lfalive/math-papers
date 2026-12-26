"""Band 19. Evaluate the same-residue deletion ratios with a ranked cost for
each pair of rows of score >= 17/64. External row checks in RankMeans19.
"""
from functools import cache
from Blend19 import blend,cbrtfrac,cross3,cross4
from Progress20 import a_limit
from Pad19 import F,piG,clip,step,P,sqrt,E,K,m,R,T

BUDGET={16:(2470,2450,2440,2420,2410,2400,2400,2390,2390,2390,2380,2380,2380,2380,2370),
        17:(2610,2580,2570,2550,2540,2530,2530,2530,2520,2520,2520,2510,2510,2510,2500,2500),
        18:(2734,2708,2694,2681,2669,2662,2656,2652,2648,2645,2642,2638,2635,2633,2631,2629,2626)}
MH=4444
KH=F(10**6,MH)
DR=F('127.04')
PR=F('69.12')
LO=[blend(a,b,F(1,4)) for a,b in ((F('7.58'),E),(85,DR),(F('14.39'),R),(50,PR))]
HI=[E,DR,R,PR]

def envelope(W,qmax,a,tangent):
    # The two first-order variances together are at most
    #     2 sqrt(W q) - 2 q^2,  0 <= q <= qmax.
    # A tangent of slope -c suffices if c^2 (2a/d) <= 4 J.
    u=tangent
    assert 0<u<=qmax
    lower=sqrt(W/u)-F(2,P)
    assert lower>0 and lower**2<=W/u
    upper=sqrt(W/u)
    # Use a lower bound for the magnitude of the negative slope when
    # moving to the right of u, and an upper bound for the slope penalty.
    c=4*u-lower
    assert 0<4*u-upper<=c
    j=2*sqrt(W*u)-2*u*u-(4*u-upper)*(qmax-u)
    assert j>0
    if a*c*c<=4*j:return j
    return F(6*cbrtfrac((W/16)**2))

def red(l,lo,eps=30000,*,cosine=False,reserve=False):
    assert l in (16,17) and 0<=lo<=l
    h=l-lo
    goals=l+int(reserve)
    single=-(-(8 if l==16 else 6)*P//(m-2*(l-1))) if reserve else 0
    al,ah=(F(g-2*(l-1),g) for g in (m,MH))
    tt=F(MH-2*(h-1),MH-2*(l-1))
    H=HI+[F('9.457')*tt**4,F(129)*tt**6]
    L=LO+[LO[0]/al**4,LO[1]/al**6]
    if cosine:
        H[2],L[2]=F('14.40'),F('13.63')
    def data(d,i,x,amax):
        y=H if x else L
        z=[blend(v,w,F(i,d)) for v,w in zip(L,H)]
        big=i==d and x
        al0=ah if big else al
        ka=blend(K,KH,F(i,d))
        ki=KH if x else K
        mi=MH if big else m
        e4=(3*z[4]+y[4])/4
        d2=(2*z[5]+y[5])/3
        ey=(3*z[0]+y[0])/4
        q3=(2*z[2]+y[2])/3
        jcross=(d*d*ka*z[3] - (i*KH*H[3]+(d-i)*K*L[3]))/(d*(d-1)) if d>=2 else ka*z[3]
        W=(jcross+ka*y[3])/(2*al0**7)
        J=envelope(W,q3/al0**3,2*amax/d,q3/al0**3)
        u=cross3(d,ki,q3,z[3])
        u4=cross4(d,ki,ka,ey,z[1],y[3])
        fac=F(mi,m)/al0
        def mean(j):
            v=piG(j)
            return sqrt((v+(1-v)/j)*((goals-1)*F('.485')+clip(goals-1)))+F('.485')/2
        c=mean(d)
        pi=F('.0284')
        lim=c+2*pi
        if x and i:
            ch=F(BUDGET[goals][i-1],1000)
            if d==i:lim=min(lim,ch)
            else:lim=min(lim,(i*ch+(d-i)*(mean(d-i)+2*pi))/d)
        c=min(c,lim)
        assert ki>8*q3/al0**2
        a=(1,int(mi*al0),e4,sqrt(d2),ki/al0,q3/al0**3,pi*fac,(clip(goals-1)+clip(goals))/2*fac,u4/al0**5,J)
        return a,c*fac,u/al0**4,lim*fac
    w={(0,0):F(1)}
    ratio={}
    @cache
    def drop(d,i,t):
        if t<=0:return F(1)
        return max(ratio[d,i,x]*drop(d-1,i-x,t-1) for x in (0,1) if (d,i,x) in ratio)
    for dd in range(1,l+1):
        for ii in range(max(0,dd-lo),min(h,dd)+1):
            d=dd-1
            wins=[]
            for x in (0,1):
                i=ii-x
                if (d,i) not in w:continue
                old=w[d,i]
                v=1+single
                if d:
                    u=[old*drop(d,i,min(d-j,3)) for j in range(d+1)]
                    amax=F(a_limit(d,old,u[-2]/old-1),P)
                    v=single+step(u,d,eps,*data(d,i,x,amax))[0]
                if dd<l or l<17:
                    assert v<P
                    ratio[dd,ii,x]=F(P,P-v)
                wins.append(F(old*(P-v)//1,P))
            w[dd,ii]=max(wins)
    return w[l,h],drop(l,h,1) if l==16 else None

def check(l,lo):
    from Progress20 import up
    w,r=red(l,lo)
    print(l,lo,int(w*P),up(w*r) if r else 0,flush=True)
    return w,r

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    from concurrent.futures import ProcessPoolExecutor
    args=[(l,i) for i in range(18) for l in (17,16) if l>=i]
    with ProcessPoolExecutor(1) as pool:
        results=list(pool.map(check,*zip(*args)))
    assert min(w for w,r in results if r is None)>=F(1201102,P)
    assert min(w for w,r in results if r is not None)>=F(47351042,P)
    from Blend19 import two_blue
    two_blue()
