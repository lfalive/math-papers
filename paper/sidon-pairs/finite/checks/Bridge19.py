"""Band 19. Mix two score ranges on the same set of target sums.
Only the inequalities use this file. Outer19 checks the incidence input.
"""
from Pad19 import F,piG,clip,step,P,sqrt,E,K,m,R,T
from Blend19 import blend,cbrtfrac,cross3,cross4
from functools import cache

COST=[
    [2602,2570,2551,2540,2532,2524,2518,2513,2510,2507,2504,2501,2499,2497,2495,2493],
    [2648,2629,2608,2593,2580,2571,2566,2562,2558,2555,2551,2548,2545,2543,2540,2537],
    [2699,2688,2664,2649,2644,2636,2628,2621,2616,2610,2606,2602,2597,2593,2590,2588]]

def model(l,lo,eps=6000,trace=False,low_cap=31):
    assert l in (16,17) and 1<=lo<=3
    h=l-lo
    cost=[v-100*(17-l) for v in COST[lo-1]]
    # h high rows and l-h lower rows. The full set of target sums is protected at every stage.
    mh,eh,dh=(4510,F('9.431'),F(129))
    assert 0<=low_cap<=31
    q=F(low_cap,64)
    sel=lambda z:blend(*z,q)
    low=[sel(z) for z in [('7.58','9.401'),(85,'127.04'),('14.39','15.33'),(50,'69.12')]]
    high=[E,F('127.04'),R,F('69.12')]
    al,ah=F(m-2*(l-1),m),F(mh-2*(l-1),mh)
    kh=F(10**6,mh)
    tt=F(mh-2*(h-1),mh-2*(l-1))
    H=high+[eh*tt**4,dh*tt**6]
    L=low+[low[0]/al**4,low[1]/al**6]
    def data(d,i,x):
        # d old, i among them high, incoming type x=0 or 1
        y=H if x else L
        z=[blend(v,w,F(i,d)) for v,w in zip(L,H)]
        big=i==d and x
        al0=ah if big else al
        ka=blend(K,kh,F(i,d))
        ki=kh if x else K
        mi=mh if big else m
        e4=(3*z[4]+y[4])/4
        d2=(2*z[5]+y[5])/3
        ey=(3*z[0]+y[0])/4
        q3=(2*z[2]+y[2])/3
        # conditional on one old coordinate, average over ordered old pairs.
        jcross=(d*d*ka*z[3] - (i*kh*H[3]+(d-i)*K*L[3]))/(d*(d-1)) if d>=2 else ka*z[3]
        J=6*cbrtfrac(((jcross+ka*y[3])/32)**2)
        u=(6*ki*q3+10*cbrtfrac((ki*F('44.151'))**2*z[3]))/16-q3*q3
        u=min(u,cross3(d,ki,q3,z[3]))
        u4=cross4(d,ki,ka,ey,z[1],y[3])
        fac=F(mi,m)/al0
        def mean(j):
            v=piG(j)
            return sqrt((v+(1-v)/j)*((l-1)*F('.485')+clip(l-1)))+F('.485')/2
        c=mean(d)
        pi=F('.026') if big else F('.0284')
        lim=c+2*pi
        if x and i:
            ch=F(cost[i-1],1000)
            if d==i:lim=min(lim,ch)
            else:lim=min(lim,(i*ch+(d-i)*(mean(d-i)+2*pi))/d)
        c=min(c,lim)
        a=(1,int(mi*al0),e4,sqrt(d2),ki/al0,q3/al0**3,pi*fac,(clip(l-1)+clip(l))/2*fac,u4/al0**5,J/al0**5)
        return a,c*fac,u/al0**4,lim*fac
    w={(0,0):F(1)}
    ratio={}
    @cache
    def drop(d,i,t):
        if t<=0:return F(1)
        return max(ratio[d,i,x]*drop(d-1,i-x,t-1) for x in [0,1] if (d,i,x) in ratio)
    for dd in range(1,l+1):
        for ii in range(max(0,dd-(l-h)),min(h,dd)+1):
            d=dd-1
            wins=[]
            for x in [0,1]:
                i=ii-x
                if (d,i) not in w:continue
                old=w[d,i]
                v=1
                if d:
                    u=[old*drop(d,i,min(d-j,3)) for j in range(d+1)]
                    v=step(u,d,eps,*data(d,i,x))[0]
                if trace and dd>=l-2:print('trial',dd,ii,x,float(old),v,flush=True)
                if dd<l or l<17:
                    assert v<P
                    ratio[dd,ii,x]=F(P,P-v)
                wins.append(F(old*(P-v)//1,P))
            w[dd,ii]=max(wins)
    return w[l,h],drop(l,h,1) if l<17 else None

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for lo,b in enumerate([616557,172153],1):
        a,_=model(17,lo)
        print('17 rows with',lo,'lower scores',int(a*P))
        assert a>=F(b,P)

    a,_=model(17,3,low_cap=24)
    print('17 rows with 14 high scores and three scores <= 3/8',int(a*P))
    assert a>=F(72671,P)
