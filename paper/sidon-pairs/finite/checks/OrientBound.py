"""Upper red band, exact certification. Read Orient19.md before running.
Only external (unverified by Lean) integer and rational computations."""
from pathlib import Path
import sys,numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent))
from Palette import extend
from Progress20 import F,step,P,root,up

def sq(x):
    return F(root(up(x)*P),P)
def initial(count=18,trace=False):
    assert 15<=count<=18
    def params(br):
        R=F('32.81')/4
        K=(R**2+F(10406 if br else 10524,16))/R
        def xx(l):
            return (l-1)*(F('.135')*l+F('.189' if br else '.130'))
        par=(1,4222,F('19.71')*3/8,F('24.51')*3/8,K,R,0,
             (xx(count)+xx(count-1))/2,F(3708 if br else 3736)*9/64,F(4089,16))
        cap=(count-2)*(count-1)*F('.135')+(count-1)*F('.623' if br else '.59')
        return par,cap
    cases=[params(False),params(True)]
    table=[F(1)]
    for d in range(count):
        def cost_in_case(par,cap):
            bound=sq((F('.378')+F('.622')/d)*cap)+F('.485')/2
            return step(table,d,2000,par,bound)[0]
        cost=max(cost_in_case(*params) for params in cases) if d else 1
        table.append(F(table[-1]*(P-cost)//1,P))
        if trace:print(d+1,cost,table[-1]*P)
        assert table[-1]>0
    return table

def check(path):
    n=1<<19
    a=np.load(path/'row19.npy')
    g=np.load(path/'gram19.npy')
    b=np.load(path/'orient19.npy')
    dd=np.load(path/'orientdiff19.npy')
    inds=np.arange(n//2,n);inds=inds[inds%3!=0]
    assert g.shape==(len(inds),4) and np.array_equal(a[inds-n//2,0],g[:,0])
    g=g[inds>=3*n//4];inds=inds[inds>=3*n//4]
    assert len(inds)==87381 and b.shape==(87381,5) and dd.shape==(87381,2)
    assert (F('.068')-32*F(31,10**7))**4>=F('19.71')/10**6
    assert (F('.081')-32*F(44,10**7))**4>=2*F('19.71')/10**6
    assert 3*F('.068')**2*F('3.1')*1870/512<=F('.16')
    assert 3*F('.081')**2*F('4.4')<=F('.09')
    assert (F(4089,6))**3>=(F(10**6,2111)*F('24.51')**2/16)**2
    assert F(270,8)>F('32.81')
    for idx,(vals,ga,xyz,uv) in enumerate(zip(a[inds-n//2],g,b,dd)):
        m,E,G,D3,_=map(int,vals)
        m1,be,gam,_=map(int,ga)
        M,wt,_,t,u=map(int,xyz)
        z,off=map(int,uv)
        assert 4222<=2*M==m==m1<20000
        assert 800*10**6*E<=1971*3*m**4
        assert 10**16*D3<=957**2*m**6
        assert 8*10**16*z<=2451**2*m**6
        assert 100*10**6*wt<=3265*512*(2*n)*M**3
        assert 100*10**6*max(t,2*u)<=3971*(2*n)*M**3
        assert gam<=378000 and 4222*be<=485000*m
        br=off>130*m*m
        assert off<=189*m*m
        assert 17*4222*be*m+16*off*1000 <=17*(623000 if br else 590000)*m*m
        # Uniform upper bounds on the variance of the three-row cost
        # and the second moment of the four-row cost for THIS incoming row.
        K=max(F(270),F(10**6,M))
        g0=F(2*10**6*G,m*m)
        R,T,D,E=map(F,['32.81','39.8','24.51','19.71'])
        U=10406 if br else 10524
        H=3708 if br else 3736
        assert K*E>=g0*T
        y=(16*(U+R**2)-6*K*R)/10
        assert y>=0 and y**3 >= (K*g0*D)**2
        x=(H-(2*K*E+7*g0*T)/27)*3/(2*D)
        assert x>=0 and x*x>=K*T
    print('PASS',len(inds),'rows')

def test():
    floors={(15,0,4):10799620,(16,0,3):4062742,(16,1,2):18382246,
            (17,1,1):8512534,(17,2,0):23113528}
    floors[(17,0,2)]=270000
    # Two old A rows, one old A or C, and the new C row.
    da,dc,mixed=map(F,('9.57','11.271','10.5'))
    assert (3*mixed**2-2*da*dc)**3>=da**2*dc**4
    for a,threshold in zip(range(15,19),[206326284,106045731,35226821,27226]):
        w=initial(a)
        assert w[-1]*P>=threshold
        base=w[-1],w[-2]
        print('base',a,int(w[-1]*P))
        for (aa,b,c),bound in floors.items():
            if a!=aa:continue
            types=(a,b,c)
            win=base[0]
            done=[a,0,0]
            for i in [2]*c+[1]*b:
                if types==(17,0,2):
                    bill=extend(types,tuple(done),i,win,base,quad_D=mixed,resolution=64)
                else:
                    bill=extend(types,tuple(done),i,win,base)
                win=F(win*(1-F(bill,10**6*P))*P//1,P)
                assert win>0
                done[i]+=1
            print(types,int(win*P))
            assert int(win*P)>=bound
    assert 36*35<4222
    print('PASS 18 plus one opposite nonzero target')

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    check(Path(sys.argv[1]))
    test()
