"""Band 19. Exact inward and outward rounding for the reserved prime 3."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from Palette import P,F,step,params,sqrt,offdiag,div
from math import comb

m=4222
def red():
    # Same costs as the initial group except for one extra target
    # and six forbidden oriented endpoints in each row.
    data=list(params(19,17))
    data[6]=F('.1463')
    beta,gamma=F('.485'),F('.378')
    w=[F(1)]
    for d in range(16):
        cap=None
        if d:
            norm=gamma+(1-gamma)/d
            cap=sqrt(norm*(16*beta+offdiag(19,16)))+beta/2
        cost,_=step(w,d,30000,data,cap)
        w.append(F(w[-1]*(P-cost-div(6*P,m))//1,P))
    assert min(w)>0
    return w[-1]

def arithmetic():
    g=red()
    assert g==F(4924090,10**9)
    tail=F(2,16**4*4)*(1+15*m*F('0.0000182'))**8
    assert tail<F('.003518')<g
    intra=32+64+96
    assert intra==192
    cross=(8+16+8)*comb(16,2)
    z=F('.4')
    assert cross==3840
    assert intra+128+4+cross*F(9,16)<=(1-z)*m
    bound=4*(32/(z*m)+F('.02638')/z**2)+(43+4*32)/(z*m)
    assert bound<F('.837')
    # Probability relative to the product measure with the special row fixed.
    value=(g-tail)*z**2*(1-bound)
    assert value>F('.00003679')
    print('red',float(g),'tail',float(tail),'blue',float(bound),'fraction',float(value))

def density():
    N=1<<19
    a=bytearray([1])*(2*N)
    a[:2]=bytes(2)
    for p in range(2,1<<10):
        if a[p]:a[p*p::p]=bytes((2*N-1-p*p)//p+1)
    for s in (1,2):
        nums=[x for x in range(N,2*N,2) if x%3==s]
        # Remove the one possible double of q at the upper endpoint.
        safe=sum(a[t-3] for t in nums if 2*(t-3)>=2*N)
        rate=1-F(comb(len(nums)-safe,17),comb(len(nums),17))
        print('class',s,'size',len(nums),'safe',safe,'share',float(rate))
        assert rate>F('.9856')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    arithmetic()
    density()
