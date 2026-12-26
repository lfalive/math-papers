"""Integer verification for three-root sampling at quartiles 14 and 15."""
from functools import lru_cache
from itertools import product
from math import comb, lcm, prod
import json
from Verify16 import K, HERE, SCALE, rows, polynomial, multiply
from VerifyFewRoots import fixed, single

if not __debug__:
    raise RuntimeError("Run without -O")


def sizes(n, r, e, g):
    a,b,c = r
    u,v,w = e
    x,y,z,o = g
    groups = [0, a-u-v-x-y-o, b-u-w-x-z-o, x, c-v-w-y-z-o, y, z, o]
    groups[0] = n-3-sum(groups)
    return groups


def required(n):
    for r in ([(3,3,4)] if n!=147 else [(3,3,4),(2,3,4)]):
        for e in product(range(2),repeat=3):
            for g in product(range(4),repeat=4):
                if min(sizes(n,r,e,g)) < 0:
                    continue
                if r[0]==r[1] and (e[1],g[1])>(e[2],g[2]):
                    continue
                if n in (103,619) and (e,g)==((1,0,0),(2,0,0,0)):
                    continue
                yield r,e,g
    if n==103:
        for w in (0,1):
            for z in range(5-w):
                if (w,z)!=(1,3):
                    yield (3,4,4),(0,0,w),(0,0,z,0)
        for v,w in product((0,1),repeat=2):
            for y in range(v,3):
                for z in range(w,4):
                    if v+w+y+z<=5:
                        yield (3,4,5),(0,v,w),(0,y,z,0)


def verify(I,B):
    @lru_cache(None)
    def weighted(s,h,d,self_flag,state,k):
        # Numerator of a row fee over the choices in the largest group.
        q = polynomial(s,h,d,self_flag)
        return sum(t*B[state][min(j+k,K)] for j,t in enumerate(q))

    def check(p,n,m):
        r,e,g = (tuple(p[j]) for j in ('r','e','g'))
        ss = sizes(n,r,e,g)
        assert sum(ss)==n-3 and min(ss)>=0 and ss[0]>=87
        u,v,w=e
        fixed_twins = []
        if r==(3,4,4):
            fixed_twins = [(0,1)]
        elif r==(3,4,5):
            fixed_twins = [(0,1+4*v),(1,2+4*w)]
        elif n==147 and r==(3,3,4) and (e,g)==((1,0,0),(2,0,0,0)):
            fixed_twins = [(0,3)]
        plans = p['plans']
        W = sum(row[-1] for row in plans)
        assert W > 0
        price = p['prices']
        assert len(price)==52 and min(price)>=0 and price[-1]==0
        cap = [m]*len(price)
        # A 2 in the input stands for a cubic root with one low neighbour.
        for d in r:
            cap[max(3,d)-3]-=1
        multiplicity = ss.copy()
        for j,i in fixed_twins:
            cap[r[j]-3]-=1
            multiplicity[i]-=1
        assert min(cap)>=0 and min(multiplicity)>=0
        baseline = sum(t*h for t,h in zip(cap,price))
        parameters = []
        den = 1
        bill = 0
        for a,b,c,*hh,wt in plans:
            assert len(hh)==8 and {a,b,c}<={0,1} and wt>0
            assert all(0<=h<=s for s,h in zip(ss,hh))
            count = prod(comb(s,h) for s,h in zip(ss,hh))
            den = lcm(den,count)
            direct = (0,a,b,a+b,c,a+c,b+c,a+b+c)
            hit = (int(r[0]==2)+u*b+v*c+hh[1]+hh[3]+hh[5]+hh[7],
                   u*a+w*c+hh[2]+hh[3]+hh[6]+hh[7],
                   v*a+w*b+hh[4]+hh[5]+hh[6]+hh[7])
            bits = (a,b,c)
            cost = (SCALE-I)*(sum(bits)+sum(hh))+sum(B[x][k] for x,k in zip(bits,hit))
            for j,i in fixed_twins:
                k = hit[j]+bits[j]
                assert ss[i]>0 and k>=int(hh[i]>0)
                fee = (ss[i]-hh[i])*B[0][k]
                if hh[i]:
                    fee += hh[i]*B[1][k-1]
                cost += (fee+ss[i]-1)//ss[i]
            bill += cost*wt
            parameters.append((hh,direct,wt,count))
        baseline += (bill+W-1)//W

        ns = [i for i in range(1,8) if ss[i]]
        tested = 0
        for i,number in enumerate(multiplicity):
            if not number:
                continue
            spaces = [range(ss[j]+1-int(i==j)) for j in ns]
            maximum = None
            for t in product(*spaces):
                d1 = sum(t)+i.bit_count()
                dn = max(0,3-d1)
                de = 54-d1
                upper = {}
                for hh,direct,wt,count in parameters:
                    factor = wt*(den//count)
                    for state in (0,1):
                        poly = (1,)
                        for j,hits in zip(ns,t):
                            q = polynomial(ss[j],hh[j],hits,state if i==j else -1)
                            poly = multiply(poly,q)
                        for k,num in enumerate(poly):
                            if num:
                                key = (hh[0], state if i==0 else -1, state, k+direct[i])
                                upper[key] = upper.get(key,0)+num*factor
                coeff = [(num,key) for key,num in upper.items()]
                for d0 in range(dn,de+1):
                    score = sum(z*weighted(ss[0],h,d0,self_flag,state,k)
                                for z,(h,self_flag,state,k) in coeff)
                    paid = (score + den*W-1)//(den*W) - price[d0+d1-3]
                    if maximum is None or paid>maximum:
                        maximum = paid
                    tested += 1
            assert maximum is not None
            baseline += number*maximum
        return baseline,tested

    assert fixed(I,B,618,14,194) < 195
    assert fixed(I,B,145,3,43) < 44
    plans = [[(0,int(y>0),42,1)] for y in range(3)] + [[(0,2,41,1),(1,0,43,1)]]
    value = max(single(I,B,146,3,3,y,z) for y,z in enumerate(plans))
    print("N=146 single-root maximum",float(value),flush=True)
    assert value < 44
    table = json.loads((HERE / "ThreeRoots.json").read_text(encoding="ascii"))
    assert len(table) == 527
    for n,m,target in [(103,2,30),(147,3,44),(152,3,45),(619,14,195)]:
        cases = [p for p in table if p["n"]==n]
        expected = set(required(n))
        got = {tuple(tuple(p[key]) for key in ("r","e","g")) for p in cases}
        assert len(cases)==len(got) and got==expected, (len(got),expected-got,got-expected)
        checked = 0
        maximum = 0
        for p in cases:
            cost,count = check(p,n,m)
            maximum = max(maximum,cost)
            checked += count
            assert cost < target*SCALE, (p["r"],p["e"],p["g"],cost)
        assert (checked,maximum)=={
            103:(1076244,299987720235), 147:(883107,439996066834),
            152:(532369,449724538757), 619:(530481,1949777809218)
        }[n]
        print("N",n,"cases",len(cases),"profiles",checked,
              "maximum",maximum,"/",SCALE,"<",target,flush=True)


if __name__ == "__main__":
    verify(*rows())
