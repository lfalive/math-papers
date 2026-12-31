"""Exact dual check for ten targets of one nonzero residue in band 16.

The input table for the untrimmed prime rows is an external calculation.
This checker reconstructs the rational moment bounds and the entire
semidefinite system. It needs only the Python standard library and the
published SmallIncidence and Flag companion files.
"""
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'SmallIncidence'))
from Residues import Q,root,build,inputs,ROWS
from Check import check
from Verify import cases, size, profiles
from math import comb

# Millionth units for convolution values, 1/1000 for the two-row ranking.
M=714
BUDGET=(1972,1944,1930,1916,1907,1899,1893,1888,1881)
E=Q('78.285')
D=Q('97.122')
G=Q('321.532')
T=Q('161.1')
B1=155
B2=85
A2=21
V2=2278
V1=742


def bounds():
    assert tuple(map(Q,ROWS[16][1:5]))==(M,E,D,T) and Q(ROWS[16][6])==G
    data=inputs(16,(10,0,0))[:]
    alpha=Q(M-18,M)
    K=Q(10**6,M)
    data[8:-2]=[Q(c,1000)/alpha**2 for c in BUDGET]
    data[0]=data[-3]
    R=Q(B2+A2)
    data[1]=data[-2]=R/alpha**3
    # Three rows, one fixed. Condition separately on doubled and single roles.
    first=B1*R+(V1+root(V1*(4*B1*R+V1)))/2
    second=B2*R+V2
    data[4]=(first+2*second)/(3*alpha**5)
    # Three rows, two fixed. Nonzero shifts.
    def shift(b,v):
        return b*G+K*root(M*v*G/10**6)
    data[5]=(K*R/4+(shift(B1,V1)+2*shift(B2,V2))/4+K*R/24)/alpha**4
    # Four rows, three fixed. Only the one-sign-change case uses R.
    changed=B1*R+root(M*V1*root(R*K**3*D**2/10**12))
    data[7]=((2*K*E+7*G*T)/36+3*changed/4)/alpha**5
    return data


def verify():
    s=build(16,10,bounds())
    assert (s.size,len(s.equalities),len(s.inequalities),len(s.blocks))==(572,64,224,170)
    cert=json.loads((HERE/'Witness16.json').read_text('ascii'))
    assert len(cert)==1515 and all(type(v) is int for v in cert)
    v=check(s,cert)
    print("dual floor in billionths",v*10**9//1)
    assert v>=Q(3217136,10**9)
    assert v*Q(M-380,M)>=Q(1504934,10**9)
    print("with one opposite row",v*Q(M-380,M)*10**9//1)
    assert 3217136*(M-380)//M==1504934
    assert set(profiles(10))-set(cases(16,10))=={(10,0,0)}
    more=set(cases(16,11))|{(10,1,0)}
    assert len(more)==37 and len(list(profiles(11)))==42
    fraction=sum(size(16,p) for p in more)*10**10//comb(32768,11)
    assert fraction==9961446416
    print("coverage at eleven",fraction,"units of 1e-10")


if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    verify()
