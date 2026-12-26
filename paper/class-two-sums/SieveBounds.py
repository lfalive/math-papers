"""Compare the discriminant-independent 64-grid prices to the linear sieve.

Standard library only. No floating-point arithmetic. Reads pinned upstream
sources from a public repository and verifies the SHA-256 digests.
A positional directory can instead supply a local copy of the two inputs.
"""
from array import array
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import factorial
from base64 import b64decode
import json
import re
import sys
from urllib.request import urlopen

REV = '489e07855e437a55eb5760ed3e3204f866c2d5dd'
BASE = 'lean/Conjectures/Goldbach/AntoPseriesQnegThirtyfiveUniversalBinaryConjecture'
FILES = {
    'Prices': ('4b3ae0ffd0180960213cc04c178c2f1a96a8f8c3',
        '3d73880164b062aab274e3b0b8da6b48e89257561dd7a75df004a3382fce2401'),
    'Certificate': ('fc5a22483c8c7b19e7184842b7e23a3c06999edd',
        '7fe86e0c934941807d3405f206ee30c4d5a6cca5a0a4c5a285ef0b36e19605c0')
}

def load(name):
    blob, digest = FILES[name]
    if len(sys.argv) > 1:
        data = (Path(sys.argv[1]) / (name+'.lean')).read_bytes()
    else:
        repo = 'CGandGameEngineLearner/goldbach-proofs'
        raw = f'https://raw.githubusercontent.com/{repo}/{REV}/{BASE}/{name}.lean'
        api = f'https://api.github.com/repos/{repo}/git/blobs/{blob}'
        for url in (raw, api):
            try:
                with urlopen(url, timeout=30) as response:
                    data = response.read()
                if url == api:
                    data = b64decode(json.loads(data)['content'])
                if sha256(data).hexdigest() == digest:
                    break
            except (OSError, ValueError, KeyError):
                data = b''
        if not data:
            raise OSError('Cannot read ' + name + '.lean. Pass its local directory as argument.')
    if sha256(data).hexdigest()!=digest:
        raise ValueError('Unexpected source bytes: '+name)
    return data.decode('utf-8')

def gamma():
    # H_n - log n - 1/n < gamma < H_n - log n.
    n = 2**20
    a = 10**18
    h = sum(a//j for j in range(1,n+1))
    # log 2 = 2 atanh(1/3), with the geometric tail starting at degree 41.
    ell = sum(F(2,(2*j+1)*3**(2*j+1)) for j in range(20))
    lo = F(h,a) - 20*(ell + F(3,3**41)) - F(1,n)
    hi = F(h+n,a) - 20*ell
    assert 0 < lo < hi < 1
    def poly(t): return 2*sum(t**j/factorial(j) for j in range(20))
    return poly(lo), poly(hi) + F(4,factorial(20))

def sieve(data, n=200000):
    # A=s*f(s), B=s*F(s), in units 1/U. On each mesh interval the
    # derivative of A is B(s-1)/(s-1), and conversely for B.
    # Numerator monotone increasing, denominator positive increasing.
    assert n%100 == 0
    U=10**14
    lo,hi=gamma()
    a=b=0
    c=int(lo*U)
    d=int(hi*U)+1
    print('2 exp(gamma) brackets /',U,c,d)
    history=[array('q',[x])*(n+1) for x in (a,b,c,d)]
    al,au,bl,bu=history
    packed=[int(x,16) for x in re.findall('0x[0-9a-f]+',data)]
    assert len(packed)==18
    floors=[U,U]
    for i in range(966*n//100+1):
        if i>=n:
            j=(i-n)%(n+1)
            # Write next values only after both integrations have read
            # their old endpoints. Ring buffer stores one unit of delay.
            if i>n:
                jj=(j-1)%(n+1)
                a+=bl[jj]//i
                b+=(bu[j]+i-2)//(i-1)
                c+=al[jj]//i
                d+=(au[j]+i-2)//(i-1)
            idx=i%(n+1)
            al[idx],au[idx],bl[idx],bu[idx]=a,b,c,d
        if i%(n//100):continue
        r=i//(n//100)
        l,h=[(packed[t+r//128]>>(40*(r%128)))%(1<<40) for t in (0,9)]
        dl=a*n//(n+i)-(10**10-l)*(U//10**10)
        du=(10**10+h)*(U//10**10)-(d*n+n+i-1)//(n+i)
        assert dl>=0 and du>=0,(r,dl,du)
        if r>100:floors[0]=min(floors[0],dl)
        floors[1]=min(floors[1],du)
    print('967 lower and 967 upper prices verified. Margins /',U,*floors)

def endpoints(data):
    def rows(section):
        block=data.split('def '+section+' :',1)[1].split(':= [',1)[1].split(']',1)[0]
        return [[int(x.strip().replace('true','1').replace('false','0')) for x in row.split(',')]
                for row in re.findall('⟨([^⟩]+)⟩',block)]
    terms=rows('terms')
    aux=rows('auxiliary')
    masses=rows('masses')
    assert len(terms)==363 and len(aux)==23 and len(masses)==21
    l=u=0
    for code,positive,w,lo,hi in terms:
        digits=[]
        while code:
            code,digit=divmod(code,32)
            assert 1<=digit<=22
            digits.append(digit)
        assert sorted(digits)==digits and len(digits)<=5
        assert sum(5+2*((j-1)//2) for j in digits)<=28
        l+= w*lo if positive else -w*hi
        u+= w*hi if positive else -w*lo
    assert [r[0] for r in masses]==list(range(1,22))
    _,cells,g,b,j=map(sum,zip(*masses))
    v=sum(x*y for x,y in aux)
    gap=l*g-u*b-v*j
    assert cells==8985 and gap==103567564151770417849836311398249
    assert gap*1000>10**34*10
    print('363 terms, 8985 cells. Certified endpoint gap',gap,'/ 10^34')
    print('Uses upstream integral enclosures. Does not replay the integrals.')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    endpoints(load('Certificate'))
    sieve(load('Prices'))
