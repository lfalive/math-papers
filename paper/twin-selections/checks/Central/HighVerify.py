"""Check all block indices and directly recount each band's minimum on CPU.
The summary is reproducible from HighRows.py. Pass the JSON file as argv[1].
"""
import math, sys, json
from pathlib import Path
import numpy as np
W=1<<26
def check(b,*msg):
    if not b:raise ValueError(msg)
def trial(size):
    ok=bytearray([1])*(size+1)
    ok[:2]=b'\0\0'
    for p in range(2,math.isqrt(size)+1):
        if ok[p]:ok[p*p::p]=bytes((size-p*p)//p+1)
    return np.frombuffer(ok,np.uint8)
def interval(lo,length,primes):
    """Odd arguments lo, lo+2, ... < lo+length. Mark multiples from p*p."""
    check(lo%2==1 and length%2==0)
    hi=lo+length
    a=np.ones(length//2,dtype=np.uint8)
    if lo==1:a[0]=0
    for p in primes:
        if p*p>=hi:break
        start=max(p,(lo+p-1)//p)
        a[((start|1)*p-lo)//2::p]=0
    return a

def inspect(raw):
    it=raw['blocks']
    check(raw['length']==W and raw['modulus']==469762049 and it)
    q=469762049
    check(all(q%j for j in range(2,math.isqrt(q)+1)))
    check(pow(3,(q-1)//2,q)==q-1 and pow(3,q-1,q)==1)
    bound=(it[-1][0]+1)*W
    base=trial(math.isqrt(bound))
    pr=np.flatnonzero(base)[1:].tolist()
    a=interval(1,2*W,pr)
    low=[int(a[:W//2].sum()),int(a[W//2:].sum())]
    check(low==raw['small_primes'] and sum(low)<q)
    print('prime counts',low,'upper bound',bound,flush=True)
    bands={}
    for i,(t,val,w,count) in enumerate(it):
        check(t==it[0][0]+i and t*W<w<=(t+1)*W and w%2==0 and 0<=val<=sum(low) and 0<count<=W//2,t)
        # Blocks include their upper endpoint. For a dyadic band use both
        # boundary blocks, giving a rigorous lower bound even if the smallest
        # inspected entry sits just outside the band.
        for k in set(((t*W+2).bit_length()-1,((t+1)*W).bit_length()-1)):
            bands[k]=min(bands.get(k,(sum(low)+1,)),(val,w,t,count))
    info=[]
    for k,(val,w,t,count) in sorted(bands.items()):
        if it[0][0]*W+2>2**k or bound<2**(k+1):continue
        x=interval(w-2*W+1,2*W,pr)
        check(int((a*x[::-1]).sum())==val,k,w,val)
        check(int(interval(t*W+1,W,pr).sum())==count,k,w,count)
        m=k-1
        req=3*m**3+m**2+4*m+k*(2*m+1)+1
        check(val>=req,k,val,req)
        info.append([k,val,w,req,val*val>=2**k,2**k<=w<2**(k+1)])
        print(*info[-1],flush=True)
    return info
if __name__=='__main__':
    inspect(json.loads(Path(sys.argv[1]).read_text(encoding='utf8')))
