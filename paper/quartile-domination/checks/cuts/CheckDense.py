"""Exhaustive classification of the m=5, q=4 root patterns.
The released set of exceptions is an upper bound. It need not be realizable.
"""
from CheckSmall import masks,verify,Path,it,json
from CheckFive import sparse,covered
from functools import lru_cache
from concurrent.futures import ProcessPoolExecutor
import os
here=Path(__file__).resolve().parent

@lru_cache(None)
def permutations(k):
    ans=[]
    for p in it.permutations(range(k)):
        transform=tuple(sum(((i>>j)&1)<<h for h,j in enumerate(p)) for i in range(1<<k))
        inv=tuple(map(transform.index,range(1<<k)))
        ans.append((p,transform,inv))
    return ans
def symm(rt,nn):
    for p,tr,inv in permutations(len(rt)):
        yield tuple(tr[rt[j]] for j in p),tuple(nn[i] for i in inv)

def extend(rt,nn):
    # Label one more of the vertices of degree three.
    for idx,v in enumerate(nn):
        if v==0 or idx.bit_count()>3:continue
        avail=list(nn);avail[idx]-=1
        adj=tuple(a+len(nn)*((idx>>j)&1) for j,a in enumerate(rt))+(idx,)
        for vals in it.product(*(range(min(3,x)+1) for x in avail[1:])):
            h=3-idx.bit_count()-sum(vals)
            if not 0<=h<=avail[0]:continue
            row=(h,)+vals
            yield adj,tuple(n-x for n,x in zip(avail,row))+row

def represent(gen):
    done=set()
    for x in gen:
        if x not in done:
            yield x
            done.update(symm(*x))

def all_reps():
    three=list(represent(masks(40,(3,3,3))))
    four=list(represent(y for x in three for y in extend(*x)))
    return represent(y for x in four for y in extend(*x))

def profile(rec):
    _,rt,nn,_=rec
    return tuple(rt),tuple(nn)
def integer_tree(v):
    return type(v)==int or (type(v)==list and all(map(integer_tree,v)))
def check_one(rec):
    assert integer_tree(rec)
    n,rt,nn,obj=rec
    k=len(rt)
    assert n==40 and k in (3,4,5)
    assert len(nn)==2**k and min(nn)>=0 and sum(nn)==40-k
    assert 0<=min(rt)<=max(rt)<len(nn)
    for j,t in enumerate(rt):
        assert not t>>j&1
        assert t.bit_count()+sum(z for i,z in enumerate(nn) if i>>j&1)==3
        assert all((t>>i)&1==(r>>j)&1 for i,r in enumerate(rt))
    return verify(n,0,5,4,(3,)*k,rt,nn,obj)
def classify(arr):
    good=set()
    for rec in arr:good.update(symm(*profile(rec)))
    rest=[];total=0
    for rt,nn in all_reps():
        total+=1
        if not covered(rt,nn,good):
            assert not sparse(rt,nn)
            rest.append((rt,nn))
    return total,rest
def read(name):return [json.loads(x) for x in (here/name).read_text().splitlines()]
def main():
    # Five.jsonl is checked by CheckFive.py in the standard verification run.
    base=read('Five.jsonl')
    rows=read('Dense.jsonl')
    total,rest=classify(base+rows)
    listed=read('Remaining5.jsonl')
    assert [(tuple(rt),tuple(nn)) for rt,nn in listed]==rest
    print('all m=5 profiles',total,'left',len(rest),flush=True)
    with ProcessPoolExecutor(max_workers=min(5,os.cpu_count() or 1,int(os.environ.get("CUT_WORKERS","2")))) as ex:
        results=[]
        for i,row in enumerate(ex.map(check_one,rows)):
            results.append(row)
            if (i+1)%100==0:print(i+1,'additional certificates checked',flush=True)
    print('additional',len(rows),'types',sum(t for t,_ in results),
          'margin',min(v for _,v in results),flush=True)
if __name__=='__main__':main()
