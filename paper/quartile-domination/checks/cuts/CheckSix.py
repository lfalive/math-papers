"""Check the last cases for q=4, m=5 by trying an additional vertex of degree 4."""
from CheckDense import read,profile,symm,integer_tree,verify,os,ProcessPoolExecutor
from CheckFour import extend as further
from collections import defaultdict

def check_one(item):
    r,g,obj=item
    assert integer_tree(item)
    return verify(40,0,5,4,(3,3,3,3,3,4),r,g,obj)

def detached(rt,nn):
    # Nonempty subset of roots with no edges to the other vertices.
    return any(not any(a&mask and x for a,x in enumerate(nn)) and
               all(not (t&~mask) for i,t in enumerate(rt) if mask>>i&1)
               for mask in range(1,32))

def classify(six):
    pending={(tuple(x),tuple(y)) for x,y in read('Remaining5.jsonl')}
    closed={key for key in pending if detached(*key)}
    pending-=closed
    minimal=35
    tally=0
    work=[]
    for rt,nn,rows in six:
        assert len(rt)==5 and len(nn)==32 and integer_tree(rt) and integer_tree(nn)
        assert 0<=min(rt) and max(rt)<32 and min(nn)>=0
        keys=set(symm(tuple(rt),tuple(nn)))&pending
        assert len(keys)==1
        ext=set(further(tuple(rt),tuple(nn)))
        hit=set()
        for row in rows:
            x,y,obj=row
            k=(tuple(x),tuple(y))
            assert k in ext and k not in hit
            hit.add(k)
            work.append(row)
        # If all five degree-4 vertices must be in groups with missing
        # extensions, those groups must have at least five vertices total.
        possible={r[-1] for r,h in ext-hit}
        seats=sum(nn[k] for k in possible)
        if seats<5:pending-=keys
        minimal=min(minimal,35-seats)
        tally+=len(ext)
    print('isolated root components',len(closed),'extensions',tally,'minimum positions handled',
          minimal,'remaining',len(pending),flush=True)
    return pending,work
def main():
    pending,work=classify(read('Six.jsonl'))
    assert not pending
    with ProcessPoolExecutor(max_workers=min(6,os.cpu_count() or 1,int(os.environ.get("CUT_WORKERS","2")))) as ex:
        results=[]
        for i,row in enumerate(ex.map(check_one,work)):
            results.append(row)
            if (i+1)%100==0:print(i+1,'six-root certificates checked',flush=True)
    print('six-root certificates',len(work),'types',sum(t for t,_ in results),
          'margin',min(v for _,v in results),flush=True)
if __name__=='__main__':main()
