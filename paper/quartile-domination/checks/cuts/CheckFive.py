"""q=4, m=5. The restriction concerns only pairs of degree-three vertices."""
from CheckSmall import masks, sym, verify, it, Path, json
from CheckFour import forget

def sparse(rt,nn):
    for i,j in it.combinations(range(len(rt)),2):
        common=(rt[i]&rt[j]).bit_count()+sum(z for mask,z in enumerate(nn) if mask>>i&1 and mask>>j&1)
        if common+((rt[i]>>j)&1)>1:return False
    return True

def extend(rt,nn):
    for k,size in enumerate(nn):
        if not size or k.bit_count()>3:continue
        free=list(nn);free[k]-=1
        newrt=tuple(r+((k>>i&1)*len(nn)) for i,r in enumerate(rt))+(k,)
        # Enumerate edges to nonempty groups other than the zero mask.
        for cols in it.product(*(range(x+1) for x in free[1:])):
            missing=3-k.bit_count()-sum(cols)
            if not 0<=missing<=free[0]:continue
            links=(missing,)+cols
            out=tuple(x-y for x,y in zip(free,links))+links
            if sparse(newrt,out):yield newrt,out

def configs():
    four=set()
    five=set()
    for rt,nn in masks(40,(3,)*4):
        if (rt,nn) in four or not sparse(rt,nn):continue
        four.update(sym(rt,nn,(3,)*4))
        for key in extend(rt,nn):
            if key in five:continue
            five.update(sym(*key,(3,)*5))
            yield key

def verify_file(name):
    good=set()
    count=total=0
    margin=100
    def integral(x):
        return type(x)==int or (type(x)==list and all(map(integral,x)))
    for line in Path(__file__).with_name(name).read_text().splitlines():
        row=json.loads(line)
        assert integral(row)
        n,rt,nn,obj=row
        ds=(3,)*len(rt)
        assert n==40 and 3<=len(rt)<=5 and len(nn)==(1<<len(rt)) and sum(nn)==40-len(rt)
        assert min(nn)>=0 and min(rt)>=0 and max(rt)<len(nn)
        for j,d in enumerate(ds):
            assert not (rt[j]>>j)&1
            assert d==rt[j].bit_count()+sum(z for i,z in enumerate(nn) if i>>j&1)
            assert all((rt[j]>>i)&1==(r>>j)&1 for i,r in enumerate(rt))
        v,gap=verify(40,0,5,4,ds,rt,nn,obj)
        total+=v;count+=1;margin=min(margin,gap)
        good.update(sym(rt,nn,ds))
        if count%25==0:print(count,'profiles checked',flush=True)
    print(name,count,'certificates',total,'types','margin',margin,flush=True)
    return good
def covered(rt,nn,good):
    if (rt,nn) in good:return True
    if len(rt)<=3:return False
    return any(covered(*forget(rt,nn,k),good) for k in range(len(rt)))

def check():
    good=verify_file('Five.jsonl')
    items=list(configs())
    missing=[(rt,nn) for rt,nn in items if not covered(rt,nn,good)]
    print(len(items),'profiles',len(missing),'uncovered')
    assert len(items)==295 and not missing
if __name__=='__main__':check()
