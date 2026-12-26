"""Integer verification for m=4, q=4. Uses CheckSmall.py."""
from CheckSmall import *

def forget(rt,nn,k):
    # forget the k-th root, merge its two sets of groups
    def erase(x):return (x%(1<<k))+((x>>(k+1))<<k)
    sizes=[0]*(len(nn)//2)
    for i,z in enumerate(nn):sizes[erase(i)]+=z
    sizes[erase(rt[k])]+=1
    return tuple(erase(x) for i,x in enumerate(rt) if k!=i),tuple(sizes)

def extend(rt,nn):
    # choose an arbitrary additional root of degree 4
    for k in range(len(nn)):
        if not nn[k]:continue
        free=list(nn);free[k]-=1
        newrt=tuple(r+((k>>i&1)*len(nn)) for i,r in enumerate(rt))+(k,)
        for links in it.product(*(range(x+1) for x in free)):
            if sum(links)+k.bit_count()==4:
                yield newrt,tuple(v-x for v,x in zip(free,links))+links

def verify_file(name):
    bysize={3:set(),4:set(),5:set()}
    count=total=0
    margin=100
    for line in Path(__file__).with_name(name).read_text().splitlines():
        n,rt,nn,obj=json.loads(line);rt=tuple(rt);nn=tuple(nn)
        ds=(3,)*len(rt) if len(rt)<=4 else (3,3,3,3,4)
        assert n==32 and len(nn)==(1<<len(rt)) and sum(nn)==32-len(rt)
        assert min(nn)>=0
        for j,d in enumerate(ds):
            assert (rt[j]>>j)&1==0
            assert d==rt[j].bit_count()+sum(z for i,z in enumerate(nn) if i>>j&1)
            assert all((rt[j]>>i)&1==(r>>j)&1 for i,r in enumerate(rt))
        v,gap=verify(32,0,4,4,ds,rt,nn,obj)
        total+=v;count+=1; margin=min(margin,gap)
        bysize[len(ds)].update(sym(rt,nn,ds))
    print(name,count,'certificates',total,'types','margin',margin,flush=True)
    return bysize

def main():
    base=verify_file('Roots4.jsonl')
    plus=verify_file('Plus4.jsonl')
    count=[0,0,0]
    for rt,nn in masks(32,(3,3,3,3)):
        if any(forget(rt,nn,k) in base[3] for k in range(4)):
            count[0]+=1
        elif (rt,nn) in base[4]:
            count[1]+=1
        else:
            ext=set(extend(rt,nn))
            assert ext and ext<=plus[5],(rt,nn)
            count[2]+=1
    print('all labeled root configurations covered',count)
if __name__=='__main__':main()
