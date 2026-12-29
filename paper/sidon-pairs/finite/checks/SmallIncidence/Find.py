"""Optional search using Clarabel, NumPy and SciPy. Output must pass Verify.py."""
from Verify import BASE, RULE, FLOOR, Q, cases, base_data, inputs, build, check, json
from Generate import find, round_solution, clarabel


def search(s,n):
    # Dropping g_n>=0 during search leaves all positive bounds unchanged.
    # Restore the row with multiplier zero for the ordinary verifier.
    best=None
    original=clarabel.DefaultSettings
    for steps in (10,20,16,25):
        def tune():
            settings=original()
            settings.equilibrate_max_iter=steps
            return settings
        clarabel.DefaultSettings=tune
        row=s.inequalities.pop(n)
        try:
            ls=round_solution(s,find(s,dynamic=False))
        finally:
            s.inequalities.insert(n,row)
            clarabel.DefaultSettings=original
        ls.insert(1+len(s.equalities)+n,'0')
        cert=list(map(int,' '.join(ls).split()))
        v=check(s,cert)
        if best is None or best[0]<v:best=v,cert
        if v>=FLOOR or v<-Q(1,1000):break
    return best


def generate(k,n):
    ps=cases(k,n)
    rest=base_data(k,n)
    groups=[]
    used=set()
    for p in sorted(ps,key=lambda r:(-r[0],r[1])):
        if p in used:continue
        own=inputs(k,p)[:8]+rest
        s=build(k,n,own)
        val,cert=search(s,n)
        if val>=FLOOR:
            z0=1+len(s.equalities)+n+1+5*(n-1)
            z=[cert[z0+x] for x in (0,3,7,2,5,6,9,10)]
            group=[]
            # Cheap screening only. Verify.py checks the full program for each profile.
            for q in ps:
                if q in used:continue
                b=inputs(k,q)[:8]
                v=val+sum((u-w)*l for u,w,l in zip(own,b,z))/cert[0]
                if v>=FLOOR:group.append(q)
            assert p in group
            groups.append([group,False,cert])
            used.update(group)
            print(k,n,"shared",p,len(group),flush=True)
        else:
            val,cert=search(build(k,n,inputs(k,p),p),n)
            print(k,n,"local",p,int(val*10**9),flush=True)
            assert val>=FLOOR,(k,p,float(val))
            groups.append([[p],True,cert])
            used.add(p)
    assert used==set(ps)
    dest=BASE/f"band-{k}-{n}.json"
    with dest.open('x',encoding='ascii',newline='\n') as f:
        f.write(json.dumps(groups,separators=(',',':'))+'\n')


if __name__=="__main__":
    if not __debug__:raise RuntimeError("assertions required")
    BASE.mkdir(exist_ok=True)
    for k,n in RULE:
        if not (BASE/f"band-{k}-{n}.json").exists():generate(k,n)
