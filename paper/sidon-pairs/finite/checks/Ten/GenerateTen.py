"""Optional search. Requires Clarabel, NumPy and SciPy."""
from CheckTen import HERE,Q,build,bounds,json
from Find import search

if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    v,cert=search(build(16,10,bounds()),10)
    print("dual floor in billionths",v*10**9//1)
    assert v>=Q(1,1000)
    with (HERE/'Witness16.json').open('x',encoding='ascii',newline='\n') as f:
        f.write(json.dumps(cert,separators=(',',':'))+'\n')
