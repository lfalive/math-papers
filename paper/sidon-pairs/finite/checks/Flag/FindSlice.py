"""Optional search for a certificate. See Slice.md."""
from pathlib import Path
import sys
from Generate import find,round_solution
from Slice import N,system,check,Q

def main(path):
    s = system(15)
    rows = round_solution(s,find(s, dynamic=False))
    cert = list(map(int,' '.join(rows).split()))
    lowers = [check(system(h),cert) for h in range(N+1)]
    print([v*10**9//1 for v in lowers])
    assert min(lowers) >= Q(1,10000)
    with path.open('x',encoding='ascii',newline='\n') as f:
        f.write('\n'.join(rows)+'\n')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main(Path(sys.argv[1]))
