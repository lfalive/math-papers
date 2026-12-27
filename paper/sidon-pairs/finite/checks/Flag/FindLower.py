"""Optional certificate search for Lower.py."""
from pathlib import Path
import sys
from Generate import find,round_solution
from Lower import ROWS,lower_system,check,Q

def main(directory):
    for k in ROWS:
        s = lower_system(k)
        rows = round_solution(s,find(s,dynamic=False))
        cert = list(map(int,' '.join(rows).split()))
        lower = check(s,cert)
        print(k,lower*10**9//1)
        assert lower >= Q(1,1000)
        with (directory/f'lower{k}.txt').open('x',encoding='ascii',newline='\n') as f:
            f.write('\n'.join(rows)+'\n')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main(Path(sys.argv[1]))
