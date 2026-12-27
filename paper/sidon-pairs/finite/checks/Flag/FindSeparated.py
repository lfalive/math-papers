"""Optional search for Separated.py. Write into an empty directory."""
from pathlib import Path
import sys
from Generate import find,round_solution
from Separated import CASES,separated_system,name,check,Q


def main(directory):
    for k,short in CASES:
        s = separated_system(k,short)
        rows = round_solution(s,find(s,dynamic=False))
        cert = list(map(int,' '.join(rows).split()))
        lower = check(s,cert)
        print(name(k,short),lower*10**9//1)
        assert lower>=Q(1,10000)
        with (directory/name(k,short)).open('x',encoding='ascii',newline='\n') as f:
            f.write('\n'.join(rows)+'\n')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main(Path(sys.argv[1]))
