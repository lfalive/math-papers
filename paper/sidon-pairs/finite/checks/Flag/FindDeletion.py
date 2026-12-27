"""Optional certificate search for Deletion.py."""
from pathlib import Path
import sys
from Generate import find,round_solution
from Deletion import deletion_system,check,Q

def main(directory):
    for k in (17,18):
        s = deletion_system(k)
        rows = round_solution(s,find(s,dynamic=False))
        cert = list(map(int,' '.join(rows).split()))
        lower = check(s,cert)
        print(k,lower*10**9//1)
        assert lower >= Q(1,10000)
        with (directory/f'delete{k}.txt').open('x',encoding='ascii',newline='\n') as f:
            f.write('\n'.join(rows)+'\n')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main(Path(sys.argv[1]))
