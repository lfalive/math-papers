"""Large-difference tails for the (16,2,1) profile, band 19."""
from pathlib import Path
import sys,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import SmallRows as rows
import numpy as np

def verify(table):
    assert table.shape==(262144,5)
    count=0
    for i,(m,_,_,_,v) in enumerate(table,262144):
        if i%3==0:continue
        m,v=int(m),int(v)
        count+=1
        assert 4222<=m<20000
        # v = sum_{d != 0} max(4222000*r(d) - 92*m*m, 0).
        # The off-diagonal sum on any 1056 distinct differences.
        assert (v+92*1056*m*m)*100000<=2638*4222000*m*m
        # The mean loss from old differences over 120 possible blue endpoints.
        w=635*m-1224000
        assert w>0
        assert w*w*120*4222000 >= 4*10**6*151*(v+92*992*m*m+8*120*4222000)
    assert count==174763
    print("PASS",count,"tail bounds")
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    rows.EXCESS[19]=(4222,92,0)
    rows.start=time.perf_counter()
    rows.ge.initialize()
    verify(rows.energy(19,None))
