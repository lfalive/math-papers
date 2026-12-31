"""All Goldbach counts with first prime below 3 * 2**26.
Use with Python 3, NumPy and NVRTC 13. Run VerifyTriple.py on the final file.
Only adjacent transform spectra are retained. Each saved prefix can be resumed.
"""
from pathlib import Path
import argparse
import ctypes as C
import hashlib
import json
import math
import sys
import time
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import HighRows as hr
from HighRows import ge, require, P, N, H


def source():
    return hr.source() + b'\n' + (HERE / 'TripleRows.cu').read_bytes()


def checksum():
    files = ['TripleRows.py', 'TripleRows.cu', 'HighRows.py', 'HighRows.cu',
             'GoldEnergy.py', 'GoldEnergy.cu']
    return {f: hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in files}


class Survey3(hr.Survey):
    def __init__(self, stop):
        ge.initialize()
        self.func = {}
        self.mod = ge.compile_module(source())
        self.wf, self.wi = [ge.alloc(N*8) for _ in range(2)]
        root = pow(3, (P-1)//N, P)
        require(pow(root, N//2, P) == P-1)
        self.powers = ge.alloc(np.array([pow(root, i*step, P)
                                         for step in (1,8192) for i in range(8192)], np.uint32))
        self.kernel('roots', N//256, self.wf, self.wi, self.powers)
        self.stats = ge.alloc(48)
        self.ps = np.flatnonzero(ge.primebits((math.isqrt(stop*N)+1)//2)).astype(np.uint32)*2+1
        self.pr = ge.alloc(self.ps)
        self.low = [ge.alloc(4*N) for _ in range(3)]
        self.hist = [ge.alloc(4*N) for _ in range(2)]
        self.data = ge.alloc(4*N)
        self.tail = ge.alloc(H*4)
        self.masks = [ge.alloc(H//8) for _ in range(3)]
        self.ring = [ge.alloc(H//8) for _ in range(4)]
        self.counts = []
        ref = ge.primebits(3*H)
        for j, (mask, y) in enumerate(zip(self.masks, self.low)):
            self.clear(self.stats,48)
            self.sieve(j, mask, y)
            self.kernel('save', N//256, y, self.wf)
            bits = ge.get(mask,np.empty(H//8,np.uint8))
            chunk = ref[j*H:(j+1)*H]
            require(np.array_equal(bits,np.packbits(1-chunk,bitorder='little')), j, 'sieve')
            self.counts.append((int(chunk.sum()),int(chunk[::2].sum())))
        require(sum(c for c, e in self.counts) < P)

    def start(self, first):
        for old in self.hist:
            self.clear(old,4*N)
        self.clear(self.tail,4*H)
        self.t = first-3
        self.prior = [(0,0),(0,0)]
        for _ in range(3):
            self.block(False)

    def block(self, report=True):
        x,t = self.data,self.t
        masks = [self.ring[(t-i)%4] for i in range(4)]
        self.clear(self.stats,48)
        self.sieve(t, masks[0], x)
        self.kernel('parity3',H//32//256,masks[0],self.stats)
        self.kernel('step3', N//256,x,self.hist[(t-1)%2],self.hist[t%2],*self.low,
                    self.wf,self.wi)
        for k in ['i3','i2','i1']:
            self.kernel(k,N//4096,x,self.wi)
        self.kernel('result3',H//256,x,self.tail,self.stats)
        if report:
            self.kernel('direct3',H//32//256,*self.masks,*masks,self.stats)
        cnt,total,best,exact,even,evenmass = map(int,ge.get(self.stats,np.empty(6,np.uint64)))
        value,r = divmod(best,2**32)
        parts = [(cnt,even),*self.prior]
        require(total == sum(a*b for (a,e),(b,f) in zip(self.counts,parts)),t,'total',total)
        require(evenmass == sum(e*f+(a-e)*(b-f) for (a,e),(b,f) in zip(self.counts,parts)),
                t,'even',evenmass)
        if report:
            require(exact == value,t,r,'direct',value,exact)
        self.prior = parts[:2]
        self.t += 1
        return [t,value,t*N+2*r+2,cnt,even]


def run(a):
    first,stop = (1<<a.band)//N-1, (1<<(a.band+1))//N
    require(34<=a.band<=48 and first>3)
    initial = time.perf_counter()
    info = {'band':a.band,'length':N,'modulus':P,'checksums':checksum(),'blocks':[]}
    if a.output.exists():
        require(a.resume, 'choose a new file or use --resume')
        old = json.loads(a.output.read_bytes())
        require(all(info[k]==old[k] for k in info if k!='blocks'))
        require(all(t[0]==first+i for i,t in enumerate(old['blocks'])))
        info = old
    start = first + len(info['blocks'])
    require(start<stop)
    end = min(stop,start+a.limit) if a.limit else stop
    worker = Survey3(stop)
    low = [list(row) for row in worker.counts]
    if a.resume and 'low' in info:
        require(info['low']==low)
    info['low'] = low
    worker.start(start)
    print('low',(worker.counts),'setup',round(time.perf_counter()-initial,2),
          'range',start,end,flush=True)
    base = time.perf_counter()
    best = min((row[1:3] for row in info['blocks']),default=[P,0])
    temp = a.output.with_suffix('.writing')
    require(not temp.exists() and temp!=a.output)
    for t in range(start,end):
        row = worker.block()
        info['blocks'].append(row)
        best = min(best,row[1:3])
        done = t+1-start
        halt = done%16==0 and a.halt_file is not None and a.halt_file.exists()
        if done in {1,16,64} or done%512==0 or t+1==end or halt:
            spent = time.perf_counter()-base
            print('covered',len(info['blocks']),'of',stop-first,'through',(t+1)*N,
                  'min',best,'ms',round(1000*spent/done,2),
                  'remaining_sec',round((stop-t-1)*spent/done),flush=True)
            temp.write_text(json.dumps(info,separators=(',',':')),encoding='utf-8')
            temp.replace(a.output)
            if halt:
                print('paused after',len(info['blocks']),flush=True)
                return


if __name__ == '__main__':
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('band',type=int)
    arg.add_argument('output',type=Path)
    arg.add_argument('--limit',type=int)
    arg.add_argument('--resume',action='store_true')
    arg.add_argument('--halt-file',type=Path,help='write checkpoint and stop when this file appears')
    run(arg.parse_args())
