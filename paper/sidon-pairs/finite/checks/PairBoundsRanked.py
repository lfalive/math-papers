"""Replay numerical records for Supplement S, pages S1–S11.

This comparison uses the checked-in transcripts and score histograms.
It neither reconstructs the large prime-list tables nor proves the
conditional estimates. --arrays also reads the three original NumPy files.
"""
import argparse
import json
import re
from fractions import Fraction
from hashlib import sha256
from math import comb
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
LEVELS = (11, 16, 21, 29, 42, 59, 81)
SCALE = 10**9


def records():
    path = ROOT / "PairBounds-transcripts.zip"
    with ZipFile(path) as data:
        rows = data.read("SHA256SUMS.txt").decode("ascii").splitlines()
        assert len(rows) == 16
        files = {}
        for row in rows:
            digest, key = row.split("  ")
            block = data.read(key)
            assert sha256(block).hexdigest() == digest
            files[Path(key).stem] = block.decode("utf-8-sig").replace("\r\n","\n")
    return files


def replay(series, index, tex):
    lines = series.strip().splitlines()
    assert len(lines) == 17
    w = SCALE-1
    for d, line in enumerate(lines[:-1], 2):
        i, val, chosen, arbitrary = map(int, line.split())
        assert d == i and 0 <= chosen <= arbitrary < SCALE
        w = w*(SCALE-chosen)//SCALE
        assert w == val > 0
    ratio = Fraction(SCALE, SCALE-arbitrary)
    margin = [Fraction(25,10000), Fraction(5,10000)][index]
    net = margin - Fraction(1,4275)
    assert Fraction(w,SCALE)*net > Fraction([17,2][index],10**6)
    end = lines[-1].split()
    assert w == [7720389,7715223][index]
    assert ratio == [Fraction(40000000,4461049),Fraction(500000000,50862741)][index]
    assert str(Fraction(w,SCALE)) in end and str(ratio) in end and str(net) in end
    boxes = [295,1703][index]
    assert str(boxes) in end
    row = ["I"*(index+1), f"0.{w:09d}", f"${ratio}$", str(boxes),
           ["0.9975","0.9995"][index], f"${net}$"]
    assert " & ".join(row) + r"\\" in tex


def count(hist):
    """Reverse order with packed coefficients, through degree 1632.

    For rank r, at most 17-r scores may strictly exceed its threshold.
    The threshold bin itself remains available after applying this test.
    """
    assert len(hist) == 257 and all(type(n) is int and n >= 0 for n in hist)
    n = sum(hist)
    assert n > 34
    bits = comb(n,17).bit_length()
    cap = (1 << (1633*bits))-1
    ordinary = [1]+[0]*17
    ranked = ordinary.copy()
    for score in reversed(range(257)):
        if score in LEVELS:
            r = LEVELS.index(score)+1
            ranked[18-r:] = [0]*r
        size = hist[score]
        if not size:
            continue
        coeff = [comb(size,j) for j in range(min(size,17)+1)]
        for values in (ordinary,ranked):
            for r in range(17,0,-1):
                values[r] = sum((values[r-j]*coeff[j]) << (bits*j*score)
                                for j in range(min(r,size)+1) if j*score <= 1632) & cap
    def unpack(a,i):
        return (a >> (bits*i)) & ((1 << bits)-1)
    first = sum(unpack(ordinary[17],i) for i in range(1329))
    extra = sum(unpack(ranked[17],i) for i in range(1329,1633))
    return comb(n,17)-first, extra


def arrays(path, hist):
    import numpy as np
    from MixedScore19 import N, score
    for name,digest in hist["input_sha256"].items():
        assert sha256((path/name).read_bytes()).hexdigest() == digest
    scores = score(path)
    targets = np.arange(N,2*N,2)
    primes = np.ones(2*N,dtype=bool)
    primes[:2] = False
    for j in range(2,1025):
        if primes[j]:
            primes[j*j::j] = False
    reserve = (targets-3>=N) & primes[targets-3]
    for i in (1,2):
        sel = targets%3 == i
        for idx, mask in enumerate((sel, sel & ~reserve)):
            assert np.bincount(scores[mask], minlength=257).tolist() == hist[str(i)][idx]
    print("All three input digests and four score histograms agree.")


def check_new(files=None,path=None):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    if files is None:
        files = records()
    hist = json.loads(files["scores"])
    if path is not None:
        arrays(path,hist)
    tex = (ROOT/"PairBounds.tex").read_text(encoding="utf8")
    assert 3*35*34+4 == 3574 < 4222
    assert 4222-32 == 4190 and 1328*16 == 83*256 and 1632*8 == 51*256
    assert ",".join(map(str,LEVELS)) in tex
    for idx,key in enumerate(("Mixed17","RankedMixed")):
        replay(files[key],idx,tex)
    lines = files["RankedCount"].splitlines()
    old = files["MixedScore19"].splitlines()
    assert len(lines) == len(old) == 4
    for i in (1,2):
        total, left = [(87381,68074),(87382,68055)][i-1]
        denom = comb(total,17)
        uncovered = []
        for j,values in enumerate(hist[str(i)]):
            n = [total,left][j]
            assert sum(values) == n
            prev, extra = count(values)
            miss = prev-extra
            assert 0 < miss < prev < denom
            ceil = -(-miss*SCALE//denom)
            nums = list(map(int,re.findall(r"\d+",lines[2*(i-1)+j])))
            assert nums == [i,n,denom,prev,extra,miss,ceil]
            uncovered.append((-(-prev*SCALE//denom),ceil,prev))
        raw = list(map(int,re.findall(r"\d+",old[2*(i-1)])))
        assert raw == [i,total,left,denom,uncovered[0][2],uncovered[1][2]]
        row = (i,total,uncovered[0][0],uncovered[0][1],uncovered[1][1])
        assert " & ".join(map(str,row)) + r"\\" in tex
    print("Checked both success recurrences, ratios, margins, and four subset counts.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    import PairBounds as previous
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arrays",type=Path,help="Also verify the original three NumPy arrays.")
    args = parser.parse_args()
    source = records()
    previous.check(source["RankMeans19"],source["Rank19"],source["RankThree19"])
    previous.check_lower(source["WholeRows"],source["Whole"])
    previous.check_reserve(source["Cosine19"],source["CosineReserve19"])
    previous.check_four(source["ShiftInputs19"],source["ShiftFour19"])
    previous.check_terminal(source["Joint19"],source["Upper"])
    check_new(source,args.arrays)
