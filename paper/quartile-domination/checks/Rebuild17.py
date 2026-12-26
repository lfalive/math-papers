"""Rebuild the natural-number witness tables. Only the emitted Lean
theorems and their arithmetic interpretation are used by the proof."""
from pathlib import Path
import argparse
from fractions import Fraction

S = 10**12


def den(d):
    return 700**d


def num(t, d, i):
    return den(d) - (t + (d - i)*(700-t))*t**(d-1)


def root(n, e):
    lo, hi = 0, S + 1
    while hi > lo + 1:
        m = (lo + hi) // 2
        if m**e <= n:
            lo = m
        else:
            hi = m
    return lo


def candidate(t, d, A):
    G = num(t, d, 1)
    B = min(S*(69-2*min(23, d))//69, S*num(t, d-1, 0)//(den(d-1)-574**(d-1)))
    R = S + t*B*574**(d-1)//G
    for h in reversed(range(32)):
        r = 128-h
        if r**r * 271829**h * S**128 <= R**r * A**h * 128**r * 100000**h:
            Q = root(S**128 * G**r // den(d)**r, 128)
            return (B, r, R, Q)
    raise ValueError


def price(t):
    cap = S*num(t, 63, 0)*num(t, 63, 1)**63//den(63)**64
    A = 0
    while True:
        prod = 1
        W = []
        for d in range(3, 63):
            G = num(t, d, 1)
            if d <= 20:
                B, r, R, Q = candidate(t, d, A)
                W.append((B,r,R,Q))
            else:
                B, r, R, Q = 0,128,S,G*S//den(d)
            assert 0 < num(t, d, 0)
            assert 69*B+2*min(23,d)*S <= 69*S
            assert B*(den(d-1)-574**(d-1)) <= S*num(t,d-1,0)
            assert 0 < r <= 128 and R > 0 and Q > 0
            assert R*G <= S*G+t*B*574**(d-1)
            assert Q**128*den(d)**r <= G**r*S**128
            assert r**r*271829**(128-r)*S**128 <= R**r*A**(128-r)*128**r*100000**(128-r)
            prod *= min(cap, S*num(t,d,0)*Q**d//(den(d)*S**d))
        new = root(prod, 60)
        if new == A:
            assert 0 < A and 0 < cap <= S and A**60 <= prod
            return A,cap,W
        assert new > A
        A = new


def term(t, data):
    A, cap, W = data[t]
    rows = ',\n    '.join('⟨'+','.join(map(str, c))+'⟩' for c in W)
    return f"""def cases{t} : List Ticket :=
  [ {rows} ]

theorem verify{t} : Verify {t} {A} {cap} cases{t} := by
  decide +kernel

"""


def block(ticks, data):
    return """import Tickets389

namespace WoW389.Grid

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

""" + ''.join(term(t, data) for t in ticks) + "end WoW389.Grid\n"


def report(data):
    p = Fraction(9, 50)
    r = 1-p
    k = 23
    W = r**4/p
    Y = r**3*(3+r/p)
    Yc = k*Y - sum((k-d)*d*p*r**d for d in range(3,k))
    B = sum(data[t][0] for t in range(575,631))
    H = data[574][0]
    c = 60*p + W + Y - Fraction(2,69)*(W + Yc) + Fraction(120,69)*r*(1-Fraction(H,S))-Fraction(60*B,700*S)
    print('sum', B, 'head', H, 'cost',float(c))
    assert c < 17


if __name__ == '__main__':
    data = {t: price(t) for t in range(574,631)}
    report(data)
    parser = argparse.ArgumentParser()
    parser.add_argument('--emit', type=Path, help='Optional separate output file')
    args = parser.parse_args()
    source = block(range(574,631),data)
    saved = Path(__file__).resolve().parents[1] / 'lean' / 'Steps389.lean'
    if args.emit:
        args.emit.write_text(source,encoding='utf-8')
    if saved.read_text(encoding='utf-8-sig') != source:
        raise RuntimeError('Reconstructed tables differ')
    print('Checked all 57 Lean tables')
