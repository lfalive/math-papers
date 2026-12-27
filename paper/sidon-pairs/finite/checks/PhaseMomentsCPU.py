"""Independent CPU consistency check for the integer moments used on S12-S17.

Use ordinary primes and autocorrelations on a compressed progression. The
floating transforms are rounded and checked against the integer records,
so this is a cross-check, separate from the modular generation of the data.
"""
import argparse
from math import isqrt
import time
import numpy as np
from PhaseAudit import HERE, N, scores


def counts(x, periods):
    length = next(n for n in periods if n > 2*(int(x.max())-int(x.min())))
    spec = np.fft.rfft(np.bincount(x - x.min(), minlength=length))
    raw = np.fft.irfft(spec.real**2 + spec.imag**2)
    y = np.rint(raw)
    assert np.abs(raw-y).max() < 0.001
    a = y.astype(np.int64)
    assert a.min() >= 0 and a[0] == a.max() == len(x)
    assert a.sum() == len(x)**2
    return a


def moments(x):
    # All endpoints in a pure row, or the residue-1 half of a mixed row,
    # are congruent modulo six. Parity refers to the odd-prime index.
    assert np.all(x % 6 == x[0] % 6)
    periods = (192000, 216000, 240000, 262144, 288000, 320000, 360000)
    small = tuple(t//2 for t in periods)
    assert len(x)**4 < 2**63
    ind = x//6
    full = counts(ind, periods)
    parity = []
    for j in range(2):
        y = ind[(x//2)%2 == j] // 2
        arr = counts(y, small)
        parity.append((len(y), int((arr*arr)@arr)))
    return int(full@full), int(full[1:].max()), int((full*full)@full), parity


def run(start, stop, step):
    prime = np.ones(2*N, dtype=bool)
    prime[:2] = False
    for i in range(2, isqrt(2*N)+1):
        if prime[i]:
            prime[i*i::i] = False
    prime[2:4] = False
    small = np.flatnonzero(prime[:N//2])
    a = scores()
    with np.load(HERE/'PhaseInputs19.npz', allow_pickle=False) as f:
        data = dict(f)
    when = time.perf_counter()
    rows = range(start, stop, step)
    for number, i in enumerate(rows, 1):
        target = N+2*i
        p = small[prime[target-small]]
        x = np.concatenate((p, target-p))
        if target % 3:
            j = i-i//3
            t, m, e, g, d, _, z = map(int, a[j])
            assert t == target and len(x) == m
            size, cube = map(int, data['red0'][j])
            expected = [(size, cube), (m-size, z-cube)]
            for h in range(2):
                r = x[(x//2)%2 == h] - target//2
                assert (len(r), r.sum(), r@r) == tuple(data['var'][j, h])
        else:
            j = i//3
            x = x[x % 3 == 1]
            length, energy, peak, cubic = map(int, data['mixed'][j])
            assert length == 2*len(x) and energy%6 == peak%2 == cubic%8 == 0
            e, g, d = energy//6, peak//2, cubic//8
            expected = list(map(tuple, data['parity'][j]))
        measured = moments(x)
        assert measured == (e, g, d, expected), (target, measured, (e, g, d, expected))
        if number % 5000 == 0 or number == len(rows):
            elapsed = time.perf_counter() - when
            print(number, '/', len(rows), round(elapsed, 2), 's', round(elapsed/number*N/2), 's full', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--start', type=int, default=0)
    ap.add_argument('--stop', type=int, default=N//2)
    ap.add_argument('--step', type=int, default=1)
    flags = ap.parse_args()
    assert 0 <= flags.start < flags.stop <= N//2 and flags.step > 0
    run(flags.start, flags.stop, flags.step)
