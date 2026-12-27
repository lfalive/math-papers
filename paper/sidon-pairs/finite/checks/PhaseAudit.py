"""Read the band-19 certificate, reusing Scores19.tsv.gz.

Only fields consumed by Score19.weights and PhaseBounds.verify_rows
are materialized. The optional --cpu COUNT is a floating-point cross-check,
independent of the GPU implementation. It does not supply a rounding proof.
Pass --source DIR to compare against regenerated files. With --pack FILE,
write a new archive from DIR instead of loading the existing archive.
"""
import argparse
import gzip
import hashlib
import math
from pathlib import Path
from tempfile import TemporaryDirectory
import time

import numpy as np
import PhaseBounds

N = 1 << 19
HERE = Path(__file__).resolve().parent
IDX = np.arange(N // 2)
RED = IDX[IDX % 3 != 2]
MIX = IDX[IDX % 3 == 2]
WEIGHT_SHA = '22ee2e79d7056f8f1146d997ec93f407806220208bba6f9a10c8cad4aeeb5077'
SHAPES = {
    'var': (len(RED), 2, 3),
    'phase': (len(RED), 4),
    'red0': (len(RED), 2),
    'mixed': (len(MIX), 4),
    'parity': (len(MIX), 2, 2),
}


def scores():
    with gzip.open(HERE / 'Scores19.tsv.gz', 'rt', encoding='ascii') as fh:
        a = np.loadtxt(fh, dtype='<i8')
    assert a.shape == (len(RED), 7) and (a > 0).all()
    assert np.array_equal(N + 2*RED, a[:, 0])
    return a


def encode(path, a):
    def read(name):
        return np.load(path / (name + '19.npy'), allow_pickle=False)
    row, mom, par, half, ph = map(read, ['row', 'moment', 'parity', 'half', 'phase'])
    var = np.fromfile(path / 'var19.bin', '<i8').reshape(-1, 2, 3)
    assert row.shape == mom.shape == (N//2, 5)
    assert half.shape == (len(MIX), 5) and par.shape == (N//2, 2, 2)
    assert ph.shape == (N//2, 4) and var.shape == (N//2, 2, 3)
    assert row.dtype == mom.dtype == half.dtype == np.uint64
    assert par.dtype == np.int64 and ph.dtype == np.uint32
    assert np.array_equal(row[:, 0], mom[:, 0])
    assert np.array_equal(row[MIX, 0], half[:, 0])
    assert np.array_equal(a[:, 1:5], row[RED, :4].astype('<i8'))
    assert np.array_equal(a[:, 5], mom[RED, 1].astype('<i8'))
    assert np.array_equal(a[:, 6], par[RED, :, 1].sum(1))
    assert np.array_equal(a[:, 1], par[RED, :, 0].sum(1))
    data = dict(var=var[RED], phase=ph[RED], red0=par[RED, 0],
                mixed=half[:, :4].astype('<i8'), parity=par[MIX])
    return {k: np.ascontiguousarray(v) for k, v in data.items()}


def verify(data, a):
    assert set(data) == set(SHAPES)
    for name, shape in SHAPES.items():
        assert data[name].shape == shape
        assert data[name].dtype == ('<u4' if name == 'phase' else '<i8')
    row = np.zeros((N//2, 5), '<i8')
    mom = np.zeros_like(row)
    half = np.zeros((len(MIX), 5), '<i8')
    par = np.zeros((N//2, 2, 2), '<i8')
    phase = np.zeros((N//2, 4), '<u4')
    var = np.zeros((N//2, 2, 3), '<i8')
    # Unused columns remain zero. Scores are computed for nonzero residues.
    row[RED, :4] = a[:, 1:5]
    half[:, :4] = data['mixed']
    row[MIX, 0] = half[:, 0]
    mom[:, 0] = row[:, 0]
    mom[RED, 1] = a[:, 5]
    par[RED, 0] = data['red0']
    par[RED, 1] = a[:, [1, 6]] - data['red0']
    par[MIX] = data['parity']
    assert par.min() > 0
    phase[RED] = data['phase']
    var[RED] = data['var']
    assert np.array_equal(par[RED, :, 0], var[RED, :, 0])
    with TemporaryDirectory() as tmp:
        path = Path(tmp)
        for name, array in zip(['row', 'moment', 'parity', 'half', 'phase'],
                               [row, mom, par, half, phase], strict=True):
            np.save(path / (name + '19.npy'), array, allow_pickle=False)
        var.tofile(path / 'var19.bin')
        PhaseBounds.verify_loss()
        PhaseBounds.verify_rows(path)
    return phase, row[:, 0]


def cpucheck(u, phase, indices, m, step=2500):
    # Ordinary primes. Exclude 2 and 3, as in the pure lists of the theorem.
    prime = np.ones(2*N, dtype=bool)
    prime[:4] = False
    prime[4::2] = False
    prime[9::3] = False
    for i in range(5, math.isqrt(len(prime))+1, 2):
        if prime[i]:
            prime[i*i::i] = False
    small = np.flatnonzero(prime[:N//2])
    k = np.arange(N//2 + 1)
    ix = np.minimum(2*k, N-2*k)
    v = 1/(u*u)
    start, peak = time.perf_counter(), 0
    for j, i in enumerate(indices, 1):
        target = int(N+2*i)
        p = small[prime[target-small]]
        x = np.concatenate((p, target-p))
        assert len(x) == m[i] and np.all(x % 6 == x[0] % 6)
        f = np.abs(np.fft.rfft(np.bincount(x//6, minlength=N))/len(x))**3
        p = np.fft.irfft(f*u)
        q = np.fft.irfft(f[ix]*v)
        raw = 1e12*np.array([p[0], q[0], max(p[1:87382].max(), 0), max(q[1:87382].max(), 0)])
        err = np.abs(raw-phase[i]).max()
        assert err < 1.001, (target, raw, phase[i])
        peak = max(err, peak)
        if j % step == 0 or j == len(indices):
            dt = time.perf_counter() - start
            print(j, '/', len(indices), round(dt, 2), 's, max difference', peak, flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cpu', type=int, default=0, metavar='COUNT')
    ap.add_argument('--source', type=Path, metavar='DIR')
    ap.add_argument('--pack', type=Path, metavar='FILE')
    flags = ap.parse_args()
    if flags.pack is not None and flags.source is None:
        ap.error('--pack needs --source')
    path = HERE / 'PhaseWeights19.npy'
    assert hashlib.sha256(path.read_bytes()).hexdigest() == WEIGHT_SHA
    weights = np.load(path, allow_pickle=False)
    assert weights.shape == (N//2 + 1,) and weights.dtype == np.uint16
    assert 1024 <= weights.min() <= weights.max() <= 16384
    a = scores()
    if flags.pack is None:
        with np.load(HERE / 'PhaseInputs19.npz', allow_pickle=False) as f:
            data = dict(f)
        if flags.source is not None:
            actual = encode(flags.source, a)
            for k in data:
                assert np.array_equal(actual[k], data[k]), k
            print('PASS: recorded columns match regenerated inputs')
    else:
        data = encode(flags.source, a)
    phase, lengths = verify(data, a)
    if flags.pack is not None:
        with flags.pack.open('xb') as out:
            np.savez_compressed(out, **data)
    if flags.cpu:
        assert 1 <= flags.cpu <= len(RED)
        indices = RED[np.linspace(0, len(RED)-1, flags.cpu, dtype=int)]
        cpucheck(weights.astype(float)/4096, phase, indices, lengths)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    main()
