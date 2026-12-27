"""Rebuild the finite prefix by scanning positive integers in order.

The integral certificate instead generates triples by alternating the two
minimum searches. This separate check tests their agreement and the counting
identity over the finite prefix. It does not enter the proof of that identity.
"""
from certificate import N, discrepancy


def check():
    # Colours are 0 (unassigned), 1 (a), 2 (b), 3 (c).
    colour = bytearray(3*N + 2)
    colour[1:5] = bytes([1, 2, 3, 1])
    prev, u = 2, 4
    for v in range(5, N):
        if colour[v]:
            continue
        assert v > prev and u in (2*prev, 2*prev+1)
        assert colour[u] == 1 and 3*prev < v+u < 3*v
        assert not colour[v+u]
        colour[v], colour[v+u] = 2, 3
        assert colour[2*v] in (0, 3)
        u = 2*v + (colour[2*v] == 3)
        assert not colour[u]
        colour[u] = 1
        prev = v

    f = discrepancy(N)
    assert f[0] == 13
    count = 0
    for k in range(1, N):
        assert colour[k]
        count += colour[k] == 2
        assert f[k] == 33*count - 18*k + 13
        assert abs(f[k] + f[k//2] + f[k//3]) <= 27
    print(N, 'entries checked, including the origin')
    print('last count', count, 'min and max of three times F', min(f), max(f))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not run with assertions disabled")
    check()
