"""Compute one return time by layer closure. Check examples by direct walks."""
from argparse import ArgumentParser
from collections import Counter


def layer_time(n):
    if n < 1:
        if n == 0:
            return 0
        raise ValueError("Expected a nonnegative return index")
    depth = (n - 1).bit_length()
    total, layer = 0, {0}
    for m in range(n, n - depth, -1):
        # In coordinates x + m the seeds are closed under doubling.
        used = bytearray(2*m + 1)
        for x in layer:
            u = x + m
            if 1 <= u <= 2*m:
                while not used[u]:
                    used[u] = 1
                    u = (2*u) % (2*m + 1)
        layer = [u - m for u, bit in enumerate(used) if bit]
        total += len(layer)
    m = n - depth
    return total + m*(m+1)


def direct(n):
    visits = Counter()
    count = x = t = 0
    while count < n:
        visits[x] += 1
        x += -visits[x] if x > 0 else visits[x]
        count += int(x == 0)
        t += 1
        if t > n*(n+1):
            raise ValueError((n, t))
        if x == 0:
            yield t


def examples():
    times = list(direct(256))
    for n, t in enumerate(times, 1):
        value = layer_time(n)
        cost = sum(bin(j)[2:].count("0") for j in range(1, 2*n))
        if value != t or not 0 <= n*(n+1)-t <= cost <= n*(n-1).bit_length():
            raise ValueError((n, t, value, cost))
    if layer_time(0) != 0 or times[7] != 62 or layer_time(16384) != 268379990:
        raise ValueError("Unexpected example")
    print("Matched 256 direct returns, the zero index and the OEIS example at 16384.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int)
    args = parser.parse_args()
    if args.n is None:
        examples()
    else:
        print(layer_time(args.n))
