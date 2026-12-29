"""Small, exact checks for Sections 1, 3 and 6."""
from itertools import combinations_with_replacement, product
from math import isqrt


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def example():
    rows = [
        (8802, 2203, 15401, None),
        (8808, 2803, 14813, 0),
        (8814, 2731, 14897, 0),
        (8820, 2539, 15101, 1),
        (8826, 2383, 15269, 2),
    ]
    limit = 20000
    mask = bytearray([1]) * (limit + 1)
    mask[0] = mask[1] = 0
    for i in range(2, isqrt(limit) + 1):
        if mask[i]:
            for j in range(i * i, limit + 1, i):
                mask[j] = 0
    for n, p, q, parent in rows:
        require(mask[p] and mask[q] and p + q == 2 * n and 3 * p <= n <= 4 * p, n)
        if parent is not None:
            m, a, b, _ = rows[parent]
            require((n - m) % 6 == 0 and m < n <= 2 * m, n)
            for x, y in ((a, p), (b, q)):
                require(x != y and (x + y) % 2 == 0 and mask[(x + y) // 2], (x, y))
            print("Edge", m, n, "prime means", (a + p) // 2, (b + q) // 2)
    for k in range(1 << len(rows)):
        used = [v for j, v in enumerate(rows) if k >> j & 1]
        points = [x for v in used for x in v[1:3]]
        sums = {a + b for a, b in combinations_with_replacement(points, 2)}
        n = len(points)
        require(len(set(points)) == n and len(sums) == n * (n + 1) // 2, k)
        require(sums & set(range(17604, 17653)) == {2 * v[0] for v in used}, k)
    print("All 32 subsets give Sidon sets and reserve the other targets.")


def congruences():
    counts = []
    for prime in (2, 3, 5, 7, 11, 13, 17, 19):
        mod = 4 if prime == 2 else prime
        checked = 0
        for n, step, a in product(range(mod), repeat=3):
            m = n + 6 * step
            if not (a % prime and (2 * n - a) % prime):
                continue
            good = False
            for b in range(mod):
                if prime < 5:
                    if b != a:
                        continue
                    # Use integer lifts with b=a (mod 12).
                    x, y = a, n + m - a
                else:
                    x, y = a + b, 2 * (n + m) - a - b
                if not all(t % prime for t in (b, 2 * m - b, x, y)):
                    continue
                if prime == 7 and (a == b or (b - a - 2 * (m - n)) % prime == 0):
                    continue
                good = True
                break
            require(good, (prime, n, m, a))
            checked += 1
        counts.append((prime, checked))
    print("Local edge conditions", counts, "total", sum(v for _, v in counts))


def corner(f, a, b):
    n = len(f)
    return sum(f[x] * f[(x + a) % n] * f[(x + b) % n] * f[(x + a + b) % n]
               for x in range(n))


def fibers():
    # Real-valued functions on small cyclic groups. Compare both sides
    # before Cauchy-Schwarz, with all common normalization factors removed.
    count = 0
    for n in range(2, 5):
        ij = list(product(range(n), repeat=2))
        signals = list(product((-1, 0, 1), repeat=n))
        faces = {f: [corner(f, a, b) for a, b in ij] for f in signals}
        for f, g in product(signals, repeat=2):
            lhs = 0
            for t in range(n):
                u = [f[x] * g[(t - x) % n] for x in range(n)]
                lhs += sum(corner(u, a, b) for a, b in ij)
            rhs = sum(v * w for v, w in zip(faces[f], faces[g]))
            require(lhs == rhs, (n, f, g))
            count += 1
    print("Exact fourth moment identities", count)


if __name__ == "__main__":
    example()
    congruences()
    fibers()
