"""Independent integer checks for the oblique line direction polynomials."""
import argparse


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def multiset(c):
    return [([-1, 1], 2*(1+c*(c-1))), ([1, 1], c*(c+1)),
            ([-2, 1], 2*c), ([-1, 2], 2*c)]


def coefficients(c):
    """U P' = V P. All polynomials here are in ascending order."""
    u, v = [1], []
    p = 1
    total = 0
    for f, count in multiset(c):
        p *= f[0]**count
        total += count
        v = [x + f[1]*count*y for x, y in zip(multiply(v, f), u, strict=True)]
        u = multiply(u, f)
    if total != 3*c*c + 3*c + 2:
        raise ValueError(c)
    a = [p]
    for k in range(total + 1):
        num = sum((v[j] - (k-j)*u[j+1])*a[k-j] for j in range(min(k+1, 4)))
        b, rem = divmod(num, (k+1)*u[0])
        if rem != 0:
            raise ValueError((c, k, rem))
        a.append(b)
    if a.pop() != 0 or a[0] != a[-1] or a != list(reversed(a)):
        raise ValueError(c)
    return a


def direct(c):
    a = [1]
    for f, count in multiset(c):
        for _ in range(count):
            a = multiply(a, f)
    return a


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last", type=int, default=64)
    last = parser.parse_args().last
    n = 0
    for c in range(last + 1):
        a = coefficients(c)
        if c <= 12 and a != direct(c):
            raise ValueError(c)
        if 0 in a:
            raise ValueError((c, a.index(0)))
        n += len(a)
    print(f"0 <= c <= {last}: {n} nonzero integer coefficients.")


if __name__ == "__main__":
    main()
