"""Exact small cases for Sections 14 to 16. Run with ordinary Python."""
from fractions import Fraction
from itertools import accumulate
from pathlib import Path
from runpy import run_path


def check(condition):
    if not condition:
        raise ArithmeticError("failed identity")


def forms():
    """Grid test with symmetric U-shaped drops, scaled to avoid divisions."""
    tested = 0
    for N in range(1, 10):
        drops = [1 + (2*i+1-N)**2 for i in range(N)]
        f = [sum(drops[i:]) for i in range(N+1)]
        for n in range(1, N+1):
            def energy(mass, kernel):
                return sum(x*y*kernel[abs(i-j)] for i, x in enumerate(mass)
                           for j, y in enumerate(mass))

            full = [N-i+h for i, h in enumerate(f)]
            for mask in range(1, 1 << (n+1)):
                w = [2*((mask >> i) & 1) for i in range(n+1)]
                k = sum(w)//2
                # CDF of the clipped reference in units of 1/(2k).
                aim = [min(2*(i+1), max(2*k-2*(n-i), k)) for i in range(n+1)]
                v = [a-b for a, b in zip(aim, [0]+aim[:-1])]
                check(sum(v) == 2*k and all(0 <= x <= 2 for x in v))
                move = [a-b for a, b in zip(w, v)]
                Z = list(accumulate(move))[:-1]
                field = [sum(y*(f[abs(i+1-j)]-f[abs(i-j)]) for j, y in enumerate(v))
                         for i in range(n)]
                gap = sum((a-k)*z for a, z in zip(aim, Z))
                square = sum((2*z-h)**2-h*h for z, h in zip(Z, field))
                loss = energy(move, f)
                check(gap >= 0 and loss >= 2*min(drops)*sum(z*z for z in Z))
                check(2*(energy(w, full)-energy(v, full)) == square+8*gap+2*loss)
                tested += 1
    return tested


def loads():
    tested = 0
    for m in range(1, 7):
        for bmask in range(1 << m):
            B = [i for i in range(m) if (bmask >> i) & 1]
            error = [m*(i in B)-len(B) for i in range(m)]
            disc = max(map(abs, accumulate(error)))
            for dmask in range(1, 1 << (m+1)):
                D = [i for i in range(m+1) if (dmask >> i) & 1]
                k = len(D)
                U = [sum(z-i in B for i in D) for z in range(2*m)]
                W = [m*r for r in U]
                P = [len(B)*sum(i <= z < i+m for i in D) for z in range(2*m)]
                gap = sum(w*w-p*p-(w-p)**2 for w, p in zip(W, P))
                check(abs(gap) <= 4*k*k*disc*len(B))
                cut = max(D)+1
                price = sum(r*(r-1) for r in U)
                chord = 0
                for part in (U[:cut], U[cut:]):
                    if part:
                        j = sum(part)//len(part)
                        chord += 2*j*sum(part)-j*(j+1)*len(part)
                check(sum(U) == k*len(B) and chord <= price)
                tested += 1
    return tested


def bounds():
    source = Path(__file__).resolve().parents[1] / "profile" / "Exact.py"
    old = run_path(str(source))
    lo, hi = (Fraction(v, old["SCALE"]) for v in old["enclosure"](10**6))
    check(lo == Fraction("2.469818846269856") and hi == Fraction("2.469821198740261"))

    def H(t):
        r = 10*t % 1
        return t*t + r*(1-r)/100

    check(24 <= 10*lo < 10*hi < 25)
    rho = Fraction(1, 100)
    lower = (1-rho)*H(lo) + 2*rho*H(lo/2) - lo/10
    upper = (1-rho/2)*hi**2
    check(Fraction("5.82465") < lower < upper < Fraction("6.06952"))
    return lower, upper


if __name__ == "__main__":
    print("Projected distributions and perturbed forms", forms())
    print("Load comparisons and integer bounds", loads())
    print("Bounds at s=10", *bounds())
