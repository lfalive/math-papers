"""Read the packed Lean integers directly. Check 25-row sums independently."""
from collections import deque
from math import isqrt
from pathlib import Path
import re

START, STOP = 65536, 524288
COUNT, OVERLAP = 1024, 24
PARTS = 224
MASK = (1 << 22) - 1
HERE = Path(__file__).resolve().parent


def read_cells():
    results = []
    previous = []
    count = 0
    for name in sorted((HERE / "Cells").glob("Sliding??.lean")):
        cells = re.findall(r"^private def cell(\d+)Data : ℕ := (0x[\da-f]+)$",
                           name.read_text("utf8"), re.M)
        assert len(cells) == 8
        for index, token in cells:
            assert int(index) == count
            count += 1
            z = int(token, 16)
            part = [(z >> (22 * i)) & MASK for i in range(2 * (COUNT + OVERLAP))]
            assert z >> (22 * len(part)) == 0
            assert not previous or previous == part[:2 * OVERLAP]
            previous = part[2 * COUNT:]
            results.extend(part[:2 * COUNT])
    assert count == PARTS and len(results) == STOP - START
    return results


def primes():
    table = bytearray(b"\x01") * STOP
    table[:2] = b"\x00\x00"
    for p in range(2, isqrt(STOP - 1) + 1):
        if table[p]:
            table[p*p::p] = bytes((STOP - 1 - p*p) // p + 1)
    return table


def verify(rows):
    table = primes()
    active = deque()
    sums = set()
    for i in range(0, len(rows), 2):
        if len(active) == 50:
            for _ in range(2):
                x = active.popleft()
                sums.remove(2*x)
                for y in active:
                    sums.remove(x+y)
        a, b = rows[i:i+2]
        assert table[a] and table[b] and a+b == START+i
        assert a < 32768 < b
        active.append(a)
        sums.update(a+x for x in active)
        active.append(b)
        sums.update(b+x for x in active)
        assert len(sums) == len(active)*(len(active)+1)//2
    print("Checked", len(rows)//2, "rows and", len(rows)//2 - 24, "full windows of 25 rows.")


def boundary(rows):
    # For each extra odd-start window, a new collision must use both ends.
    for i in range(1, len(rows) - 49, 2):
        j = i+49
        seen = {x: k for k, x in enumerate(rows[i:j+1], i)}
        if rows[i] == rows[j]:
            return i, i, j, j
        for k in range(i, j+1):
            target = rows[i]+rows[k]-rows[j]
            if target in seen and k != j:
                return i, k, j, seen[target]
            other = rows[i]+rows[j]-rows[k]
            if other in seen and i < k < j:
                return i, j, k, seen[other]
    return None


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    values = read_cells()
    verify(values)
    hit = boundary(values)
    if hit:
        a,b,c,d = hit
        assert sorted((a,b)) != sorted((c,d))
        assert values[a]+values[b] == values[c]+values[d]
        print("Collision in an odd-start window of 50 endpoints.")
        print("Indices and values:", [(START+j,values[j]) for j in hit])
