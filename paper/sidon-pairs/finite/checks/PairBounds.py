"""Numerical input checks for Supplement S. Run PairBoundsRanked.py."""

import ast
from pathlib import Path
from fractions import Fraction
from math import comb, isqrt
import re

ROOT = Path(__file__).resolve().parent
NAME = "PairBounds"


def check(means, red, mixed):
    """Check the transcript against the caps, the selected table and the minima."""
    tree = ast.parse((ROOT / "Rank19.py").read_text(encoding="utf-8-sig"))
    caps = ast.literal_eval(next(node.value for node in tree.body
        if isinstance(node, ast.Assign) and node.targets[0].id == "BUDGET"))
    assert {16, 17, 18} <= set(caps)
    assert means.count("independent checks passed") == 2
    table = (ROOT / (NAME + ".tex")).read_text(encoding="utf-8")
    for size in (16, 17, 18):
        limits = caps[size]
        rows = []
        for residue in (1, 2):
            prefix = f"mean {residue} {size} max pair "
            (line,) = [s for s in means.splitlines() if s.startswith(prefix)]
            rows.append(ast.literal_eval(line[line.index("["):]))
        assert all(len(row) == size - 1 for row in [*rows, limits])
        for d, (u, v, cap) in enumerate(zip(*rows, limits), 1):
            assert 0 < u <= cap and 0 < v <= cap
            if size in (16, 17) and d in (1, 8, size - 1):
                row = r"\s*&\s*".join(map(str, (size, d, u, v, max(u, v), cap)))
                assert re.search("^" + row + r"\\\\$", table, re.M), (size, d)
    rates = {}
    for line in red.splitlines():
        if not line.strip():
            continue
        size, low, weight, ratio = map(int, line.split())
        assert (size, low) not in rates and weight > 0
        rates[size, low] = weight, ratio
    assert set(rates) == {(n, k) for n in (16, 17) for k in range(n + 1)}
    for size, weight, low in [(16, 47351042, 8), (17, 1201102, 0)]:
        assert min((rates[size, k][0], k) for k in range(size + 1)) == (weight, low)
        assert f"0.{weight:09d}" in table
    checked = set()
    for line in mixed.splitlines():
        if line.startswith("mixed "):
            _, low, weight, ratio, passed = line.split()
            assert passed == "True" and rates[16, int(low)] == (int(weight), int(ratio))
            assert int(low) not in checked
            checked.add(int(low))
    assert checked == set(range(17)) and mixed.count("remaining 1/10000") == 17
    multi = list(map(int, re.findall(r"multi (\d+)", mixed)))
    assert len(multi) == 17 and max(multi) == 433917644
    print("Checked 96 mean bounds, 6 table rows, 35 red cases and 17 extensions.")


def check_lower(rows, probabilities):
    """Match the all-residue tables with the program outputs and constants."""
    src = (ROOT / "Whole.py").read_text(encoding="utf-8-sig")
    inputs = ast.literal_eval(next(node.value for node in ast.parse(src).body
        if isinstance(node, ast.Assign) and node.targets[0].id == "CERT"))
    src = (ROOT / "SmallInputs.py").read_text(encoding="utf-8-sig")
    baseline = ast.literal_eval(next(node.value for node in ast.parse(src).body
        if isinstance(node, ast.Assign) and node.targets[0].id == "ROWS"))
    table = (ROOT / (NAME + ".tex")).read_text(encoding="utf-8")
    assert set(inputs) == {16, 17, 18}
    for k, (size, pi, gamma, beta, hp) in inputs.items():
        (gram,) = re.findall(rf"^Gram {k} \[\s*(\d+)\s+(\d+)\s+(\d+)\]", rows, re.M)
        g, p, b = map(int, gram)
        assert all(0 < r <= 1000*cap for r, cap in [(g, gamma), (p, pi), (b, beta)])
        (moment,) = re.findall(rf"^Parity {k} (\d+) ", rows, re.M)
        assert 0 < int(moment) <= hp*1000
        assert Fraction(baseline[k][2])**2 <= 2*hp
        body = " & ".join(map(str, (k, p, g, b, pi, gamma, beta, hp)))
        assert body + r"\\" in table, k
        (line,) = re.findall(rf"^{k} (\[.+\])$", probabilities, re.M)
        w = ast.literal_eval(line)
        assert len(w) == size and all(0 < x <= 10**9 for x in w)
        count = f"{2**(k-1):,}".replace(",", r"\,")
        m = f"{baseline[k][0]:,}".replace(",", r"\,")
        assert f"{k} & {count} & {m} & {size} & 0.{w[-1]:09d}" + r"\\" in table
    (plain,) = re.findall(r"^18 without parity (\[.+\])$", probabilities, re.M)
    plain = ast.literal_eval(plain)
    assert len(plain) == 13 and plain[-1] == 117094 and "0.000117094" in table
    print("Checked all-residue tables and the 13-row bound without parity.")


def check_reserve(shift, extension):
    """Independently count eligible targets, then compare the printed bounds."""
    table = (ROOT / (NAME + ".tex")).read_text(encoding="utf-8")
    assert "fixed point arrays match" in shift
    (output,) = re.findall(r"^shifted upper, 10\^-12 (\[.*\])$", shift, re.M)
    maxima = ast.literal_eval(output)
    assert len(maxima) == 2
    for (value, target), bound in zip(maxima, (1363, 1440)):
        assert 0 < value <= 10000*bound and 2**19 <= target < 2**20
        assert f"{bound // 100}.{bound % 100:02d}" in table
    n = 2**19
    for residue in (1, 2):
        targets = range(n+2*(2*(residue-n)%3), 2*n, 6)
        assert all(t % 3 == residue for t in targets)
        v = len(targets)
        def good(t):
            q = t-3
            return q >= n and all(q % i for i in range(3, isqrt(q)+1, 2))
        b = sum(good(t) for t in targets)
        row = [str(residue), str(v), str(b)]
        for size in (17, 18):
            num = comb(v, size)
            fraction = (num - comb(v-b, size)) * 10**8 // num
            assert f"{residue} {size} {b} {v} {fraction}" in extension.splitlines()
            row.append("$" + f"{fraction // 10**6}.{fraction % 10**6:06d}" + r"\%$")
        assert " & ".join(row) + r"\\" in table
    rates = {}
    for line in extension.splitlines():
        if re.fullmatch(r"1[67] \d+ \d+ \d+", line):
            n, low, prob, _ = map(int, line.split())
            assert (n, low) not in rates
            rates[n, low] = prob
    assert set(rates) == {(n,k) for n in (16,17) for k in range(n+1)}
    for n in (16, 17):
        w = min(rates[n, k] for k in range(n+1))
        assert f"0.{w:09d}" in table
    assert extension.count("remaining 1/10000") == 17
    print("Checked the reserved pair thresholds, 35 row cases, and four subset proportions.")


def check_four(checked, trace):
    """Check the four-row average and the final probability, using exact arithmetic."""
    text = (ROOT / (NAME + ".tex")).read_text(encoding="utf-8")
    (row,) = re.findall(r"^rows (\d+) off-center x 1000 (\d+) R x 10\^6 (\d+)$", checked, re.M)
    count, off, peak = map(int, row)
    assert (count, off, peak) == (87381, 511802, 29947474)
    assert off <= 512000 and peak <= 30*10**6
    K, G = 474, 89
    nonzero = 512 + Fraction(K*K*G + G*G*K, 10**6)
    assert (8*601+28*nonzero)/36 <= 551
    values = re.findall(r"^red (\d+) (\d+) (\d+)$", trace, re.M)
    assert len(values) == 18
    scale = 10**9
    w = scale
    for step, row in enumerate(values, 1):
        i, result, cost = map(int, row)
        assert i == step and 0 < cost < scale
        w = w*(scale-cost)//scale
        assert result == w
    (bound,) = re.findall(r"^mixed \d+ combined lower billionths (\d+)$", trace, re.M)
    assert w//25 == int(bound) == 447051
    assert f"0.{w:09d}" in text and f"0.{w//25:09d}" in text
    print("Checked the four-row average, 18 steps, and the full conditional lower bound.")


def check_terminal(joint, upper):
    """Check the stated intervals, the 19 updates and the six lower-band results."""
    text = (ROOT / (NAME + ".tex")).read_text(encoding="utf-8")
    rows = re.findall(r"^all red (\d+) (\d+) (\d+)$", joint, re.M)
    assert len(rows) == 19
    scale = 10**9
    w = scale
    for step, row in enumerate(rows, 1):
        i, weight, cost = map(int, row)
        assert i == step and 0 < cost < scale
        w = w*(scale-cost)//scale
        assert w == weight > 0
    assert w == 387033 and cost == 988856758 and f"0.{w:09d}" in text
    data = [tuple(map(int, r.split())) for r in upper.splitlines() if r.strip()]
    assert len(data) == 6
    rates = {(k, size): weight for k, size, weight in data}
    for k, h, l in [(16, 512, 9), (17, 1024, 11), (18, 1024, 14), (19, 3072, 18)]:
        n = 1 << k
        start = 2*n-2*h
        assert 2*start-(2*n-2) >= 3*n//2
        if k == 19:
            assert f"[{start},{2*n})" in text
            assert all(sum(x%3 == r for x in range(start, 2*n, 2)) == 1024 for r in range(3))
            continue
        a, b = rates[k, l], rates[k, l+1]
        assert 0 < min(a, b) <= max(a, b) <= scale
        fields = [str(k), str(l), f"0.{a:09d}", str(h), str(l+1), f"0.{b:09d}"]
        line = r"\s*&\s*".join(map(re.escape, fields))
        assert re.search("^" + line + r"\\\\$", text, re.M), k
    print("Checked four terminal intervals, 19 same-residue updates and six lower-band bounds.")
