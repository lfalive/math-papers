"""Exact fractions for the union of the S7, S8 and S9 compositions."""
from CheckTen import cases, size, profiles, comb
from CheckProfiles import CASES as PURE
from CheckCross import CASES as MIXED


def check():
    extra = [(10, 0, 0), (10, 1, 0), (10, 2, 0), *PURE, *MIXED]
    assert len(extra) == len(set(extra)) == 43
    for n, count, total, floor in (
        (10, 36, 36, 10000000000), (11, 40, 42, 9998648771),
        (12, 40, 49, 9915150938), (13, 32, 56, 8828705489)
    ):
        base = set(cases(16, n)) if n != 13 else set()
        added = {p for p in extra if sum(p) == n}
        selected = base | added
        all_cases = set(profiles(n))
        assert not base & added
        assert selected <= all_cases and len(selected) == count
        assert len(all_cases) == total
        covered = sum(size(16, p) for p in selected)
        denom = comb(32768, n)
        assert denom == sum(size(16, p) for p in all_cases)
        assert covered*10**10//denom == floor
        print(n, count, total, covered, denom, floor)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check()
