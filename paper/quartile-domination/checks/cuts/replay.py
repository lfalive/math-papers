"""Rebuild the small-quartile certificates. Run with Python 3.10+."""
from math import comb
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run without -O")
root = Path(__file__).resolve().parent

def main():
    # Sole equality case left by the maximum-cut bound when q=3.
    fail = 2 * sum(comb(23 - d, 8) + d * comb(23 - d, 7) for d in range(1, 13))
    assert fail == 4244878 < 6 * comb(24, 8) == 6 * 735471
    print("q=3 admissible sample bound verified.", flush=True)
    for step in ("Small", "Four", "Five", "Dense", "Six", "Reserve"):
        subprocess.run([sys.executable, "-B", str(root / ("Check" + step + ".py"))],
                       cwd=root, check=True)
    subprocess.run([sys.executable, "-B", str(root / "VerifyMarked4.py")],
                   cwd=root, check=True)
    print("All low-quartile checks passed.")

if __name__ == "__main__":
    main()
