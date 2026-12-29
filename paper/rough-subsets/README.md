# Goldbach counts in dense prime subsets at logarithmic exceptional scales

lfalive · [First PDF](https://github.com/lfalive/math-papers/blob/e21886e87e81cf871f1b11fc6620b838386f048d/paper/rough-subsets/paper.pdf) · [中文说明](README.zh.md) · [Source](paper.tex) · [Citation](CITATION.cff) · [History](../../VERSIONS.md#rough-subsets)

First draft, first public release and first preprint on 30 December 2026 (UTC+08). This research preprint has not been peer reviewed.

## How many even targets can a prime set miss?

Let $L=\log X$, $z=\log L$, $w=z^\alpha$ for fixed $0<\alpha<1$, and $W=\prod_{p\le w}p$. In every reduced class modulo $W$ require a set to contain at least proportion $\eta$ of the primes up to $y$ for each $X\le y\le 2X$. The set can change with $X$.

* If $\eta>1-\alpha/2$, fewer than $X/L^a$ even targets in $[X,2X]$ can be missed as sums of two members, for each fixed $a>0$ and sufficiently large $X$.
* If $\eta<1-\alpha/2$, at least that many misses are possible.
* At equality, coverage with fewer than that many misses holds for $a<1$. For $a>1$ an example gives that many misses. At $a=1$ a **single fixed set** misses at least that many on infinitely many scales.

[Theorem 1](paper.pdf#page=2) counts ordered pairs with the two primes in possibly different sets of densities $\eta_1,\eta_2$. Normalize by $n/L^2$ times the binary singular series through $w$. The least possible $\lceil X/L^a\rceil$-th smallest normalized count is, for $b=\log z$,

$$
\max\left(0,1-\frac{2-\eta_1-\eta_2}{\alpha}\left(1+\frac{\log a}{b}\right)\right)
+O\left(\frac{(\log b)^2}{b^2}\right).
$$

The proof uses [relative entropy of target residues](paper.pdf#page=17) and a [matching construction by deleting residue classes](paper.pdf#page=25). The result concerns a growing modulus and a finite scale. [Page 7](paper.pdf#page=7) compares theorems about density in every fixed reduced class.

## The critical rank for fixed sets

[Sections 7.1 and 7.2](paper.pdf#page=28) use [Diamond and Pintz's oscillation theorem](https://www.numdam.org/article/JTNB_2009__21_3_523_0.pdf#page=3). At $\eta_1+\eta_2=2-\alpha$, one pair of sets suffices for all scales, with the lower density bounds holding at every sufficiently large scale and actual proportions tending to the prescribed densities in every fixed reduced class. For each fixed $K>0$ and infinitely many powers of two $X$ the number of misses is at least

$
\frac X L\exp\left(\sum_{p\le w}\log p+Kz^{1-\alpha/2}\right).
$

The sets can be identical if the densities are equal. One set can also be **all primes** when the other has relative density $1-\alpha$. The proof in this case uses [a variance estimate](paper.pdf#page=35) to control short prefixes and reserves an extra modulus for each of the smallest primes. Whether every sufficiently large scale allows $X/L$ misses at the threshold remains open.

## Other results

[Theorem 2](paper.pdf#page=4) changes the cutoff to $w=c z$. It gives two terms for the extreme quantiles of the prime complement count of an arbitrary positive proportion of the primes in a single class. The second term disappears when the entire class is retained.

[Theorem 3](paper.pdf#page=5) treats arbitrary subsets of sifted linear tuples, subject to the indicated size and least factor conditions. It uses the [correlation estimate](../power-shifts/paper.pdf#page=8) for short ranges and the [Fourier estimate on progressions](../prime-grids/paper.pdf#page=19) for large steps. The first two theorems require only classical prime estimates.

[Theorem 4](paper.pdf#page=6) combines this with [Maynard's argument](https://compositio.nl/Content/prize2018_maynard.pdf#page=9). Except for $O_a(X/L^a)$ even targets, two pairs of primes cover all cuts in any fixed integer base away from a bounded number at either end. Exchanging the remainders gives two primes, each with a prime complement to the target. The statement covers general divisibility chains supported on a fixed finite set of primes. [Section 10](paper.pdf#page=52) gives a stronger count at individual widths.

The results are unconditional. The exceptional sets remain and the binary Goldbach conjecture is open.

## Checks

The [three Lean files](checks/) verify an abstract oscillation argument, the exchange identity for all intermediate divisors and a sufficient inequality for a rectangle in a finite array. All passed kernel replay. The six axiom reports use only standard Lean axioms. [Exact.py](checks/Exact.py) runs 70,568 small tests with integer and rational arithmetic. All analytic estimates and the sharpness proofs are on paper.

From the repository root, with Lean 4.36.0, the pinned Mathlib and Python 3.10 or later, run

~~~sh
python -B paper/rough-subsets/checks/Exact.py
lake env python -B paper/rough-subsets/checks/Replay.py --replay --kernel
cd paper/rough-subsets
tectonic paper.tex
~~~

The author used OpenAI Codex for mathematical development, writing, code and verification.
