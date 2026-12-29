# Goldbach asymptotics along sparse shifts and sharp medians for powers

lfalive · [First PDF](https://github.com/lfalive/math-papers/blob/6c1967372211e25b7ed42de53e836338911a3b23/paper/power-shifts/paper.pdf) · [中文说明](README.zh.md) · [Source](paper.tex) · [Citation](CITATION.cff) · [History](../../VERSIONS.md#power-shifts)

First draft, first public release and first preprint on 30 December 2026 (UTC+08). This research preprint has not been peer reviewed.

## Prime counts along a thin sample

Write $R(m)$ for the ordered prime pairs with sum $2m$. Given **any large centre** $n$, fixed $\theta>0$ and $n^{8/33+\varepsilon}\le J^\theta\le n$, consider

$$
m=n\pm \lfloor j^\theta\rfloor,\qquad 1\le j\le J,\qquad m>0.
$$

The [full singular series formula](paper.pdf#page=4) has mean absolute error $O_A(n/\log^A n)$ for every fixed $A>0$. It also holds on any subset of indices of at least inverse logarithmic density.

[Theorem 1](paper.pdf#page=2) gives a sample criterion. Draw an integer from an arbitrary distribution supported in $[1,X]$ within an interval of length $X^{8/33+\varepsilon}\le H\le X$. For some fixed $s$, require that two independent sums of $s$ draws coincide with probability at most $(\log X)^C/H$. The error then has mean $O_A(X/\log^A X)$. [Corollary 2](paper.pdf#page=3) includes moving real polynomials and smooth functions under derivative bounds, with arbitrary perturbations of logarithmic size. The main external input is [Matomäki, Radziwiłł and Tao, Theorem 1.3(i)](https://arxiv.org/pdf/1707.01315v3#page=8).

## A sharp comparison

Fix an integer $d\ge2$ and assume $n^{8/33+\varepsilon}\le J^d\le n^{1-\varepsilon}$. [Theorem 3](paper.pdf#page=5) determines the lower median of $R(n\pm j^d)$ from the local root counts. The optimal upper factor $M_d$ is the median of

$$
\prod_{p>2}\left(\frac{p-1}{p-2}\right)^{E_p},\qquad
\Pr(E_p=1)=\frac{\gcd(d,p-1)}p
$$

for independent Bernoulli variables indexed by the odd primes. [Theorem 4](paper.pdf#page=6) bounds the sample median by $M_d\exp(-(\log X)^{-D})R(n)$ for both signs and all allowed $J$, outside $O_{A,D}(X/\log^A X)$ centres $X<n\le2X$, for all fixed $A,D>0$. Any smaller constant fails on a positive lower density of centres. This leaves exceptional centres and the binary Goldbach conjecture open.

## Verification

* [Sections 8 and 9](paper.pdf#page=30) separate the external arithmetic, analytic proof and finite formalization.
* [Median.py](checks/Median.py) uses outward integer bounds and a rigorous random tail estimate to get $2.14684358<M_2<2.14684418$. It uses NumPy with signed 64-bit arrays, tested on 2.5.3. Allow about 2 GB of free memory.
* [Exact.py](checks/Exact.py) uses the Python standard library for a separate enclosure $2.146<M_2<2.155$ and 3,030 finite comparisons.
* [Thirteen Lean modules](checks/) check finite moment inequalities, a square difference bound, prime counts and sufficient conditions for majority statements. The 31 axiom reports use only standard Lean axioms and all modules were individually replayed. The correlation input, limits and numerical enclosure are outside Lean.

From the repository root, with Python 3, Lean 4.36.0 and the pinned Mathlib, run the following commands. The second Python command performs the larger numerical calculation.

~~~sh
python -B paper/power-shifts/checks/Exact.py
python -B paper/power-shifts/checks/Median.py
lake env python -B paper/power-shifts/checks/Replay.py --replay --kernel
cd paper/power-shifts
tectonic paper.tex
~~~

The author used OpenAI Codex for mathematical development, writing, code and verification.
