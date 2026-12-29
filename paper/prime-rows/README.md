# Low-rank approximation of Goldbach rows

lfalive · [First PDF](https://github.com/lfalive/math-papers/blob/c35759d179ca205bd23ca9b294e9e1c16a8f0b5b/paper/prime-rows/paper.pdf) · [中文说明](README.zh.md) · [Source](paper.tex) · [Citation](CITATION.cff) · [Versions](../../VERSIONS.md#prime-rows)

The first draft, first public release and first preprint date to 30 December 2026 (UTC+08). This preprint has not been peer reviewed.

## How many functions does one need?

Let $P,Q$ be sets of primes up to $X$, both of size comparable to $X/\log X$. For each sum $n$ make a row indexed by $p\in P$ with entry $1_Q(n-p)$. Keep any collection of rows accounting for a fixed positive fraction of the ordered pairs. Let $\sigma_j$ be the singular values of this matrix in decreasing order.

[Theorem 1](paper.pdf#page=2) gives, for every $1\le d\le\#P$,

$$
\frac{\sigma_1^2+\cdots+\sigma_d^2}{\sum_j \sigma_j^2}
\asymp \frac{\log(2d)}{\log X}.
$$

This fraction measures how much squared error can be removed by using $d$ common functions of $p$, with coefficients chosen separately for each row. The lower bound uses one [explicit space](paper.pdf#page=6) depending only on $P,d$ for all such $Q$ and all target sets. Theorem 2 includes smaller collections with bounds in terms of their number of pairs.

[Corollaries 4 and 5](paper.pdf#page=8) give restrictions on separable approximation and on functions nonpositive outside a row's support. The argument leaves open lower bounds for individual targets.

## Verification

The proof uses [Ramaré's restriction theorem](https://doi.org/10.1007/s11856-023-2586-5) twice and the [additive large sieve](https://doi.org/10.1112/S0025579300004708). Both are external inputs. The [six Lean files](lean/) verify the combination of two subset estimates and the finite primitive-root calculations including the divisor error. The lower bound assumes the relevant large sieve inequality after projection. The analytic inputs, projection, harmonic estimate and final deductions are paper arguments.

[Exact.py](checks/Exact.py) checks 148 small choices of target set and dimension using rational arithmetic. For each modulus it uses indicators of residue classes to span the periodic part. Summing over reduced frequencies uses Ramanujan sums.

With the pinned Lean version, Mathlib cache and Python 3.10 or later, run from the repository root

```sh
lake env python -B paper/prime-rows/checks/Replay.py --replay
python -B paper/prime-rows/checks/Exact.py
cd paper/prime-rows
tectonic paper.tex
```

OpenAI Codex assisted with the mathematics, formalization, checks and writing.
