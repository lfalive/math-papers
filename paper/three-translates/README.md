# Three translates with small quadratic overlap

lfalive · [Preprint](https://github.com/lfalive/math-papers/blob/edee57acba370b5d304e80c2c3cb6d3f1dd99203/paper/three-translates/paper.pdf) · [中文说明](README.zh.md) · [LaTeX](paper.tex) · [Proofs and checks](checks/) · [Citation](CITATION.cff) · [History](../../VERSIONS.md#three-translates)

The first draft and first public preprint date to 1 January 2027 (UTC+08). This preprint has not been peer reviewed.

## Why three shifts suffice

Let $g$ be a finitely supported function on the integers taking values in $[0,1]$. Write $M=\sum_x g(x)$ and $\tau_a g(x)=g(x-a)$. For an integer $T\ge1$ and $M\ge75T/4$, [Theorem 1](paper.pdf#page=1) gives $0\le u\le t\le T$ with

$$
\left\|\tfrac13g+\tfrac16\tau_u g+\tfrac12\tau_t g\right\|_2^2
\le M-\tfrac T2-\tfrac7{18}(M-\|g\|_2^2).
$$

For an interval of length $M$ no probability distribution of shifts in $[0,T]$ can save more than $T/2$. For other sets, two shifts can fail even at arbitrarily large $M/T$, as follows from [Konyagin and Lev](https://doi.org/10.1007/s11856-010-0029-6). The proof averages over a short group of shifts, with its length determined by how little mass a single shift loses. [Section 2](paper.pdf#page=2) also gives the real-line version.

## A prescribed number of distinct shifts

[Theorem 4](paper.pdf#page=4) applies the inequality to clipped sliding counts of $B$. It gives exactly $W$ distinct shifts in $[0,T+W)$ with an upper bound for

$$
F(B,A)=\sum_{a,a'\in A,\ a\ne a'} |(B+a)\cap(B+a')|.
$$

[Theorem 5](paper.pdf#page=5) gives the sharp asymptotic worst-case value of the minimum of $NF(B,A)/(|A|Y)^2$. Assume $N\log N=o(Y^2)$, $Y=o(N)$, $B\subset[0,N)$, $|B|\le bY$ and $|B\cap J|\le(c|J|/N+o(1))Y$ uniformly over intervals. If $0<b\le c$ and $0<\theta\le4b/(75c)$, the value is $cb-\theta c^2/2$ for $k\to\infty$ distinct shifts in $[0,\theta N]$ with $k=o(N)$. The value is unchanged if the shifts must form a Sidon set and $k^3=o(N)$.

## A conditional application to rough composites

[Corollary 6](paper.pdf#page=6) uses two explicit interval bounds. For $N\ge10^{12}$ and $Y\ge4\cdot10^6$, these hypotheses give normalized cost at most **13.496734**, or at most **10** if $|B|\le2.733578Y$. [Section 5](paper.pdf#page=7) shows why the latter threshold cannot reach $2.733594$ using only those hypotheses. Its sharpness examples are constructed sets.

In the arithmetic application $N$ is even, $Y$ is the binary Goldbach main term, and $B$ consists of composites $m$ with least prime factor at least $N^{50/309}$ and $N-m$ prime. The cited route to the interval bounds [uses Dirichlet GRH](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/133b0fd6fb5b3285b5bdd7ed7fb04e57d9f34391/lean/Conjectures/Goldbach/RoughShiftUniformCost/Part021.lean#L9). The mass bound for cost 10 remains open. The [earlier numerical bounds](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/133b0fd6fb5b3285b5bdd7ed7fb04e57d9f34391/lean/Conjectures/Goldbach/RoughShiftUniformCost/Part034.lean#L177) also constrained the shifts to two outer bands. Here they may range throughout $[0,N/100]$.

## Verification

[Section 6](paper.pdf#page=8) describes the 19 Lean modules. They prove the discrete choice in [TrSlope](checks/TrSlope.lean), the fixed-size estimate in [TrFixed](checks/TrFixed.lean) and the finite specialization given interval counts in [TrSharp](checks/TrSharp.lean), as well as the alternative fixed-endpoint estimate. All 75 axiom reports used only standard axioms and each module passed kernel replay. The continuous extension, sharpness and asymptotic result are paper arguments. The sieve inputs and the additional arithmetic extraction of a Sidon subset are external.

Use Python 3.10 or later and the Lean 4.36.0 toolchain and Mathlib revision pinned at the repository root. [Examples.py](checks/Examples.py) tests ten block constructions, 13,300 selections and the rational bounds. From the root run

~~~sh
python -B paper/three-translates/checks/Examples.py
lake env python -B paper/three-translates/checks/Replay.py --replay --kernel
cd paper/three-translates
tectonic paper.tex
~~~

The author used OpenAI Codex for mathematical development, writing, code and verification.
