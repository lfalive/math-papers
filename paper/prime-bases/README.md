# Prime partners for unique sums in sparse additive bases

lfalive · [First PDF](https://github.com/lfalive/math-papers/blob/1776473a366ad3bc12e932f6f06b18d3dfe29201/paper/prime-bases/paper.pdf) · [中文说明](README.zh.md) · [Source](paper.tex) · [Citation](CITATION.cff) · [History](../../VERSIONS.md#prime-bases)

First draft, first public release and first preprint on 30 December 2026 (UTC+08). This research preprint has not been peer reviewed.

## Shared prime partners in every large dyadic interval

Consider the odd primes and the products $rs$ of two distinct odd primes with $r<s$ and $r\ge(rs)^{1/8}$. [Theorem 1](paper.pdf#page=2) extracts a subset $B$ with $B(X)\asymp\sqrt{X\log X}$, preserving every sum of two elements and any prescribed finite prefix. Every sufficiently large even integer is a sum of two elements of $B$, at least one prime.

For each sufficiently large $N=2^j$ there is a prime $q\in B$ for which $q+p$ lies in $(N,2N)$ and has a **unique unordered representation** simultaneously for all $p\in B$ through $\eta N/\log^2 N$. A further $\lfloor\sqrt N/\log^3 N\rfloor$ distinct primes each do the same for all $p\in B$ through $\log^2 N$.

There are $\asymp\sqrt{X/\log X}$ unique even sums up to $X$. At every other sufficiently large even $n$, the number of representations is comparable to

$$
\log n\prod_{\substack{\ell\mid n\\\ell>2\text{ prime}}}\frac{\ell-1}{\ell-2}.
$$

[Theorem 2](paper.pdf#page=3) replaces the two partner ranges by an exact prescription. For any positive integers $d_j\to\infty$ with $d_j=o(\sqrt{2^j/j})$, a set of the same size can have exactly $d_j$ unique even sums in each sufficiently large $(2^j,2^{j+1}]$. They share a single prime partner. The other large even integers obey the same two-sided multiplicity estimate.

## Inputs and restrictions

* [Pages 6–7](paper.pdf#page=6) extract the needed rough pairs from the sieve estimates of Bordignon, Johnston and Starichkova in their proof of Chen's theorem. [Page 4](paper.pdf#page=4) compares minimality and strong minimality.
* [Corollary 5](paper.pdf#page=30) bounds the number of retained composite summands in terms of a weak-representation exception count. [Theorem 6](paper.pdf#page=32) restricts the whole set to primes under two explicit hypotheses, an exceptional-set estimate and the existence of one pair with both summands sufficiently large on each exceptional row. [Pages 36–37](paper.pdf#page=36) treat an external numerical estimate as a hypothesis. Its public Lean statement takes a Dirichlet zero assumption. The binary Goldbach conjecture remains open.
* [Theorem 7](paper.pdf#page=38) works with arbitrary ambient sets and no sieve input. It gives one shared partner per large interval for every fixed initial segment, under either a central or a full representation growth hypothesis.

## Checks

[Section 9](paper.pdf#page=45) separates the formal and paper results. The [27 Lean modules](checks/) prove Theorem 7, a qualitative version of Theorem 6 under its stated inputs, and the ordered dyadic conversion with an arbitrarily small exponent loss. The 46 axiom reports use only the standard three axioms. All 27 modules passed separate kernel replay. The sparse constructions, sieve arguments and quantitative multiplicity estimates are proofs on paper.

[Exact.py](checks/Exact.py) checks 441 two-bit couplings, 2,700 sieve weight identities and 61,440 finite designation tests. Run from the repository root with Python 3 and this repository's Lean 4.36.0 environment.

~~~sh
python -B paper/prime-bases/checks/Exact.py
lake env python -B paper/prime-bases/checks/Replay.py --replay --kernel
cd paper/prime-bases
tectonic paper.tex
~~~

The author used OpenAI Codex for mathematical development, writing, code and verification.
