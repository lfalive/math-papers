# Prescribing all Legendre symbols among Goldbach summands

lfalive · [First PDF](https://github.com/lfalive/math-papers/blob/6ac9886340bef64d93cdabd07a4f310083e8d1cd/paper/prime-patterns/paper.pdf) · [中文说明](README.zh.md) · [Source](paper.tex) · [Citation](CITATION.cff) · [History](../../VERSIONS.md#prime-patterns)

First draft, first public release and first preprint on 30 December 2026 (UTC+08). This research preprint has not been peer reviewed.

## How many sign patterns can one even number realize?

Two representations $p+q=y+z$ give six unordered pairs of prime slots. Pick a direction for each pair and request a quadratic residue or nonresidue in that direction. For $n=240240$, the 127 representations with $5000<p\le10000$ and $p\equiv1\bmod4$ already realize [all 64 patterns](paper.pdf#page=72).

[Theorem 1](paper.pdf#page=2) treats up to $s=c\log X$ representations. Every prime slot must be distinct. Allow a preassigned collection of at most $(\log X)^K$ pairs of shifts and scales, with $a$ even, $|a|\le X^\beta$ and $X^\alpha\le Y\le X^\beta$ for fixed $1/15<\alpha\le\beta<1$. Count choices from lists of pairs

$$
p+q=n+a,\qquad Y/2<p\le Y,\qquad p\equiv1\bmod4.
$$

Outside $O_A(X/\log^A X)$ even $n\in[X,2X]$ for each fixed $A>0$, each pattern has count

$$
(1+O(X^{-\eta}))\,2^{-\binom{2s}{2}}\prod_{i=1}^s P_i
$$

with $P_i$ the corresponding list sizes. The same exceptional set covers every pattern and every choice of lists, allowing repeats. Above $\alpha=1/6$ each list size has an explicit main term with arbitrary logarithmic precision. For a single target, partial patterns of bounded logarithmic degree can use [almost every available pair](paper.pdf#page=33).

## Progressions and almost primes

* [Theorems 9 and 10](paper.pdf#page=35) use a pointwise size condition. In a coloured list with small primes $1\bmod8$, nearly every root has many monochromatic three-term progressions with each prescribed sign on that side. For $n\equiv2\bmod8$ prescribe the other side independently. With $\rho=\mathfrak S(n)/\log^2 X$, [the number of differences at a good root](paper.pdf#page=49) is at least a constant times $Y\rho^2$ for each sign choice. One may also require the differences to be bounded multiples of a common step, with a smaller count.
* [Theorem 11](paper.pdf#page=58) adds the same four comparisons between every representation in one group and every representation in another group, with a fixed number of groups.
* [Theorem 12](paper.pdf#page=61) holds for every sufficiently large even $N$. In representations $N=p+q$, allow $q$ to be a prime or a product of two distinct primes. For each pair of prescribed adjacent Jacobi signs there are $\asymp N^2(\mathfrak S(N)/\log^2 N)^3$ monochromatic triples of the indicated kind, with all endpoints pairwise coprime. [Corollary 13](paper.pdf#page=66) permits a polynomial number of simultaneous triples with bounded logarithmic degree of comparison between roots. The [short interval application](paper.pdf#page=69) uses a separate preprint input.

The last conclusions allow composite summands. The binary Goldbach conjecture remains open.

## Verification

[Ten Lean files](checks/) verify finite steps including the insertion induction, block trace bound, translation step, masked matrix bound, double counting, the sign selectors and the six directed Jacobi symbol identities. Clean compilation produced 33 standard-axiom reports and all ten modules were individually replayed. The analytic estimates and theorems combining them are proved on paper. [Exact.py](checks/Exact.py) is a separate finite check of character products, local averages and the example above.

From the repository root using Python 3.10 or later and the pinned Lean 4.36.0 and Mathlib environment, run

~~~sh
python -B paper/prime-patterns/checks/Exact.py
lake env python -B paper/prime-patterns/checks/Replay.py --replay --kernel
cd paper/prime-patterns
tectonic paper.tex
~~~

The author used OpenAI Codex for mathematical development, writing, code and verification.
