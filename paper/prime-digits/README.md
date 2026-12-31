# Congruent digits in Goldbach representations and rough Chen pairs in moving intervals

lfalive · [Second edition](https://github.com/lfalive/math-papers/blob/dc7291155de1b5926e2548a16a8c4dbee171270c/paper/prime-digits/paper.pdf) · [First PDF](https://github.com/lfalive/math-papers/blob/e6264cf92d4f803316c9bf9aec4519ee41640a50/paper/prime-digits/paper.pdf) · [中文说明](README.zh.md) · [Source](paper.tex) · [Citation](CITATION.cff) · [History](../../VERSIONS.md#prime-digits)

First draft, first public release and first preprint on 30 December 2026. The second edition of 1 January 2027 adds Sections 21–29. Dates use UTC+08. This preprint has not been peer reviewed.

## Choosing which bits to read

Let $X=2^k$, $L=\log X$ and $N\in[X,2X)$ be even. Take $p$ odd in $[X/8,X/4)$ and write $q=N-p$. [Theorem 10](paper.pdf#page=58) allows any $s\le 10^{-18}k$ positions among $1,\ldots,k-4$ in $p$ to be fixed to arbitrary bits. This replaces the square root scale of Theorem 9 by a fixed positive proportion. The very small constant is asymptotic and there is no effective starting point.

Write $m=X2^{-s-4}$ for the number of odd candidates and $S_o(N)$ for the odd factor of the binary Goldbach singular series. The same exceptional set in each line works for all choices of positions and values.

| Requirement on $p,q$ | Count | Number of excluded targets |
| --- | --- | --- |
| $p$ prime, $q$ prime or a squarefree semiprime, coprime to $N$, with least factor above $N^{27/160}$ | $\gg m/L^2$ | None for large $k$ |
| Both prime | $(4+o(1))S_o(N)m/L^2$ | $O_A(X/L^A)$ for every $A>0$ |
| Both prime, retaining a possible real zero | $\gg E^{-\epsilon}S_o(N)m/L^2$ | $O(XE^{-1/300})$ |

The last line uses fixed $0<\theta<1/4$, $E=\exp(L^\theta)$ and any fixed $\epsilon>0$. Its exceptional set differs from that in the preceding line. [Corollary 11](paper.pdf#page=59) permits adaptive tests on both summands. Put $r=\lfloor10^{-18}k\rfloor$. With at most $r/16$ reads and acceptance probability at least $2^{-r/4}$ among the odd candidates before any bit is fixed, use the actual number of accepted candidates for $m$. [Section 28](paper.pdf#page=90) proves this by scanning down to the first differing bit when a subtraction needs a borrow.

## Two bases in a single selection

Write $p_n+q_n=2n$. [Theorem 1](paper.pdf#page=2) selects both summands for all sufficiently large indices in one sequence. For each $b=2,3$, the last $Cj$ base-$b$ digits of $n$ determine the last $j$ digits of both $p_n$ and $q_n$. Choose one line of this table.

| $C$ | Least factor of $q_n$ | Maximum exclusions per row | Sidon window |
| --- | --- | --- | --- |
| 76 | $>(2n)^{.092}$ | $n^{.973}$ | $n^{.324}$ |
| 500 | $>(2n)^{.15}$ | $n^{.994}$ | $n^{.331}$ |

Every $p_n$ is prime. The second summand is prime with $O(Y\exp(-(\log Y)^{.08}))$ exceptions in $[Y,2Y]$. At an exception we allow the product of two distinct primes. In each indicated window all summands are distinct and their unordered two-term sums are distinct, including doubles. [Theorem 2](paper.pdf#page=3) permits a higher least factor and fewer exceptions with input depth $Cj^2$. The starting points need not be effective. The binary Goldbach conjecture remains open.

## Counting before choosing

For example, the first summands in $2026=239+1787=257+29\cdot61$ both belong to $5\bmod18$. The first pair uses two primes and the second illustrates the permitted alternative. The theorems concern sufficiently large targets.

- [Theorems 3 and 4](paper.pdf#page=4) count rough Chen pairs with a prescribed residue, in moving intervals of length $N^{.973}$ or longer. At the origin $N^{125/132}$ suffices. Longer intervals permit higher roughness thresholds.
- [Theorems 5 and 6](paper.pdf#page=6) allow larger moduli, in particular $2^i3^j\le N^{.0267}$ for intervals in a fixed proportional interior. [Proposition 7](paper.pdf#page=34) recovers prime pairs outside exceptional sets. [Section 14](paper.pdf#page=37) explains how random digits avoid paying for all the residue pairs at once.
- [Corollary 8](paper.pdf#page=42) applies the interval criterion in [Prime midpoints](../prime-midpoints/README.md). This application uses the additional short interval input cited there.
- [Theorem 9](paper.pdf#page=44) permits prescribing $c\sqrt{k/\log k}$ arbitrary free binary digits of $p$ for every large even target in $[2^k,2^{k+1})$, with $p\in[2^{k-3},2^{k-2})$ and a rough prime or semiprime complement. Outside a small exceptional set the two-prime conclusion holds simultaneously for all prescriptions of at most $c\sqrt{k}/\log k$ digits.

## Verification

[Section 20](paper.pdf#page=55) and [Section 29](paper.pdf#page=92) delimit the checks. The [twelve Lean modules](checks/) cover finite counting, exponent inequalities, spacing and the abstract construction under supply hypotheses. Two modules added in the second edition prove the bit comparison and moment and tail bounds on an abstract scan tree. All 34 axiom reports and 12 individual kernel replays passed with standard axioms only. The analytic estimates, the applications to primes and the conversion of queries to trees are paper arguments. The first three Python programs bound the sieve constants by directed integer arithmetic. The fourth tests finite identities and reading rules on small inputs.

Use Python 3.10 or later, Lean 4.36.0 and the pinned Mathlib from the repository root.

~~~sh
python -B paper/prime-digits/checks/verify.py
python -B paper/prime-digits/checks/short.py
python -B paper/prime-digits/checks/hybrid.py
python -B paper/prime-digits/checks/digits.py
lake env python -B paper/prime-digits/checks/Replay.py --replay --kernel
cd paper/prime-digits
tectonic paper.tex
~~~

The author used OpenAI Codex for mathematical development, writing, code and verification.
