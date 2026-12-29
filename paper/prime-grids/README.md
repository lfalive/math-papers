# Goldbach sums in individual progressions up to the two-thirds range

lfalive · [First PDF](https://github.com/lfalive/math-papers/blob/c42b62fb3d1e6c4b4010218ce7687dee74e5f477/paper/prime-grids/paper.pdf) · [中文说明](README.zh.md) · [Source](paper.tex) · [Citation](CITATION.cff) · [History](../../VERSIONS.md#prime-grids)

First draft, first public release and first preprint on 30 December 2026 (UTC+08). This preprint has not been peer reviewed.

## One modulus, two averages

Write $n=p+p'$ with primes in fixed positive intervals $XI,XJ$. Fix $B\le X^{2/3-\varepsilon}$ and restrict $p$ to $b\bmod B$ with $b,n-b$ both units. Set $R=X/B$ and $\lambda=\varphi(B)/B$. Weight each representation by $\log p\log p'$ and multiply the sum by $\lambda^2/R$. Its main term is

$$
|I\cap(n/X-J)|\prod_{\ell\nmid B}\frac{1-\nu_\ell(n)/\ell}{(1-1/\ell)^2}.
$$

Here the product is over primes and $\nu_\ell(n)$ is 1 if $\ell\mid n$ and 2 otherwise. [Theorem 1](paper.pdf#page=3) bounds the sum of squared errors over even targets and compatible residues by $O_A(\varphi(B)^2 R/(\log X)^A)$ for every fixed $A>0$.

* The bound holds for **each** $B$ whose product of distinct prime factors is at most a fixed power of $\log X$. Powers of two are one example.
* With unrestricted prime factors, the normalized estimate holds on average over every dyadic block in range. It holds for each $B$ under the generalized Riemann hypothesis for Dirichlet $L$-functions.
* [Section 4](paper.pdf#page=12) treats all such moduli on minor arcs. [Lemma 4](paper.pdf#page=16) groups rational approximations at the $B$ shifted frequencies by the gcd of denominator and modulus. [Section 3](paper.pdf#page=6) explains the role of the radical on the major arcs.

This gives no uniform bound for a prescribed target or a single prescribed residue in the growing-modulus range. [Page 5](paper.pdf#page=5) compares the quantifiers with previous work.

## Two consequences

[Theorem 6](paper.pdf#page=27) allows $\log\operatorname{rad}B\le\log X/(\log\log X)^2$ by retaining the contribution from a possible real zero. [Corollary 7](paper.pdf#page=28) characterizes the two real zero conditions equivalent to omitting this contribution at different error scales. The zero conditions remain open.

For $X,B$ powers of two, use the quotient and remainder of $p$ by $B$ as high and low labels. When $X^{8/33+\varepsilon}\le B\le X^{2/3-\varepsilon}$, [Theorem 8](paper.pdf#page=31) shows that outside $O_A(X/(\log X)^A)$ even targets, small deletions on the two sides leave every label with the predicted weighted degree. The same retained labels work simultaneously for every even shift up to a fixed power of the logarithm, in either direction.

## Verification

[Section 9](paper.pdf#page=38) describes the checks. The prime estimates, Fourier decomposition, asymptotics and equivalences are proofs on paper. [Nine Lean modules](checks/) cover the finite denominator bound and graph statements under their explicit hypotheses. All nine passed individual kernel replay. The 26 axiom reports use only the standard three axioms. [Exact.py](checks/Exact.py) checks 2,970 primitive projections, 4,767 complete-period diagonal identities and 3,584 shifted-denominator inequalities independently.

Run from the repository root with Python 3 and this repository's Lean 4.36.0 environment.

~~~sh
python -B paper/prime-grids/checks/Exact.py
lake env python -B paper/prime-grids/checks/Replay.py --replay --kernel
cd paper/prime-grids
tectonic paper.tex
~~~

The author used OpenAI Codex for mathematical development, writing, code and verification.
