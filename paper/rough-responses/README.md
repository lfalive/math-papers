# Real zeros and rough Goldbach representations in arithmetic progressions

lfalive · [First PDF](https://github.com/lfalive/math-papers/blob/066496ca5e6b063c0aa044d28868ce0093a8cbd6/paper/rough-responses/paper.pdf) · [中文说明](README.zh.md) · [Source](paper.tex) · [Citation](CITATION.cff) · [History](../../VERSIONS.md#rough-responses)

First draft, first public release and first preprint on 30 December 2026 (UTC+08). This preprint has not been peer reviewed.

## A progression with a fixed modulus

Count $n=p+x$ with $p$ prime, $bn<x\le cn$, $\Omega(x)=k$ and no prime factor of $x$ at most $n^{1/u}$. Normalize by the usual binary Goldbach scale $Y(n)=\mathfrak S(n)n/\log^2 n$, including its factor at 2. Work in **one prescribed even residue class** modulo an even $D=X^{o(1)}$ and an interval $(X,X+H]$ with $H=X^{1-o(1)}$.

[Theorem 1](paper.pdf#page=3) gives a relative mean square formula with main term

$$
(c-b) A_k(u)\bigl(1-(-1)^k\eta_n\bigr).
$$

The maximum error over the interval endpoints, layers and $u$ in any fixed compact subinterval of $(1,\infty)$ goes inside the mean square. Here $A_k$ is a simplex integral. A possible exceptional primitive real character of conductor $r$ and zero $\beta$ contributes a product of local factors times $X^{-2(1-\beta)}$. [Theorem 2](paper.pdf#page=4) shows that this contribution to the ratio of total counts to total $Y$ vanishes unless $r\mid D$.

## What a bound would imply

Fix $u>2$ and sum all composite layers over the full range of $x$. Write $V(u)=u\omega(u)$ and $R(u)=\rho(u-1)$ for the Buchstab and Dickman profiles. Suppose the limsup of the ratio of totals never exceeds

$$
V(u)-1+\theta(1-R(u)),\qquad 0\le\theta<1.
$$

* On multiples of $D$ this is equivalent to a uniform real zero-free interval $(1-c_*/\log r,1)$ for the primitive odd real characters.
* On all even classes [Theorem 4](paper.pdf#page=21) specifies exactly which further even characters are detected at each tolerance. A lower bound interchanges the two parities.
* [Corollary 5](paper.pdf#page=24) gives equivalent tests on a positive proportion of individual targets, allowing arbitrarily small slack.
* [Section 8](paper.pdf#page=25) gives three tests using the Möbius sum at one cutoff, grouping by the least prime factor and comparing a target with nearby even targets.

These are equivalences. The paper leaves the zero-free intervals themselves and the pointwise Goldbach conjecture open. [Section 3](paper.pdf#page=6) compares previous results, including the local sign from Matomäki and Merikoski and the individual rough layers in Granville's work.

## Checks

[Section 9](paper.pdf#page=28) gives explicit parameters and the verification boundaries. The prime estimates, asymptotic arguments and equivalences are on paper. The [Lean files](checks/) prove the finite complex inequality in Lemma 3, numerical enclosures from delay identities, and implications with explicit errors. They reuse files from [common summands](../common-summands/profile/) and [prime rows](../prime-rows/lean/). All 11 modules passed separate kernel replay. The 20 axiom reports use only the three standard axioms. The separate Python check compares 12,140 finite character sums and verifies rational thresholds.

Run from the repository root using Python 3 and the repository's Lean 4.36.0 environment.

~~~sh
python -B paper/rough-responses/checks/Exact.py
lake env python -B paper/rough-responses/checks/Replay.py --replay --kernel
cd paper/rough-responses
tectonic paper.tex
~~~

The author used OpenAI Codex for mathematical development, writing, code and verification.
