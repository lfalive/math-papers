# Oscillations in Kimberling’s complementary sequences A299634, A299635 and A299636

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Integer certificate](checks/certificate.py) · [Lean](lean/) · [中文说明](README.zh.md) · [Versions](../../VERSIONS.md#mex-triple)

## Deviations of both signs on each large scale

Start with $(a_0,b_0,c_0)=(1,2,3)$. At step $n$ take the smallest unused integer at least $2b_{n-1}$ for $a_n$, then the smallest unused positive integer for $b_n$, then their sum for $c_n$. Consider the deviations

$$
a_n-\tfrac{11}3 n,\qquad b_n-\tfrac{11}6 n,\qquad c_n-\tfrac{11}2 n.
$$

[Theorem 1](paper.pdf#page=1) and [Theorem 5](paper.pdf#page=10) quantify the two-sided oscillations in Clark Kimberling’s [A299634](https://oeis.org/A299634), [A299635](https://oeis.org/A299635) and [A299636](https://oeis.org/A299636). The three deviations oscillate together on long blocks.

- Let $2^{-\alpha}+3^{-\alpha}=1$. Each deviation is $O(n^\alpha/(\log n)^\gamma)$ with $\gamma=\alpha/(2\cdot4.116201)>0.0957$ and $0.78788491<\alpha<0.78788492$.
- There is a $\sigma$ with $0.78788279<\sigma<0.787883$ such that, for each $\lambda>1.005$ and all sufficiently large $M$, the interval $[M/\lambda,M]$ contains consecutive blocks of both signs. On one block **all three deviations are at least** $cM^\sigma$, on another **all three are at most** $-cM^\sigma$. Both have length at least $cM^{\sigma/\alpha}$ for a common $c>0$ depending only on $\lambda$. The length exponent exceeds $0.999997$.

**Exact zeros remain open.** A sign change can skip zero. The separate conjectures concerning particular consecutive differences are also outside the claim.

## What changed in v2

[Section 9](Short.tex) lowers the sufficient interval ratio from $9$ to $1.005$. The amplitude and length exponents are unchanged. The new argument extracts the residues of a smoothed Laplace transform. Their frequencies have gaps greater than 2,770. A second triangular average detects a large Fourier coefficient and a smaller mean over a short interval, forcing both signs.

## Earlier proof of unboundedness

**Bibliographic correction, 27 December 2026.** The first PDF missed a [prior Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/21d321ab98407adea6580f4e2d6c0613be961d72/proofs/oeis-a299634.lean) of the [three qualitative statements](https://github.com/lefttosolve2/open-math-agents/blob/21d321ab98407adea6580f4e2d6c0613be961d72/statements/oeis-a299634.lean#L46-L60). The [companion file](https://github.com/lefttosolve2/open-math-agents/blob/8ac22e4b8099151283bad4f7aa8d6a0c796ebd09/proofs/oeis-a299635.lean#L3-L10) credits Robert Leshner. That argument uses the same dilation equation and a complex zero, with a finite check at $T=12{,}288$. I inspected the source without rebuilding that project.

The quantitative results here put all three deviations on the **same blocks**, give both signs on every sufficiently large scale, and specify lower bounds for block length and amplitude. The upper estimate includes a logarithmic saving. The numerical argument for the lower bound uses a separate certificate at $X=960{,}000$. The archived PDF and its date are unchanged.

## The proof and the finite calculation

Write $B(x)$ for the number of terms of $b$ at most $x$. The ordering of $c_j$ and $3b_j$ yields

$$
F(x)=11B(x)-6\lfloor x\rfloor+13/3,\qquad
|F(x)+F(x/2)+F(x/3)|\le9\quad(x\ge1).
$$

A root $s$ of $1+2^{-s}+3^{-s}=0$ with real part $\sigma$ makes the weighted integrals of the three signed terms cancel on their common interval. [Pages 3 to 5](paper.pdf#page=3) turn a lower bound for one integral on a finite interval into blocks of both signs at every large scale. A uniform increment bound supplies the block lengths.

[Pages 6 and 7](paper.pdf#page=6) prove the upper bound. Recursion down to two nearby scales gives opposite signs if the expansion depths have different parity. Comparing the two averages via a variance estimate gives a logarithmic saving. We use [Bondareva, Luchin and Salikhov, Theorem 1](https://www.mathnet.ru/eng/cheb619) for a lower bound on nonzero forms $p\log 2-q\log 3$ with integer coefficients.

- [The certificate](checks/certificate.py) uses integer arithmetic at scale $10^{40}$ and generates the sequence from the definition. It verifies bounds locating the root and sums two integrals over unit intervals at $X=960000$. [Pages 8 and 9](paper.pdf#page=8) prove the error bounds. In the notation of the paper, the test yields $\sigma X^\sigma |I_s(X)|>12$ against an error bound of 9.
- [The separate prefix check](checks/prefix.py) scans positive integers in increasing order using the two possible values of $a_{j+1}$. It checks the exact agreement of all 960,000 entries $3F(0),\dots,3F(X-1)$ with the first program and tests the recurrence. The extrema are $-38687$ and $24997$.

### What the Lean files prove

The [replay](checks/Replay.py) recompiles 27 modules and checks 76 axiom reports.

- [KExist](lean/KExist.lean) constructs the greedy system and proves uniqueness. [KDelay](lean/KDelay.lean) and [KGrowth](lean/KGrowth.lean) give the counting recursion and error bound. [KHolder](lean/KHolder.lean) bounds increments, and [KGap](lean/KGap.lean) gives $b_{j+r}-b_j\le6r+2$ for $r\ge1$. The paper uses the simpler $12r$.
- [KSmall](lean/KSmall.lean) proves $o(n^\alpha)$ for the counting error and all three deviations without a finite computation.
- [KLogKernel](lean/KLogKernel.lean) proves the smoothing and cancellation inequalities. [KLogTransfer](lean/KLogTransfer.lean) gives the weighted conclusion under the local hypotheses in `Data` plus initial and parameter bounds. The Diophantine estimate, convergent argument and specialization to $F$ remain on paper. In the notation of Section 7 take $z=\log x$, $W(t)=t^\gamma$ and a normalized one-step error bound $9e^{-\alpha z/2}$ for $t\ge z/2$. Then $(N+p+q)$ times this error is negligible, and the increment bound from (2) and (3) is $O(z^{-\gamma})$. These supply the cost hypothesis for a sufficiently large constant.
- [KStrong.quantitative](lean/KStrong.lean) proves the simultaneous blocks of Theorem 1 assuming the balance condition on $\alpha$, its numerical bracket and [FiniteWitness](lean/KFinite.lean). The latter specifies a root, numerical bounds on it and a lower bound on one finite sum. [KMain](lean/KMain.lean) derives two-sided unboundedness from that witness alone. The finite computation, numerical brackets, root location and rounding analysis are external to Lean.
- In Section 9, [KResidueSeed](lean/KResidueSeed.lean) obtains a nonzero transform limit assuming the same witness. [KSpectrum](lean/KSpectrum.lean) proves the frequency bounds from the real part equation, numerical ranges and phase choices, assuming distinct roots give distinct integer pairs. [KTriangle](lean/KTriangle.lean) bounds the two infinite tails and deduces both signs from the observation inequalities. The contour shift, the assignment of pairs and the Fourier analysis remain on paper. The full Lean block theorem uses $\lambda>9$.

Use Python 3.10 or later with assertions enabled, from the repository root. Both arithmetic checks use only the standard library. The integral check evaluates 1,120,000 weights and can take a few minutes. The [pinned Lean environment](../../README.md#checks) is needed for the proof replay.

~~~
python -B paper/mex-triple/checks/certificate.py
python -B paper/mex-triple/checks/prefix.py
lake env python -B paper/mex-triple/checks/Replay.py --replay
cd paper/mex-triple
tectonic paper.tex
~~~

## Sources

Kimberling’s three entries are dated 17 April 2018. The versions consulted are [A299634](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A299/A299634.seq), [A299635](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A299/A299635.seq) and [A299636](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A299/A299636.seq), each marked #8. The same system is in [Kimberling and Moses, Table 9, p. 108](https://www.mathstat.dal.ca/FQ/Papers1/57-5/kimberling-moses.pdf#page=13). [Ashburn, Section 6](https://arxiv.org/pdf/2611.36931v1#page=6) treats their Example 12, which uses two successive minima and adds $n$ to the sum.

First draft and first public preprint on 27 December 2026 (UTC+08). The second edition appeared on the same day. OpenAI Codex assisted with the mathematics, writing and verification. This work has not undergone peer review.
