# Low-rank approximation of Goldbach rows

lfalive · [v2 PDF](https://github.com/lfalive/math-papers/blob/daaf2de171c7b9533b523fa6b56b549695cec8a8/paper/prime-rows/paper.pdf) · [First PDF](https://github.com/lfalive/math-papers/blob/c35759d179ca205bd23ca9b294e9e1c16a8f0b5b/paper/prime-rows/paper.pdf) · [中文说明](README.zh.md) · [Source](paper.tex) · [Citation](CITATION.cff) · [Versions](../../VERSIONS.md#prime-rows)

The first draft, first public release and first preprint date to 30 December 2026 (UTC+08). Version 2 followed later the same day. This preprint has not been peer reviewed.

## The global estimate in v1

Let $P,Q$ be sets of primes up to $X$, both of size comparable to $X/\log X$. For each sum $n$ make a row indexed by $p\in P$ with entry $1_Q(n-p)$. Keep any collection of rows accounting for a fixed positive fraction of the ordered pairs. Let $\sigma_j$ be the singular values of this matrix in decreasing order.

[Theorem 1](paper.pdf#page=2) gives, for every $1\le d\le\#P$,

$$
\frac{\sigma_1^2+\cdots+\sigma_d^2}{\sum_j \sigma_j^2}
\asymp \frac{\log(2d)}{\log X}.
$$

This fraction measures how much squared error can be removed by using $d$ common functions of $p$, with coefficients chosen separately for each row. The lower bound uses one [explicit space](paper.pdf#page=6) depending only on $P,d$ for all such $Q$ and all target sets. Theorem 2 includes smaller collections with bounds in terms of their number of pairs.

[Corollaries 4 and 5](paper.pdf#page=8) give restrictions on separable approximation and on functions nonpositive outside a row's support. The argument leaves open lower bounds for individual targets.

## What changes on a short interval?

[Sections 10–20](paper.pdf#page=10) first appear in v2. They treat finite prime sets of arbitrary sizes $s,t$ with no restriction on their location. Keep any rows among $H$ consecutive terms of a progression of positive step $\ell$. Write $M$ for the number of pairs in those rows, $E_d$ for the sum of the first $d$ squared singular values and

$$
D_\ell(y)=\prod_{p\le y,\ p\nmid\ell}(1-1/p)^{-1}.
$$

[Theorem 6](paper.pdf#page=10) proves for every $1\le d\le H$

$$
\frac{M^2 D_\ell(2d)}{sH} \ll E_d \ll \frac{tH D_\ell(2d)}{D_\ell(H)^2}.
$$

If $M\gg\sqrt{st}\,H/D_\ell(H)$, the retained fraction $E_d/M$ has order $D_\ell(2d)/D_\ell(H)$. For consecutive targets this is $\log(2d)/\log(2H)$. A single nested family of rational-frequency spaces gives all the lower bounds. [Theorem 7](paper.pdf#page=11) includes complex entries supported on prime differences. [Corollary 10](paper.pdf#page=19) supplies enough pairs on many progressions after restricting to admissible summand classes.

### Two optimal interval constants

For $\ell=1$, $d\to\infty$ and $d=o(H)$, [Theorem 13](paper.pdf#page=28) constructs spaces depending only on the column set and $d$ with

$$
E_d \ge \frac{M^2}{sH}\left(\tfrac12\log d+\kappa-o(1)\right).
$$

For arbitrary integer columns $2.259<\kappa<2.260$. For prime columns $2.845<\kappa<2.846$. The lower bounds also hold for complex entries, with $M$ the absolute value of the total sum. [Theorem 15](paper.pdf#page=39) shows the constants cannot increase even for unweighted entries and a space chosen for the entire matrix. The examples use all integer or all prime columns up to $\sqrt H$, targets in $(H,2H]$ and prime differences up to $2H$.

The integer-column list has an antecedent in [García-Martín et al., Eq. (22)](https://arxiv.org/pdf/2005.02422#page=7), on a Hardy–Littlewood matrix for the quantum prime state. Here a [prime correlation theorem](https://arxiv.org/pdf/1707.01315v3#page=8) gives limiting sums of eigenvalues for actual matrices up to any fixed power of $\log H$ in rank. The prime-column list uses conductors of primitive characters.

## Verification

[Section 20](paper.pdf#page=43) gives the exact scope. The [Lean theorem](external/WindowPublic.lean) proves $M^2\log(2d)\le112sH E_d$ for the unweighted consecutive-target case with nonnegative integer columns and nonnegative starting point. Its space is fixed before choosing the prime partners and target rows. The [statement and construction](lean/WindowDictionary.lean) import an additive large sieve through the final interface.

[Window.py](checks/Window.py) checks 19 local files, including the six from v1, with 39 axiom reports. Full replay uses four [pinned external source files](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/62bb1fc67638c8e86f76884d688a0de35b76f608/lean/Conjectures/Goldbach) from Goldbach-Proofs contributors. Their hashes are checked before compilation. Each of the 23 modules passed an individual kernel replay. Without the external files, the local dictionary theorem assumes the large sieve. The upper bounds, complex and progression extensions, interpolation and spectra are paper arguments.

[Exact.py](checks/Exact.py) checks 148 small cases from the original version. [Spectrum.py](checks/Spectrum.py) checks the two kernel expansions in 390 cases, tests the mixed interpolation argument in 18 examples, and bounds both constants by rational intervals.

With the pinned Lean version, Mathlib cache and Python 3.10 or later, run from the repository root. The final Lean command downloads four pinned files. To use a local copy instead, replace `--fetch` with `--upstream DIR` pointing to the `lean/` directory at the linked revision with LF line endings.

```sh
lake env python -B paper/prime-rows/checks/Replay.py --replay
python -B paper/prime-rows/checks/Exact.py
python -B paper/prime-rows/checks/Spectrum.py
lake env python -B paper/prime-rows/checks/Window.py --replay --kernel --fetch
cd paper/prime-rows
tectonic paper.tex
```

OpenAI Codex assisted with the mathematics, formalization, checks and writing.
