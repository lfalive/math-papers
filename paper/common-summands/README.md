# Common prime summands for shifted Goldbach problems

**lfalive** · First preprint, 28 December 2026 · [中文说明](README.zh.md) · [PDF](paper.pdf) · [Versions](../../VERSIONS.md#common-summands) · [Citation](CITATION.cff)

Given an even $n$, which shifts $h$ can be chosen so that the same prime $x$ works in every sum $n+2h=x+p_h$, while $n-x$ is composite? We require $x$ to lie in the middle third of every shifted target. It follows that $n-x$ is coprime to twice the product of the chosen shifts. Other primes may represent $n$ itself.

## Results

- [Theorem 1](paper.pdf#page=2) starts with any set $S$ of at least $n^{1/3+\varepsilon}$ positive shifts up to $n/8$, for fixed $\varepsilon>0$ and all sufficiently large even $n$. Almost all shifts in $S$ are good in the sense of [Definition 1](paper.pdf#page=3). Write $J$ for these shifts and $\delta=C_2/(64\log n)$, where $C_2$ is the twin prime constant. For each $1\le k\le\delta\#J$, at least a proportion $\delta^k$ of the $k$-sets in $J$ have at least $C_2 n\delta^{k-1}/(32\log^2 n)$ shared primes.
- [Corollary 1](paper.pdf#page=2) gives the selection in any residue class modulo $q$ with $q^{30}\le n$, with shifts up to $n^{2/5}$ and $1\le k\le n^{1/4}$. The lower bound for two shifts has order $n/\log^3 n$. The [earlier pair theorem](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/JointshiftPairedCliffWitness.lean#L740) assumes no Goldbach representation of $n$, takes multiples of $q$ and gives order $n/\log^4 n$. We retain its extra density drop if that assumption holds.
- [Theorem 2](paper.pdf#page=7) fixes $k$ and takes a progression in $[1,H]$ with $H\le n/8$ and $H/q\ge n^{1/3+\varepsilon}$. A positive proportion of the $k$-sets attain the order of the mean, with constants depending only on $k$. The scale includes separate local factors for primes dividing the modulus. [Corollary 2](paper.pdf#page=10) forces the least prime factor of the composite complement above $c\log n$ for any fixed $0<c<1/15$.

## Verification

The paper uses the Goldbach-Proofs contributors’ exceptional set estimates [for rough composite correlations](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughShiftExceptionalSet.lean#L7) and [for central prime counts](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughFifthJointExceptions.lean#L542). [Section 2](paper.pdf#page=3) links all external declarations at the exact revision used.

[Local Lean proofs](lean/) verify the three-prime sieve and the frequency estimate for any supplied set meeting the central prime counts. [JArbitrary.lean](lean/JArbitrary.lean) derives a bound for discarded shifts, retention of at least half and the selection theorem from the two exceptional set estimates. [JTransfer.lean](lean/JTransfer.lean) proves the short-window selection and the density drop from three external propositions. The interface check verifies the published file hashes and proves equality of the statements in Lean. It does not rebuild the upstream proofs. The deduction of density one from the discard bound, Theorem 2 and Corollary 2 are proved on paper. See [the scope statement](paper.pdf#page=11).

From a Mathlib environment matching Lean 4.36.0, replace PAPER with the path to this directory and run

~~~text
lake env python -B PAPER/lean/verify.py --replay --interfaces fetch
~~~

The [script](lean/verify.py) compiles one prerequisite and twelve modules in a fresh directory, checks axiom dependencies for 57 declarations and replays the local proofs. The final option reads five public Lean files from the pinned revision. To work offline, replace *fetch* with a directory containing the exact files [RoughShiftExceptionalSet.lean](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughShiftExceptionalSet.lean), [RoughFifthJointExceptions.lean](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughFifthJointExceptions.lean), [JointshiftJointShortWindow.lean](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/JointshiftJointShortWindow.lean), [JointshiftCheapDensityCap.lean](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/JointshiftCheapDensityCap.lean) and [JointshiftMissDensity.lean](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/JointshiftMissDensity.lean). Omitting the interface option skips only these comparisons. To build the paper use Tectonic on [paper.tex](paper.tex) with [Sieve.tex](Sieve.tex) and [Fixed.tex](Fixed.tex) alongside.

The preprint has not been peer reviewed. The author used OpenAI Codex for research, verification and preparation.
