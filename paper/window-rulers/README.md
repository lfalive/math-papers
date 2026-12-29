# Simultaneous Sidon selections on overlapping intervals

lfalive · Research preprint · [First PDF 2026-12-19](https://github.com/lfalive/math-papers/blob/e45240f45300b149d476040351387f4edb39bca1/paper/window-rulers/paper.pdf) · [v5 2026-12-30](https://github.com/lfalive/math-papers/blob/09461aceec87bd7622cddf9aadadd7cefb266ed6/paper/window-rulers/paper.pdf) · [v4 2026-12-20](https://github.com/lfalive/math-papers/blob/f01a5d0e21364f658adefd9ef7325c3947831210/paper/window-rulers/paper.pdf) · [Version history](../../VERSIONS.md#window-rulers)

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

## One prime-pair sequence across three bands

[Theorem 9](paper.pdf#page=30) is a finite result with actual prime pairs. For all 229,376 even numbers $65536\le n<524288$, make one choice $p_n+q_n=n$ with $p_n<32768<q_n$. The sequence

$$
p_{65536},q_{65536},p_{65538},q_{65538},\ldots,p_{524286},q_{524286}
$$

is Sidon in every window of 48 consecutive positions, even when the first entry is a larger prime. Both band boundaries are included.

[Corollary 10](paper.pdf#page=31) applies to **every subset of 24 consecutive even targets**. The chosen endpoints are distinct, and none of their sums, including doubles, hits any omitted target in the window. There is no restriction on the order in which the subset is revealed. Widely separated targets require a separate argument, such as [Theorem S7 in the companion paper](../sidon-pairs/paper.pdf#page=112) under its residue hypotheses.

* [Lean](checks/Sliding/SlidingAll.lean) verifies the prime pairs and the 48-position assertion. [The subset argument](checks/Sliding/SlidingBatch.lean) also verifies the number of endpoints and reservation of omitted targets. The 35 modules passed strict compilation and individual kernel replay, with eight axiom reports using only standard axioms.
* [An independent Python check](checks/Sliding/Exact.py) reads the same integer witnesses. All 229,352 windows of 25 complete rows pass, hence so do 49 consecutive positions starting anywhere. A window of 50 starting at position 65,545 fails. This longer test is external to Lean and specific to the sequence in the files.
* [The generator](checks/Sliding/Make.py) reproduces the certificate from a deterministic search. The proofs require only the stored integers.

First verified PDF and first public preprint on 19 December 2026. The date of an earlier draft is unverified. Sections 25–28 were drafted and first published in v5 on 30 December 2026 (UTC+08). The asymptotic results below use their original hypotheses.

Choose $x_i$ from a prescribed integer list at each positive integer $i$. On every interval of $k$ consecutive rows, we want **all $2k$ entries** $x_i,2i-x_i$ to form one Sidon sequence. Every sum must identify its unordered pair of positions, even if the two terms come from different columns or a position is used twice. The same choices must work on all overlaps.

## The sharp exponent

For an absolute constant $C$ and all sufficiently large $k$, the following list size suffices.

$$
k^2\exp\!\left(C\sqrt{\log k}\right)
$$

Some lists already require at least $4k^2-O(k^{3/2})$ entries per row on a single interval. This establishes the exponent, leaving the subpolynomial factor open.

The general theorem chooses a common $y_i$ from each list so that, for every $a$ in a fixed finite set of nonzero integers, the entries $a u_i\pm y_i$ are jointly Sidon on each interval. Different multipliers are tested separately. Within each interval the centres must be distinct and have diameter at most $Mk$, with $M$ fixed. The constant in the bound may depend on $M$ and the multiplier set.

* For prescribed sums $t_i$ of either parity satisfying those local conditions, use $u_i=t_i$ and $y_i=2x_i-t_i$, then divide both entries by two.
* For a single interval the diameter condition can be replaced by $|U+U-U-U|\le Mk$ for the set $U$ of its $k$ distinct centres. See [the companion paper](../sidon-pairs/) for arbitrary distinct sums at a larger list size.

## Proof and scope

Adjacent blocks share affine projections. At a transition, one prime-square component changes at a time. A [high-moment estimate by rank](../freiman-lists/) allows each candidate its own target. A random intercept excludes imbalanced signs, and a random slope excludes unequal centre sums. Parity and a square label recover the signed positions, including in mixed sums.

Section 8 gives a second-moment proof at the scale $k^{5/2+1/h}$ for fixed $h\ge2$ and **separate columns**. Section 9 proves the joint conclusion for logarithmic windows of prime pairs on a tail at positions with enough representations. Auxiliary pairs protect the sums of rows to be filled later. The required pointwise lower bound on prime representations remains open.

## Separate columns with prescribed rows

[Theorem 6, Sections 10–15](paper.pdf#page=12) treats **separate columns**. Let the test sets be arbitrary subsets of intervals of $k$ consecutive rows. Suppose that every such interval has at most $b$ prescribed rows, $1\le b\le k$. Keep the same local hypotheses on the centres. For a fixed nonempty finite set of integers $T$, the prescribed entries must be Sidon in each column on the prescribed part of each test set. Each free row contributes $x_i+t u_i$ in column $t\in T$, using the same $x_i$ in all columns.

For all sufficiently large $k$, the following number of candidates per free row suffices, with $C$ depending on $M,T$.

$$
\left\lceil k^2 b\max\{1,(b^2/k)^{1/3}\}\exp(C\sqrt{\log k})\right\rceil
$$

For $u_i=i$ and $T=\{-1,1\}$, negating one column gives the pair $i+x_i,i-x_i$. The cost is linear in $b$ for $b\le\sqrt k$ up to rounding, and subcubic for $b\le k^{4/5-\varepsilon}$ with any fixed $\varepsilon>0$. No claim of sharpness in $b$ is made. Fixed entries can already create a collision between mixed sums.

The projection includes a random coefficient of the row label. We count pairs of conflicts incident to a common label. When the two discrepancies are dependent, a second random unit and a sum of greatest common divisors control their joint probability. The resulting graph admits successive deletions of vertices of small degree. Restoring the vertices in reverse order gives the choices.

## Extending prescribed pairs, including mixed sums

[Theorems 7 and 8, Sections 16–22](paper.pdf#page=19) give the **same sufficient list size** as above, with $C$ depending on $M$ and the finite nonempty set $B$ of nonzero integer multipliers. Fix one $y_i$ on each prescribed row. Test the two positions $a u_i\pm y_i$ together with all the other positions in the test set, separately for each $a\in B$.

On each test set, the prescribed positions must already be jointly Sidon. No two prescribed positions, allowing repetition, may sum to $2a u_i$ for a free row $i$ in that test set. These two conditions are necessary because the sum in row $i$ is fixed before choosing $y_i$.

* **Overlapping windows.** The integer centres must be strictly increasing, of diameter at most $Mk$ on every interval of $k$ rows. Each such interval contains at most $b$ prescribed rows. Test sets may be arbitrary subsets of these intervals. One choice per free row works on all tests.
* **One set of at most $k$ rows.** The distinct centres may have arbitrary order and diameter. Prescribe at most $b$ rows and let $U$ consist of the free centres alone. It suffices that $|U+U-U-U|\le Mk$. For instance the free centres may lie in an arithmetic progression of $O(k)$ terms, with arbitrary step. For arbitrary distinct sums on one set, compare [Theorems 6, 10, 13 and Corollary 14 of the companion paper](../sidon-pairs/).

Two neighbouring blocks use random quadratic labels whose leading coefficients share most of their prime factors. The resulting ratio has a small numerator and denominator modulo a larger prime. This allows separation of the two blocks while retaining a bound on three simultaneous evaluations. For the final choice we count both pairs of restrictions with different neighbours and repeated restrictions from one neighbour.

The constants and starting values of $k$ are not explicit. The order assumption on the centres is specific to the extension for overlapping windows with mixed sums.

## Verification

| Item | Scope |
| --- | --- |
| [JointWindows](lean/JointWindows.lean) and [reader's check](checks/CheckJoint.lean) | Signed recovery from the three projected equalities, explicit parity argument and reduction for row sums of either parity |
| [WindowRulers](lean/WindowRulers.lean) and [reader's check](checks/Check.lean) | Ordinary pair recovery, finite repair for separate columns, distinct absolute distances |
| [Signed checks](checks/joint.py) | 1,913,571 rounding comparisons, 31,944 transitions, 108,192 short-window and 5,148 compressed-label pair recoveries, 8,844 insertion tests with a pending target |
| [First-version checks](checks/exact.py) | Finite scalar, rounding, transition and repair tests for the columnwise construction |
| [WindowPatchLift](lean/WindowPatchLift.lean), [WindowPatchSum](lean/WindowPatchSum.lean) and [17 axiom checks](checks/CheckPatches.lean) | Greatest common divisor sum at a fixed coprime ratio, degree and list bounds for two columns with distinct labels on each edge under the specified graph hypotheses |
| [Prescribed entries](checks/patches.py) | 26,565 forbidden entries, 13,824 transition identities, 190,080 exact interval intersections across 52 coprime ratios and 248,832 graph and multiplicity profiles |
| [ClusterTag](lean/ClusterTag.lean), [ClusterPairs](lean/ClusterPairs.lean) and [ClusterBudget](lean/ClusterBudget.lean) | Quadratic interpolation, signed recovery after translation, multiplicity at most two, finite list selection with extra costs |
| [RollingProduct](lean/RollingProduct.lean), [RollingEdge](lean/RollingEdge.lean), [RollingBudget](lean/RollingBudget.lean) and [29 axiom checks for all six modules](checks/CheckRolling.lean) | Finite averaging and product counts, separation of the digits, algebra across two blocks, finite selection from local graph bounds |
| [Finite extension checks](checks/rolling.py) | 65,536 factor transitions, 60,466 three-point trials, 78,078 signed pairs, 120,120 binary tests and 319,488 graph profiles with subsets |
| Paper proofs | Fourier and probability estimates, infinite selection, compressed label construction, asymptotic prime application in Section 9, summation over ratios and the general extensions to several columns and to prescribed pairs |

From the repository root with the pinned Mathlib cache available, run

```sh
lake build WindowRulers JointWindows WindowPatchLift WindowPatchSum
lake build ClusterTag ClusterPairs ClusterBudget RollingProduct RollingEdge RollingBudget
lake env lean paper/window-rulers/checks/Check.lean
lake env lean paper/window-rulers/checks/CheckJoint.lean
lake env lean paper/window-rulers/checks/CheckPatches.lean
lake env lean paper/window-rulers/checks/CheckRolling.lean
python paper/window-rulers/checks/exact.py
python paper/window-rulers/checks/joint.py
python paper/window-rulers/checks/patches.py
python paper/window-rulers/checks/rolling.py
python -B paper/window-rulers/checks/Sliding/Exact.py
lake env python -B paper/window-rulers/checks/Sliding/Replay.py --kernel
(cd paper/window-rulers && tectonic paper.tex)
```

This research preprint has not undergone peer review. OpenAI Codex assisted with the mathematics, formalization, checks and writing. No claim of priority is made.
