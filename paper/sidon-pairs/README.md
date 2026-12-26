# Sidon selections of pairs with prescribed sums

lfalive · Research preprint · [First PDF 2026-12-19](https://github.com/lfalive/math-papers/blob/3131acd53280de642f76a65be00b727701c599fa/paper/sidon-pairs/paper.pdf) · [v2 2026-12-20](https://github.com/lfalive/math-papers/blob/fd854748c82ce4d2495a01a425afc18234b65f6d/paper/sidon-pairs/paper.pdf) · [v3 2026-12-26](https://github.com/lfalive/math-papers/blob/25dc1ff66065e4825174b8f8cdf7b82e1fd06e08/paper/sidon-pairs/paper.pdf) · [v4 2026-12-26](paper.pdf) · [Version history](../../VERSIONS.md#sidon-pairs)

[Paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

Given distinct integers $t_1,\ldots,t_k$, choose $x_i$ from the prescribed list $A_i$ and take the pair $(x_i,t_i-x_i)$. All $2k$ endpoints must be distinct, and their unordered two-term sums must all be different. This includes doubles and sums between columns. For example, $(1,10)$ and $(3,12)$ fail because $1+12=3+10$.

## Arbitrary targets

For sufficiently large $k$, Theorem 5 gives a selection for any family of at most $k$ rows with distinct targets if every list has at least

$$
m_0=\left\lceil C k^{17/6}(\log k)^2\right\rceil
$$

entries. There is no diameter, energy or difference condition. Lists of length at least $m'\ge m_0$ give at least $m'-m_0+1$ selections by deleting the used entry from each row after every round. Neither $C$ nor the starting point is explicit.

An affine projection assigns two labels per row, using a parabola and a constant cyclic factor from the [Haight–Ruzsa method](https://arxiv.org/pdf/1601.04146v1#page=3). Conditioning on a single row's centre accounts for the dependence between its target and its list. A second moment bounds the number of rows that cannot use the assigned labels. We choose entries for these exceptional rows first, keeping the sum of conflict probabilities small at every remaining row.

**Extending a selection.** Suppose $b$ rows already have fixed pairs. Their endpoints must be jointly Sidon and no two of them, even the same one twice, may sum to any remaining target. Theorem 6 extends these pairs if each free list has at least

$$
\left\lceil C\big(k^{17/6}+k^{5/2}\sqrt b\big)(\log k)^2\right\rceil
$$

entries. For $b\le k^{2/3}$ this has the same order as $m_0$. Two random translations control conflicts involving fixed endpoints. Theorems 5 and 6 concern one finite family.

## Choices on all cliques of a graph

The next bounds concern a different range of instances and use $b$ for the multiplicity of a nonzero difference.

Fix $0<\varepsilon<1$. For all sufficiently large $k$, either condition below gives at least $\lceil(1-\varepsilon)m\rceil$ selections from lists of size $m$. In each row the selected entries are distinct across the selections. Each selection must satisfy the Sidon condition on its own. Lists may overlap and two orientations of a pair count as different entries if both occur.

| Lists | Sufficient size |
| --- | --- |
| Arbitrary | $C_\varepsilon k^3/\log k$ |
| Each nonzero difference occurs at most $b$ times within a list | $C_\varepsilon\sqrt{b k^3/\log k}$ |

The constant is independent of $b\ge1$. Weak Sidon lists, where sums of distinct elements determine the unordered pair, allow $b=2$. If list sizes vary, take $m$ to be the shortest length and truncate the others.

The theorem works on any nonempty finite or countably infinite graph of rows with at most $k$ vertices in each closed neighbourhood. Adjacent targets must be distinct. In each selection the endpoints on every clique must be Sidon. This includes all overlapping intervals of $H$ consecutive rows with $k=2H-1$. The constants and starting point depend on an external matching theorem. No explicit small-size guarantee follows.

## Two bounds on repetitions

Write $r_A(d)$ for the number of ordered pairs in $A^2$ with difference $d$. For fixed $0<\delta\le1/4$ and $1\le m\le k^3$, Theorem 1 gives the same conclusion if each list satisfies

$$
\sum_d r_A(d)^2\le c\,m^4\log k/k^3,\qquad
\sum_{\substack{s,t\in U\\s\ne t}}r_A(s-t)\le m^3/k^{2+\delta}\quad (U\subset\mathbb Z,\ |U|\le k).
$$

Here $c>0$ depends only on $\varepsilon,\delta$. The second bound controls concentrations that the total energy can miss. We forbid partial sums that allow too many four-row completions. A Cauchy–Schwarz estimate counts the diagonal only on contributing pairs and bounds the cost of these exclusions. [Theorem 1.16 of Delcourt and Postle](https://arxiv.org/pdf/2204.08981v4#page=7) then gives disjoint selections. The star construction for independent transversals also appears in [Dai and Gan, Lemma 3.2](https://arxiv.org/pdf/2610.28468#page=7).

For each fixed $\eta>0$ the first bound implies the second when $m\ge k^{2+\eta}$ and $0<\delta<\min(\eta,1/4)$. At $k=4n$, for every $1\le m\le k^2/16$, Proposition 4 gives a common list with energy at most $6m^2+128m^4/k^3$ that admits no valid selection for suitable targets. The exponent 2 concerns the sufficiency of the energy bound. There remains a gap between the quadratic lower bound and Theorem 5 for arbitrary lists.

## A finite bound with no implicit constants

[Theorem 7 and the extension proof](Insertion.tex) apply to one batch of $m+1$ distinct integer targets with arbitrary lists, which may contain negative integers. Write $c=\lfloor 2m/3\rfloor$ and $h=m-c$. At every row it suffices to have strictly more than

$$
F(h,c)=8m^3+4m^2+4m+1-2h(6c^2+7c+h+2)
$$

choices. In a batch of 19 rows, 36,554 choices per row suffice. Choose $c$ pairs first and the remaining $h+1$ simultaneously. The proof uses the [reversed coefficients](../paired-rulers/Blocks.tex) from the two-ruler problem, here applied to one Sidon condition on both columns together. Reserving every unfilled target throughout the proof also gives a test on the ordered list sizes of each minimal obstruction.

[The integer theorem](blocks/lean/TwinIntegral.lean) translates arbitrary finite integer lists to natural lists. [The numerical bound](blocks/lean/TwinOptimal.lean) uses the simultaneous extension with [fewer one-row exclusions](blocks/lean/TwinDiscount.lean) and [paired equations](blocks/lean/TwinRebate.lean). [The rank test](blocks/lean/TwinImproved.lean) is formalized for the natural model. The [replay](blocks/checks/Replay.py) uses 25 sources here and 14 shared with [paired rulers](../paired-rulers/lean), yielding 39 modules and 82 axiom reports.

## Supplement S — finite lists of prime pairs

[Supplement S](paper.pdf#page=31) was drafted on 20 December, revised on 21 and 26 December and first included in v4 on 26 December. It estimates the total probability of conflicts supported on two rows and bounds the conditional mean for three-row events. The [source](finite/checks/PairBounds.tex) includes a three-shift estimate for a row without reflection symmetry. [Detailed derivations and input specifications](finite/checks/README.md) are in Chinese.

Let $N=2^k$. Choose distinct even targets in $[N,2N)$. Each target must be the sum of two primes, the smaller at most $N/2$. All endpoints must be distinct and jointly Sidon, including doubles. The [prime-list estimates](finite/checks/Whole.md) give enough choices for arbitrary batches of size 8, 10, 13 and 17 for $k=16,17,18,19$, respectively. They use external computations and paper arguments. At $k=19$ we also cover all 19-target batches in $[1042432,1048576)$.

**Two profiles in the full band $k=19$.** Take 17 targets in one nonzero residue class modulo 3, a multiple of 3 and at most one target in the other class. With integer scores from [S8](paper.pdf#page=38) in nondecreasing order, either of the following suffices.

* The scores sum to at most 1,328.
* They sum to at most 1,632 and the first seven are at most 11, 16, 21, 29, 42, 59, 81 respectively.

For fixed other targets, combining these tests with a safe choice of the prime 3 leaves at most 13 or 22 in $10^9$ of **all unordered 17-subsets** of residue 1 or 2 uncovered, respectively. The [count](finite/checks/RankedCount.py) uses two orders of expansion. Across the full band we cover 98 of 100 residue profiles at 18 targets and 105 of 110 at 19. A partial result inside a profile does not increase these counts.

### Checking the supplement

Run from the repository root with Python 3.11 or newer. The last command also needs NumPy.

~~~
lake env python -B paper/sidon-pairs/finite/checks/Replay.py --replay
python -B paper/sidon-pairs/finite/checks/PairBoundsRanked.py
python -B paper/sidon-pairs/finite/checks/Mixed17.py
python -B paper/sidon-pairs/finite/checks/RankedMixed.py
python -B paper/sidon-pairs/finite/checks/Certified19.py --moments
~~~

[Five Lean files](finite/lean/) check parts of the moment and ranking arguments, and the last blue pair. They give 26 axiom reports. The numerical hypotheses and the full probabilistic argument remain outside Lean.

[Replay of the numerical records](finite/checks/PairBoundsRanked.py) compares the tables with 16 archived files. The two mixed-row calculations work directly from the stated bounds. [Certified19.py](finite/checks/Certified19.py) reads a [compressed integer table](finite/checks/Scores19.tsv.gz) with one row per nonzero target residue. It recomputes all 174,763 list lengths by integer convolution and all four score histograms from the recorded indicators. The optional moment check independently tests four more indicators at eight targets. The weighted Fourier numerator remains an input. Rebuilding every raw table uses NumPy, SciPy, CUDA-enabled PyTorch and NVRTC. The [guide](finite/checks/README.md) links the generation commands and details the rounding bounds.

## Verification

From the repository root with the pinned Lean toolchain and Mathlib cache, run

~~~sh
lake build SidonCrowds SidonAxes SidonArc SidonBudget SidonOffsets
lake env lean paper/sidon-pairs/checks/Check.lean
lake env lean paper/sidon-pairs/checks/CheckAssigned.lean
lake env python -B paper/sidon-pairs/blocks/checks/Replay.py --replay
python -B paper/sidon-pairs/blocks/checks/Costs.py
python paper/sidon-pairs/checks/exact.py
python paper/sidon-pairs/checks/assigned.py
~~~

- [SidonCrowds.lean](lean/SidonCrowds.lean) proves the finite incidence estimate of Lemma 3, the number and cost of frequent partial sums, a degree trimming bound and the energy and off-diagonal bounds for bounded differences. The theorem `blocked` proves the pigeonhole implication for Proposition 4 under the assumption that mixed sums within a common class are targets.
- [Check.lean](checks/Check.lean) gives a single exclusion set with a uniform cost bound for bounded differences and reports the axioms of nine declarations.
- [exact.py](checks/exact.py) uses Python 3.10 or newer and the standard library. It checks 32,768 incidence instances, 253,357 collision tests, four-row windows with repeated targets outside each window and 66,064 subsets of three small examples. These are finite consistency checks.
- The graph reduction, the asymptotic arguments, the matching theorem and the construction and sampling estimates in Proposition 4 are paper proofs or cited results.
- [SidonAxes.lean](lean/SidonAxes.lean) verifies the parabola identities and recovery under the axis and separation hypotheses. [SidonOffsets.lean](lean/SidonOffsets.lean) verifies the translation identities in Section 15.
- [SidonArc.lean](lean/SidonArc.lean) bounds the height sums and second moment given the layer counts and joint probability bounds. [SidonBudget.lean](lean/SidonBudget.lean) verifies the choice by a potential and the numerical local lemma under their stated hypotheses.
- [CheckAssigned.lean](checks/CheckAssigned.lean) lists the axiom dependencies of 26 declarations. [assigned.py](checks/assigned.py) tests finite instances of label and translation recovery, the cyclic construction, arc measures, the axis count and the avoidance inequality.
- The cyclic construction, the projection probabilities, the bounds on conflicts and the asymptotic estimates in Theorems 5 and 6 have paper proofs. Neither theorem depends on the matching result for graphs.

OpenAI Codex assisted with the mathematics, writing, formalization and checks. This preprint has not been peer reviewed.
