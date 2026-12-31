# Sidon selections of pairs with prescribed sums

lfalive · Research preprint · [First PDF 2026-12-19](https://github.com/lfalive/math-papers/blob/3131acd53280de642f76a65be00b727701c599fa/paper/sidon-pairs/paper.pdf) · [v2 2026-12-20](https://github.com/lfalive/math-papers/blob/fd854748c82ce4d2495a01a425afc18234b65f6d/paper/sidon-pairs/paper.pdf) · [v3 2026-12-26](https://github.com/lfalive/math-papers/blob/25dc1ff66065e4825174b8f8cdf7b82e1fd06e08/paper/sidon-pairs/paper.pdf) · [v4 2026-12-26](https://github.com/lfalive/math-papers/blob/ca278fa05a8e5707a0d1e3a035c9009766c30730/paper/sidon-pairs/paper.pdf) · [v5 2026-12-27](https://github.com/lfalive/math-papers/blob/1019d4091fcd4c063d781c2580c737f76f81e0bb/paper/sidon-pairs/paper.pdf) · [v6 2026-12-27](https://github.com/lfalive/math-papers/blob/4ca7c227ec45bfae76ff2ff481f8bb5ca062fb26/paper/sidon-pairs/paper.pdf) · [v7 2026-12-27](https://github.com/lfalive/math-papers/blob/48107ab74ea60d807ac40e38b72338c2893b83b1/paper/sidon-pairs/paper.pdf) · [v8 2026-12-30](https://github.com/lfalive/math-papers/blob/b138e6143125d24b3af417a927526a116e382d57/paper/sidon-pairs/paper.pdf) · [v9 2026-12-30](https://github.com/lfalive/math-papers/blob/87d01fe7bb65c8c3123802079aa6eb4c7954c9f6/paper/sidon-pairs/paper.pdf) · [v10 2026-12-30](https://github.com/lfalive/math-papers/blob/a9ce0ab090b0b9dff98ecd994714ef2a9803bc7d/paper/sidon-pairs/paper.pdf) · [v11 PDF](https://github.com/lfalive/math-papers/blob/8cd3612d18fd1e31612d11a36ca79e2558e2fc5a/paper/sidon-pairs/paper.pdf) · [Version history](../../VERSIONS.md#sidon-pairs)

The first verifiable draft and first public preprint are dated 19 December 2026. An earlier draft date has not been established.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

Given distinct integers $t_1,\ldots,t_k$, choose $x_i$ from the prescribed list $A_i$ and take the pair $(x_i,t_i-x_i)$. All $2k$ endpoints must be distinct, and their unordered two-term sums must all be different. This includes doubles and sums between columns. For example, $(1,10)$ and $(3,12)$ fail because $1+12=3+10$.

## Arbitrary targets

**New in v9, 30 December 2026.** [Theorem 13](paper.pdf#page=90) treats at most $k$ distinct integer targets, arbitrary overlaps between lists and no pair fixed in advance. For every fixed $\varepsilon>0$ and sufficiently large $k$, lists of size

$$
 k^{31/11+\varepsilon}
$$

suffice. The limiting power drops by $1/187$ from Theorem 11. The argument gives a sufficient list size without an effective starting point. The availability of this many prime pairs for every individual target remains open.

[Corollary 14](paper.pdf#page=109) allows up to $k^{7/11}$ rows to be fixed in advance. Their endpoints must already be jointly Sidon, and no sum of two fixed endpoints, including a double, may equal a free target. Only the free rows need the stated list size. The additional probability estimates on G20–G22 are paper proofs.

[Supplement G](Grouped.tex) was drafted and first published on 30 December 2026. Two auxiliary projections group the rows. The shift for each group depends linearly on its digits. We bound the number of mixed equations assigned to any one row by [counting several equations together](paper.pdf#page=101). After protecting the exceptional targets we leave each ordinary row a small list. A [greedy choice in reverse order](paper.pdf#page=108) handles the remaining equations.

The new Lean modules verify [noncollinearity of the digit vectors](lean/CarryLift.lean), a [finite count using sets of columns](lean/CarryProfile.lean) and the [last selection step](lean/CarryGreedy.lean) under their stated hypotheses. The [replay](checks/ReplayGrouped.py) checks ten axiom reports. The proof of Theorem 13 on paper includes the joint moment estimate, the rank-three calculation, the random choices and the potential argument.

**New in v8, 30 December 2026.** [Theorem 11](paper.pdf#page=82) treats a batch of at most $k$ distinct targets with no fixed pair. For sufficiently large $k$ each list need only contain

$$
k^{48/17}\exp(C\sqrt{\log k})
$$

distinct integers. The power drops by $1/102$ from Theorem 10. Both results are asymptotic. The new theorem gives a sufficient list size, leaving the supply of prime pairs in individual rows open.

[Supplement C](Carry.tex), drafted on 29 December, varies the rounding tolerance across the rows. A nonzero discrepancy between sums of the same type must involve four positions with widened tolerance. [Lemma 12](paper.pdf#page=83) bounds the number of shifts realizing a given mixed discrepancy by twelve under two explicit exclusions. Independent maps in the two columns then test the remaining possibilities using [the moment bound for partial Freiman maps](https://github.com/lfalive/math-papers/blob/bc2045b8911a7d44a4bd115373b2452c06c3df78/paper/freiman-lists/paper.pdf#page=17).

### Checking the twelve-shift lemma

[Elimination](lean/CarryElim.lean), [Frobenius coordinates](lean/CarrySplit.lean), [trace](lean/CarryTrace.lean), [projective classes](lean/CarryClasses.lean) and [the cyclic construction](lean/CarryCyclic.lean) prove Lemma 12 in Lean for every prime. The final theorem is `SingerCarry.singer_carry`. The [replay](checks/ReplayCarry.py) checks 20 axiom reports. The two random maps, counts of excluded rows and completion of Theorem 11 on pages C4–C8 have paper proofs.

~~~sh
lake env python -B paper/sidon-pairs/checks/ReplayGrouped.py --replay
lake env python -B paper/sidon-pairs/checks/ReplayCarry.py --replay
~~~

### Allowing fixed pairs

**New in v5, 27 December 2026.** [Theorem 10](paper.pdf#page=30) treats one batch of at most $k$ rows with distinct targets, for sufficiently large $k$. Put $L=\log k$. Without fixed rows, $m_0=\lceil C k^{17/6}L^{1/6}\rceil$ entries per list suffice. No bounds on diameter, energy or difference multiplicity are needed. The constant $C$ and starting point are not explicit.

For $b\le k/L^2$ fixed pairs the endpoints must be distinct and jointly Sidon. No sum of two fixed endpoints, including a double, may be a free target. It suffices to have at least

$$
m=\left\lceil C\max\{k^{17/6}L^{1/6},k^{5/2}\sqrt b\}\right\rceil
$$

distinct integers per free list. This equals $m_0$ when $b\le k^{2/3}L^{1/3}$. Lists of length $m'\ge m$ yield at least $m'-m+1$ selections disjoint in each free row by deleting each chosen entry after every round.

[Sections 21–28](Singer.tex) use a [Singer difference set](https://doi.org/10.1090/S0002-9947-1938-1501951-4) and the constant cyclic factor of Section 10 on one circle. Opposite translations give pairwise independent entry tests within a row after fixing its centre and discrete decoding. When choosing the exceptional rows, two exponential potentials control each retained row’s total charge and the charge from each future proposal.

[Theorem 5](paper.pdf#page=9) and [Theorem 6](paper.pdf#page=18), first included in [v2](https://github.com/lfalive/math-papers/blob/fd854748c82ce4d2495a01a425afc18234b65f6d/paper/sidon-pairs/paper.pdf#page=9), use a parabola and [Haight–Ruzsa labels](https://arxiv.org/pdf/1601.04146v1#page=3). Theorem 6 gives the sufficient size $\lceil C(k^{17/6}+k^{5/2}\sqrt b)L^2\rceil$ even for $b>k/L^2$.

### Checking Theorem 10

- [SingerProjection](lean/SingerProjection.lean) proves uniformity of the two-error map, independence of distinct arc tests, variance and a lower tail bound given the centre and decoding.
- [SingerLabels](lean/SingerLabels.lean) proves recovery under the difference and type hypotheses, including recovery of the discrete shift, a lattice estimate, the forbidden-residue test, separation of differences and stability under errors below $1/4$.
- [SingerBudget](lean/SingerBudget.lean) proves the simultaneous potential bound under the stated local increment and transition hypotheses, including the numerical bound on future charges.
- The field construction, choice of parameters, counting of forbidden equations, verification of the local hypotheses and application of the local lemma have paper proofs. [Hulak, Ramos and de Queiroz](https://arxiv.org/abs/2605.03274v2) give an independent formalization of Singer sets. Our three modules depend only on Mathlib.

The [replay](checks/ReplaySinger.py) recompiles all three modules with the pinned toolchain and checks 16 axiom reports.

~~~sh
lake env python -B paper/sidon-pairs/checks/ReplaySinger.py --replay
~~~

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

For each fixed $\eta>0$ the first bound implies the second when $m\ge k^{2+\eta}$ and $0<\delta<\min(\eta,1/4)$. At $k=4n$, for every $1\le m\le k^2/16$, Proposition 4 gives a common list with energy at most $6m^2+128m^4/k^3$ that admits no valid selection for suitable targets. The exponent 2 concerns the sufficiency of the energy bound. There remains a gap between the quadratic lower bound and Theorem 10 for arbitrary lists.

## A finite bound with no implicit constants

[Theorem 7 and the extension proof](Insertion.tex) apply to one batch of $m+1$ distinct integer targets with arbitrary lists, which may contain negative integers. Write $c=\lfloor 2m/3\rfloor$ and $h=m-c$. At every row it suffices to have strictly more than

$$
F(h,c)=8m^3+4m^2+4m+1-2h(6c^2+7c+h+2)
$$

choices. In a batch of 19 rows, 36,554 choices per row suffice. Choose $c$ pairs first and the remaining $h+1$ simultaneously. The proof uses the [reversed coefficients](../paired-rulers/Blocks.tex) from the two-ruler problem, here applied to one Sidon condition on both columns together. Reserving every unfilled target throughout the proof also gives a test on the ordered list sizes of each minimal obstruction.

[The integer theorem](blocks/lean/TwinIntegral.lean) translates arbitrary finite integer lists to natural lists. [The numerical bound](blocks/lean/TwinOptimal.lean) uses the simultaneous extension with [fewer one-row exclusions](blocks/lean/TwinDiscount.lean) and [paired equations](blocks/lean/TwinRebate.lean). [The rank test](blocks/lean/TwinImproved.lean) is formalized for the natural model. The [replay](blocks/checks/Replay.py) uses 25 sources here and 14 shared with [paired rulers](../paired-rulers/lean), yielding 39 modules and 82 axiom reports.

## Supplement S — finite lists of prime pairs

[Supplement S](paper.pdf#page=39) was drafted on 20 December, revised on 21 and 26 December and first included in v4 on 26 December. It estimates the total probability of conflicts supported on two rows and bounds the conditional mean for three-row events. The [source](finite/checks/PairBounds.tex) includes a three-shift estimate for a row without reflection symmetry. [Detailed derivations and input specifications](finite/checks/README.md) are in Chinese.

Let $N=2^k$. Choose distinct even targets in $[N,2N)$. Each target must be the sum of two primes, the smaller at most $N/2$. All endpoints must be distinct and jointly Sidon, including doubles. The [prime-list estimates](finite/checks/Whole.md) give enough choices for arbitrary batches of 8, 10 and 13 targets for $k=16,17,18$, respectively. In v6, [Theorem S5](paper.pdf#page=69) raises the three sizes to **9, 11 and 14**. In the [experiment on trimmed full lists](finite/checks/Flag/Lower.md), each of these three guarantees comes with a success probability of at least $1/1000$. The proof uses earlier row estimates and three new rational certificates.

**New in v11, 1 January 2027.** [Theorem S8](paper.pdf#page=124) covers **any ten distinct even numbers in $[65536,131072)$**, improving the unrestricted bound of nine. After deleting pairs containing 3 and pairs with a doubled endpoint equal to another target, independent uniform choices succeed with probability at least 0.002441578. The remaining composition with all ten targets in one nonzero residue class uses two-row rankings, moment bounds from the large coefficients of two convolutions and a rational certificate.

[Theorem S9](paper.pdf#page=132) gives the following larger families in the same band. Each percentage counts unordered target sets. For each fixed set meeting the conditions, the sampling probability is at least $10^{-4}$ except for $(10,2,0)$, for which a perfect-matching argument gives $10^{-6}$. These estimates depend on [external computations](finite/checks/Ten/README.md). Eight Lean modules check selected inequalities and counting steps, with 37 axiom reports.

| Targets | Compositions covered | Fraction of sets covered |
| --- | --- | --- |
| 11 | 40/42 | ≥ 99.98648771% |
| 12 | 40/49 | ≥ 99.15150938% |
| 13 | 32/56 | ≥ 88.28705489% |

[Theorem S10](paper.pdf#page=136) is a separate, fully formalized result. In bands 16–19 it handles arbitrary batches of **6, 7, 9 and 10** targets respectively. A plan based on residues modulo five allocates the rows before the actual primes are chosen. The [sixteen Lean modules](finite/checks/Fifth/README.md) check all 2256 profiles, including the prime counts, with 51 axiom reports. The new sections S56–S70 were drafted and first released with v11 on 1 January 2027. The results are finite. They leave open arbitrary batches up to the band index in bands 16–18.

From the repository root, in addition to the earlier checks, run the following commands. The Python tests use the standard library. The two direct calculations check all row lengths and selected pairs. Repeating the full pair computations requires the five GPU programs described in [the instructions](finite/checks/Ten/README.md).

~~~sh
python -B paper/sidon-pairs/finite/checks/SmallIncidence/Verify.py
python -B paper/sidon-pairs/finite/checks/Ten/CheckTen.py
python -B paper/sidon-pairs/finite/checks/Ten/CheckProfiles.py
python -B paper/sidon-pairs/finite/checks/Ten/CheckCross.py
python -B paper/sidon-pairs/finite/checks/Ten/Coverage.py
python -B paper/sidon-pairs/finite/checks/Ten/Direct.py
python -B paper/sidon-pairs/finite/checks/Ten/DirectCross.py
lake env python -B paper/sidon-pairs/finite/checks/Ten/Replay.py --replay --kernel
lake env python -B paper/sidon-pairs/finite/checks/Fifth/Replay.py --replay --kernel
~~~

**New in v10, 30 December 2026.** [Theorem S7](paper.pdf#page=112) covers larger families throughout bands 16, 17 and 18 by recording how many targets fall into each residue class modulo three. There is no restriction on their span. In band 18, for example, any eighteen targets with at most eleven in each nonzero class qualify. With twelve in the larger nonzero class, it suffices to have one in the other. The [full table](finite/checks/SmallIncidence/README.md) includes two more alternatives for this size and eight other combinations of band and size.

| Band | Number of targets | Classes covered at the largest size | Fraction of sets covered at that size |
| --- | --- | --- | --- |
| 16 | 10–12 | 34/49 | ≥ 95.39535893% |
| 17 | 13–15 | 50/72 | ≥ 97.97364716% |
| 18 | 16–18 | 82/100 | ≥ 99.89233653% |

Each percentage uses the counts of actual sets in the band after ordering the two nonzero classes by size. In the independent experiment on trimmed lists, the success probability for each fixed set covered by the theorem is at least 1/10,000. The [proof on S44–S55](finite/checks/SmallIncidence/Residues.tex) conditions on the composition of the last three layers. Drafted and first released on 30 December 2026, it leaves the unrestricted batch sizes of Theorem S6 unchanged.

**New in v7, 27 December 2026.** [Theorem S6](paper.pdf#page=71) counts how many one-row deletions repair an unsuccessful choice. [Sections S33–S43](finite/checks/Flag/Repairs.tex) prove the following bounds. The separated column requires $2\min S-\max S\ge3N/2$ for a nonempty batch $S$. All targets are even and distinct. There are no residue restrictions.

| Band | Entire band | Separated | Terminal interval | Size there |
| ---: | ---: | ---: | --- | ---: |
| 16 | 9 | 10 | $[130048,131072)$ | 11 |
| 17 | 12 | 13 | $[260096,262144)$ | 14 |
| 18 | 15 | 16 | $[522240,524288)$ | 17 |

On the last 96 even targets of band 18, in $[524096,524288)$, one can represent **any eighteen** simultaneously. The eighteen-row guarantee is limited to this interval. The new arguments use [two prime-support and phase estimates](finite/checks/Flag/Deletion.md), [separation and smaller lists](finite/checks/Flag/Separated.md) and a [direct pair calculation](finite/checks/Flag/Window18.md). The proof assumes the earlier individual row bounds and transform error estimates. The final rational tests verify nine new certificates, each giving a probability of at least $1/10000$ for the corresponding experiment at the stated size.

**New in v6, 27 December 2026.** [Theorem S4](paper.pdf#page=57) covers **any nineteen distinct even integers in $[524288,1048576)$**. The smaller prime in every pair is at most $262144$. The 38 endpoints are jointly Sidon. The same holds for fewer targets by extending the batch and discarding the extra pairs.

Write $(A,B,C)$ for the counts in the two nonzero target classes modulo 3 in decreasing order, followed by the number of multiples of 3. Version 5 covered 106 of the 110 profiles at size nineteen. Version 6 covers the remaining four.

- For $(19,0,0)$ the [proof](finite/checks/Flag/Selection.tex) couples the success indicators on nested subsets of rows. It separates orthogonal projections in the endpoint variables from harmonic components in the labels. A [rational certificate](finite/checks/Flag/slice.txt) gives a lower bound of $1/10000$ for the success probability in the trimmed experiment on S20.
- For $(18,0,1)$ and $(17,0,2)$ the same certificate gives the same bound using [different moment estimates](finite/checks/Flag/Mixed.md).
- For $(18,1,0)$ extend the eighteen like-coloured rows to nineteen, discard one pair and insert a pair of the other colour. The probability bound above concerns the first three profiles.

[An independent eighteen-row calculation](finite/checks/Flag/README.md) gives success probability at least $1/1000$ for eighteen targets in one nonzero residue class after trimming for just those targets.

**New in v5, 27 December 2026.** [Theorem S3](paper.pdf#page=50) applies throughout band $k=19$. Choose 17 targets in one nonzero residue class modulo 3, one multiple of 3 and optionally one target in the other nonzero class. All such batches admit a simultaneous selection. The [source](finite/checks/Phase19.tex) combines weighted cosine coefficients for the complete average of three-row equations with lower bounds for the cubic mass lost when restricting a convolution.

[S12 in v5](https://github.com/lfalive/math-papers/blob/1019d4091fcd4c063d781c2580c737f76f81e0bb/paper/sidon-pairs/paper.pdf#page=50) recorded 99 of 100 profiles at size eighteen and 106 of 110 at size nineteen. Theorem S4 brings both counts to full coverage. The counts refer to profiles, which contain different numbers of batches.

[Pages S8–S11](paper.pdf#page=46) preserve the sufficient score and rank tests from v4. For fixed other targets those tests and a safe reservation of the prime 3 left at most 13 or 22 in $10^9$ unordered 17-subsets uncovered in residue 1 or 2 respectively. Theorem S3 removes the restrictions in both profiles.

### Checking the supplement

From the repository root with assertions enabled, use Python 3.11 or later.

The v10 [checker](finite/checks/SmallIncidence/Verify.py) uses only the standard library for its rational calculations. It applies 41 certificates to 506 compositions and checks the arithmetic for one additional composition by inserting a row. It assumes the numerical row bounds. The [guide](finite/checks/SmallIncidence/README.md) describes the six additional input checks and the earlier dependencies.

~~~sh
python -B paper/sidon-pairs/finite/checks/SmallIncidence/Verify.py
~~~

The v7 tests below verify the rational certificates alone. Their row inputs are separate. The [verification guide](finite/checks/README.md) lists commands for the two new CUDA checks, two NumPy checks and earlier dependencies.

~~~sh
python -B paper/sidon-pairs/finite/checks/Flag/Deletion.py
python -B paper/sidon-pairs/finite/checks/Flag/Separated.py
python -B paper/sidon-pairs/finite/checks/Flag/Window18.py
~~~

The v6 certificate checks need only the standard library.

~~~sh
python -B paper/sidon-pairs/finite/checks/Flag/Check.py
python -B paper/sidon-pairs/finite/checks/Flag/Slice.py
python -B paper/sidon-pairs/finite/checks/Flag/Mixed.py
python -B paper/sidon-pairs/finite/checks/Flag/Lower.py
~~~

[Slice.py](finite/checks/Flag/Slice.py) and [Mixed.py](finite/checks/Flag/Mixed.py) check the final inequalities using 330 positive semidefinite blocks. They assume the earlier row inputs, including the error bounds on S18. [Lower.py](finite/checks/Flag/Lower.py) checks the three smaller bands using the inputs of [Small](finite/checks/Small.md) and [Whole](finite/checks/Whole.md). [RankFromScores.py](finite/checks/RankFromScores.py) rechecks all high-score pair rankings for both nonzero residues from the published score table. It uses the GPU setup described in the [verification guide](finite/checks/README.md). It takes the recorded moments as inputs.

The following checks cover the earlier tables. The final three require NumPy.

~~~
lake env python -B paper/sidon-pairs/finite/checks/Replay.py --replay --checker
python -B paper/sidon-pairs/finite/checks/PairBoundsRanked.py
python -B paper/sidon-pairs/finite/checks/Mixed17.py
python -B paper/sidon-pairs/finite/checks/RankedMixed.py
python -B paper/sidon-pairs/finite/checks/PhaseRecursion.py
python -B paper/sidon-pairs/finite/checks/Certified19.py --moments
python -B paper/sidon-pairs/finite/checks/PhaseAudit.py --cpu 24
python -B paper/sidon-pairs/finite/checks/PhaseMomentsCPU.py --step 2081
~~~

[Twelve Lean files](finite/lean/) check selected parts of the moment and rank estimates and the last blue pair. They give 62 axiom reports. [Incidence](finite/lean/Incidence.lean), added in v10, checks the fibre counts and conditional inequalities on S53–S54. New in v7, [SliceExchange](finite/lean/SliceExchange.lean), [DeletionCount](finite/lean/DeletionCount.lean) and [MomentExtension](finite/lean/MomentExtension.lean) prove scalar exchange formulas, inequalities for successful deletions and the first and second moment enlargement factors. New in v6, [SliceHarmonic](finite/lean/SliceHarmonic.lean) verifies the scalar harmonic decomposition on label sets, orthogonality, Parseval and the nested and incoming inner products. The endpoint projections, vector-valued combination, semidefinite constraints and certificate calculations remain outside Lean. [FourierPhase](finite/lean/FourierPhase.lean) verifies the weighted inequalities and the combination of the doubled positions. [CubeLoss](finite/lean/CubeLoss.lean) verifies the window, cubic losses and cross term. The application to collisions, lattice estimate by integration, numerical hypotheses, transform errors and probability calculation are paper arguments or external computations.

[PhaseRecursion.py](finite/checks/PhaseRecursion.py) checks the rational losses, the 18 red compositions and the mixed-row bound on 684 rectangles. [PhaseAudit.py](finite/checks/PhaseAudit.py) checks all row inequalities using the [new columns](finite/checks/PhaseInputs19.npz), [weights](finite/checks/PhaseWeights19.npy) and earlier score records. Its optional real FFT check and the separate [autocorrelation check](finite/checks/PhaseMomentsCPU.py) are floating-point comparisons. For all 174,763 pure rows pass `--cpu 174763` to PhaseAudit. For all 262,144 targets run PhaseMomentsCPU without arguments. Both full comparisons can take considerable time. They do not rebuild the earlier weighted numerator or the pairwise ranking data.

[Replay of the numerical records](finite/checks/PairBoundsRanked.py) compares the tables with 16 archived files. The two mixed-row calculations work directly from the stated bounds. [Certified19.py](finite/checks/Certified19.py) reads a [compressed integer table](finite/checks/Scores19.tsv.gz) with one row per nonzero target residue. It recomputes all 174,763 list lengths by integer convolution and all four score histograms from the recorded indicators. The optional moment check independently tests four more indicators at eight targets. The weighted Fourier numerator remains an input. Rebuilding every raw table uses NumPy, SciPy, CUDA-enabled PyTorch, NVRTC and 64-bit Go. The [guide](finite/checks/README.md) links the generation commands and details the rounding bounds.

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
