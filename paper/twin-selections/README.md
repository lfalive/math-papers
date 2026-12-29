# Choosing pairs with distinct subset sums in both coordinates

lfalive · Research preprint · [First PDF 2026-12-19](https://github.com/lfalive/math-papers/blob/95d1968fe03a5b2aac5c91d9090cbb3359562376/paper/twin-selections/paper.pdf) · [Version history](../../VERSIONS.md#twin-selections)

[Revision PDF](https://github.com/lfalive/math-papers/blob/b0fa7d1f208d5eb1b78e29c13a37766db06ebe1d/paper/twin-selections/paper.pdf) · [Source](paper.tex) · [中文](README.zh.md) · [Lean](lean/TwinSelections.lean) · [Checks](checks/)

First draft, first public release and first preprint on 19 December 2026. Version 2, dated 30 December 2026, adds Sections 8–12. Dates use UTC+08.

## Recovering subsets on every overlapping window

[Theorem 6](paper.pdf#page=12) treats infinitely many lists. In row $i$ take an integer $p_i$ from its list and let $q_i=2i-p_i$. Write $k=\lfloor\log_2 i\rfloor$. With $2^{46}k^6 2^{R_k}H_k$ candidates per row one can retain at least $H_k$. If $1\le R_k\le k$ increases by zero or one at each scale, every choice from these sublists works in every sufficiently late window $[i,i+R_k)$. Either column alone identifies any subset by its sum. The windows may cross powers of two. Lists may also depend on choices before $i-100k$.

[Proposition 7](paper.pdf#page=17) uses [Congruent digits](../prime-digits/) to reach length $\log_2 i-O(\log\log i)$ with a prime in the first column and a prime or, rarely, a squarefree semiprime in the second. The two columns together can remain Sidon on shorter windows. [Section 12](paper.pdf#page=19) simultaneously preserves digits in two bases.

[Five additional Lean modules](checks/Sliding/) check phase transport, the last digit argument, a finite second moment estimate and adjacent block counting. All 16 axiom reports and individual kernel replays passed. The infinite construction and prime applications are paper arguments. They leave exceptions to the two-prime conclusion.

## Finite lists

Choose one ordered pair from each of $s$ rows. We want either column on its own to identify an arbitrary subset of the rows by its sum. Both projections must be injective **within each row**. The following sizes suffice in every row.

| Entries and list structure | Sufficient size | Proof |
| --- | --- | --- |
| Nonnegative integers, rows may overlap | $32s^5 2^s+1$ | Theorem 1, Lean |
| Positive integers with prescribed sums, rows may overlap | $\min(3^{s-1},32s^5 2^s+1)$ | Sections 2–4, Lean |
| Positive integers, disjoint ordered-pair lists | $Cs^3\log\log s\,2^s$ | Section 6, sufficiently large $s$ |
| Prime pairs, disjoint ordered-pair lists | $(3/8+\varepsilon)s^2 2^s$ | Section 5, fixed $\varepsilon>0$ and sufficiently large $s$ |

Disjointness in the last two rows follows from distinct prescribed sums. Different rows may still use common individual coordinates. There are prime-pair lists with distinct sums, each of size $\gg 2^s/s^{5/2}$, with no valid selection. Thus the exponential base is sharp. The results assume candidate pairs are available.

The finite proof uses independent random affine projections. The first column receives target intervals of exponentially increasing widths. The second receives them in reverse order, so that all target rectangles have equal area. A matching can assign these rectangles after projection. For primes, a grid estimate controls correlations without shifts. For general disjoint lists only the narrowest arcs use shifts, and GCD sums bound the remaining correlations.

## Verification

From the repository root, run these commands with the pinned Lean toolchain and Python 3.10 or newer.

~~~sh
lake build TwinSelections
lake env lean paper/twin-selections/checks/Check.lean
python paper/twin-selections/checks/exact.py
lake env python -B paper/twin-selections/checks/Sliding/Replay.py --replay --kernel
~~~

The Lean library imports [SidonSubsets](../sidon-subsets/lean/SidonSubsets.lean). The checker restates both finite conclusions and prints axiom dependencies. The Python checks cover finite parameter choices, the greedy difference count, affine recovery, the Hall obstruction and exact intersections of signed arcs. The asymptotic bounds and the analytic lower bound are outside the Lean formalization.

OpenAI Codex assisted in developing the arguments and preparing the text, code and checks. This preprint has not been peer reviewed.
