# Extending two Golomb rulers with prescribed row sums

lfalive · Research preprint · [First PDF 2026-12-18](https://github.com/lfalive/math-papers/blob/096ac274d68ed6f4cdafbeac5d24107ff3d759eb/paper/paired-rulers/paper.pdf) · [Revision 2026-12-26](paper.pdf) · [Version history](../../VERSIONS.md#paired-rulers)

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

How many choices can fail when appending a pair with a fixed sum to two Golomb rulers? Each column separately excludes at most $(d^3+d)/2$ first marks. Some exclusions coincide for every choice of old marks. The paper counts the coincidences and constructs examples attaining the resulting bound.

Let $R$ be the set of $d$ distinct nonzero even differences between old row sums and the new total. Write $C(R)$ for the number of unordered pairs drawn from $R$, repetitions allowed, whose sum lies in $R$ or is zero. Over all even new totals and all admissible old rulers with these offsets, the maximum number of failed positive splits is $d^3+d-C(R)$.

| Placement of old rows | Saving at a fixed size | Failed splits at $d=26$ |
| --- | --- | ---: |
| Equally spaced on one side, starting one step away | $\lfloor d^2/4\rfloor$ | 17,433 |
| Equally spaced on both sides, counts differing by at most one | $\lfloor 3d^2/8\rfloor$ | 17,349 |

Sharpness concerns extending a given pair of rulers with an arbitrary list of integer splits. The paper also gives a sufficient bound for a sequence of overlapping windows. A prime representation theorem would require additional arithmetic input.

## Adding several rows at once

[Sections 5–9](Blocks.tex) give explicit bounds for finite lists and arbitrary finite tests. In each test the two columns must be rulers separately. Choose $c$ of $m+1$ rows first, then add the other $h+1$ simultaneously, with $h=m-c$. It suffices to have strictly more than

$$
m^3+m-\frac{h}{2}(3c^2+3c+2)
$$

choices at each row. Among these bounds the unique minimum occurs at $c=\lfloor 2m/3\rfloor$. The proof pairs reversed top coefficients of two-variable constraints in a grid polynomial. Other equations use an auxiliary factor. A minimal finite obstruction must satisfy all the corresponding rank bounds on list sizes, as well as stronger tests using the sets of rows that actually occur together. In the example of 27 positive even totals in arithmetic progression, combining the old single-row saving and the simultaneous bound gives 13,421 choices per row.

For overlapping intervals with suitably spaced totals, see the better asymptotic exponent in [Simultaneous Sidon selections on overlapping intervals](../window-rulers/README.md). Here the size parameter counts rows in a finite subsystem, possibly much larger than the largest individual test.

## Verification

- [PairedRulers.lean](lean/PairedRulers.lean) proves the exclusion bound and list extension for row sums satisfying the additive identities in `EqualSums`. These include offsets $2j$ and $-2j$.
- [Check.lean](checks/Check.lean) states the one-sided result for $2j$ directly in terms of the Sidon property before and after insertion. The axiom check uses only propositional extensionality, classical choice and quotient soundness.
- The arbitrary-offset formula, sharpness, optimal placements and sliding application have paper proofs. [extremizers.py](checks/extremizers.py) independently enumerates exact integer examples, including both one-sided directions and balanced placements through $d=40$. The 1,402 finite tests supplement the proof.

- [BestSize.lean](lean/BestSize.lean) combines [two-row](lean/BalancedCore.lean) and [multi-row](lean/BlockSize.lean) extensions, proves the optimal split and imposes all finite tests together. The new [replay](checks/Replay.py) covers 37 modules and 88 axiom reports, rechecked from scratch with Lean 4.36.0. These theorems use arbitrary lists in $0\le x<2i$ of natural first marks on row $i$, with arbitrary finite tests indexed by natural numbers. The general real version and the arithmetic-progression refinement in Section 9 have paper proofs.
- [directions.py](checks/directions.py) checks 274,755 integer coefficients. For two residual lists with at most 64 common old rows, this external calculation improves the general sum bound by one.

From the repository root, with the pinned Mathlib cache available, run

```sh
lake build PairedRulers
lake env lean paper/paired-rulers/checks/Check.lean
lake env python paper/paired-rulers/checks/Replay.py --replay
python paper/paired-rulers/checks/directions.py
python paper/paired-rulers/checks/extremizers.py
tectonic paper/paired-rulers/paper.tex
```

The manuscript is a preprint. OpenAI Codex assisted with the mathematics, formalization, tests and writing. No claim of historical priority is made.
