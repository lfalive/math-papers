# Sums of two irreducibles in imaginary quadratic rings of class number two

[PDF](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [中文说明](README.zh.md) · [Versions](../../VERSIONS.md#class-two-sums)

## Why irreducibility matters

In $\mathbb Z[\sqrt{-5}]$ a sum of two prime elements always has even norm. An irreducible element can have an ideal with two nonprincipal prime factors. Allowing that pattern changes both the parity obstruction and the additive problem.

**Over a ring of class number two.** In every imaginary quadratic ring of integers of class number two, each target divisible by every prime ideal of norm two has infinitely many representations by two irreducible elements. For nonzero targets the paper counts pairs in annuli, uniformly for $0<|z|\le\sqrt{X}/(\log X)^3$. The proof transfers a finite integral inequality for discriminant $-35$ and supplies the distribution argument for the other fields.

**Over $\mathbb Z[\sqrt{-5}]$.** The theorem covers every even-norm constant term, so all power series above these constants split into two irreducibles. At odd norm the pointwise problem remains open. In the disk $|z|\le Y$ at most $O(Y^{14/25}(\log Y)^{12})$ constants can admit a nonsplitting series. The paper also gives estimates on polynomial images and the optimal scale of a bound on the smaller constant norm for a positive proportion of targets. For every odd target the pointwise sieve leaves a possible product of two principal primes.

## What changed on 27 December

[Section 10A](paper.pdf#page=47) makes two changes to the sieve for targets of odd norm. Here $X/2<Na,Nb\le X$.

* For $|z|\le\sqrt X/(\log X)^3$, the exceptional set has size $O(X^{7/25}(\log X)^{10})$. The resulting disk exponent falls from $83/125$ to $14/25$. The new bound requires the prime ideal factors of $(b)$ to have norms exceeding $X^{1/16}$. Section 10 retains the earlier estimate with the larger cutoff $X^{7/50}$.
* A fixed odd target has the required representations if the forward distribution estimate (15) holds at level $2/3$ along an unbounded sequence of scales. The earlier sufficient level was $7/10$. The hypothesis remains open.

## Scope of verification

- **Lean.** [Blocks](lean/Blocks.lean) gives the ideal criterion. [Jet](lean/Jet.lean) and [SeriesCost](lean/SeriesCost.lean) prove that existence at any bound on the smaller constant norm depends only on the constant and linear coefficients. At even norm it suffices to test the two linear coefficients $5,\sqrt{-5}$. [Probes](lean/Probes.lean) rules out a universal finite list at odd norm and zero cost. The exact finite-range result and the asymptotic at every fixed bound in Section 7B use paper arguments.
- **Two finite squares.** [SeriesArithmetic](lean/SeriesArithmetic.lean) covers both coordinates up to 112 in absolute value in the two bases of [Section 11C](Grid.tex). [LinePrime.c](LinePrime.c) checks all 268,468,225 constants per ring through 8192, independently of Lean. See the [expected output](LinePrime8.txt). The individual worst-case witnesses also have Lean proofs.
- **Analytic inputs.** [The fixed model](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/489e07855e437a55eb5760ed3e3204f866c2d5dd/lean/Conjectures/Goldbach/AntoPseriesQnegThirtyfiveUniversalBinaryConjecture/VerifiedBounds.lean) supplies the integral bound. [SieveBounds.py](SieveBounds.py) checks both sets of 967 linear sieve bounds and 363 signed terms using the endpoints as input. The upstream integral proof was not rebuilt here. The field transfer, asymptotic estimates and exceptional set bounds are paper proofs.
- **The two weights.** [CellBounds.py](CellBounds.py) uses integer arithmetic with directed rounding. The two tables have 610 and 850 rows. In each case it checks 4,097 bin lists and 76,274 labelled patterns. The resulting lower margins exceed 0.00328 and 0.0235. The proof of the sieve estimates uses [Cells.tex](Cells.tex).

- **[Lean supplement](cells/README.md).** The second replay covers the finite counting inequality for words, the signs and support of both tables, the polynomial approximation, the integral expansion on strips and sections and the final subtraction with numerical inputs assumed. The integer loops and the distribution estimates are separate.

## Reproduction

Use the [pinned dependencies](../../README.md#checks) and Python 3.10 or later with assertions enabled. The C calculation assumes 32-bit `int`. Run from the repository root. The first Lean replay checks seven modules and 72 axiom reports. The second checks eight modules and 79 reports, including a temporary module generated from the signed tables. Omitting `--replay` checks only the sources and counts.

`SieveBounds.py` fetches `Prices.lean` and `Certificate.lean` from a fixed public revision and verifies both SHA-256 digests. To work offline give it a directory containing these two files as its argument.

```sh
lake exe cache get
lake env python -B paper/class-two-sums/checks/Replay.py --replay
lake env python -B paper/class-two-sums/cells/Replay.py --replay
cd paper/class-two-sums
python -B Blocks.py --test
python -B ZeroCost.py --test
python -B SlopeTests.py --test
python -B OddBounds.py
python -B PrincipalBounds.py
python -B SieveBounds.py
python -B CellBounds.py
cc -O3 -DSIDE=8192 LinePrime.c -o lineprime
./lineprime
tectonic paper.tex
```

First draft on 20 December 2026. First public preprint on 26 December 2026, adding Section 11C. Revised on 27 December 2026 to add Section 10A. OpenAI Codex assisted with the mathematics, writing and verification. This work has not undergone peer review.
