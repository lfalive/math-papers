# Traceless splittings with Gaussian prime determinants

[PDF](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [中文说明](README.zh.md) · [Versions](../../VERSIONS.md#gaussian-trace)

## What changes when both summands have trace zero?

Write $Q=-\det$ and $\rho=1+i$. We seek Gaussian integer matrices $T=W+Y$ of order two with all three traces zero and both $Q(W),Q(Y)$ prime. [Hu's theorem](https://www.wemath.cn/huwei/paper/Hu-0511.pdf) allows equal prescribed determinants for every nonzero target when one drops the trace conditions on the summands. Here if $T$ reduces to the identity modulo $\rho$, precisely one determinant must be associated to $\rho$.

- **Existence.** On paper, every target outside that residue class splits, as does every target with $Q(T)$ square. Section 2 explains the change from the construction in [the Eisenstein case](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/489e07855e437a55eb5760ed3e3204f866c2d5dd/lean/Conjectures/Goldbach/AntoMatSltwoEisensteinPrimeDetUniversalConjecture.lean). Squaring modulo two ceases to be bijective here.
- **Local and integral answers can differ.** Sections 16 and 16A produce many inequivalent targets that realize $(Q(W),Q(Y))=(\rho,3)$ modulo every nonzero ideal but have no integral solution with this pair. They admit other pairs. For $Q(T)=23+10i$ the paper gives two explicit classes with opposite integral answers.
- **What is still open.** For an arbitrary remaining target the prime splitting is unresolved. Theorems 8 and 9 in Sections 11 and 11A save a fixed power in the number of exceptions to existence, with additional bounds on sizes and multiplicities. For each remaining target the paper obtains second norms with at most two prime factors, and more values with up to seven. The prime sieve in Section 15 leaves zero or two inert obstructions. Section 17A explains why one cannot parametrize a linear second value with the first fixed at $\rho$.

## What can be replayed?

| Evidence | Scope |
| --- | --- |
| [Lean declarations](lean/GaussianAudit.lean) | Algebraic reductions, the finite proof for $\lvert\det T\rvert\le 16$ in the identity class, explicit integral and congruence tests, and conditional implications with their hypotheses. |
| [Four additional modules](checks/Replay.py) | Coprime residues, an excluded class, polynomial parity and the rational function obstruction for a prescribed linear value. All files together give 15 modules and 72 axiom reports. |
| [C enumeration](Representatives.c) and [expected report](Representatives4096.txt) | The identity class through $\lvert\det T\rvert\le4096$ without any entry bound. All 6,017,624,537 normalized triples pass. Undoing normalization allows a sign change of the first value. |
| [Two factors](TwoFactorBounds.py), [seven factors](RoughValues.py) | Directed bounds on sieve constants. The distribution estimates and existence results for infinite families are paper arguments. |

The scope section in the [paper](paper.pdf#page=72) distinguishes formal hypotheses from paper proofs. The general even-degree argument for rational maps and the binary quadratic obstruction are paper proofs.

## Reproduction

Use [the pinned dependencies](../../README.md#checks), Python 3.10 or later without `-O`, and a C compiler with 32-bit `int` and 64-bit `long long`. Start at the repository root. The C run can take several minutes. Running `Replay.py` without `--replay` checks only the source list and counts. It needs no Lean installation.

```sh
lake exe cache get
lake env python -B paper/gaussian-trace/checks/Replay.py --replay
cd paper/gaussian-trace
python -B FixedPair.py --test
python -B Solve.py --test
python -B TwoFactorBounds.py
python -B RoughValues.py
cc -O3 -DRADIUS=4096 Representatives.c -o representatives
./representatives
tectonic paper.tex
```

First draft on 20 December 2026. First public preprint on 26 December 2026, including Section 17A. OpenAI Codex assisted with the mathematics, writing and checks. This work has not undergone peer review.
