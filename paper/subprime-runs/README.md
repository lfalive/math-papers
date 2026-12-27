# Prime frequencies in Conway’s subprime Fibonacci sequences

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/) · [中文说明](README.zh.md) · [Versions](../../VERSIONS.md#subprime-runs)

## A necessary condition for nonperiodicity

Start with two positive integers. Add the preceding two terms. Keep a prime sum and divide a composite sum by its least prime factor. The question whether every orbit eventually becomes periodic remains open.

On a nonperiodic orbit, a tail decomposes into runs, each comprising two odd sums followed by at least one even sum. Over the first $N$ runs, let $H_N$ count the prime sums and $J_N$ the runs where both odd sums are prime. A composite sum that produces a prime quotient still counts as composite. We prove

$$
H_N-2\theta N-2\eta J_N\longrightarrow+\infty,\qquad
\theta=0.316180751\ldots,\qquad \eta=0.086494442\ldots .
$$

In particular, the lower density of primes among the **odd sums** is at least $\theta$. No bound on the frequency among all time steps is implied. Discarding any fixed initial block of runs changes the excess by a bounded amount.

[Guy, Khovanova and Salazar, Section 4](https://arxiv.org/pdf/1207.5099v2#page=7) supply the run analysis, eventual coprimality and four factors for consecutive run maxima. Multiplying those factors gives a comparison bound of $\log(3/2)/(2\log3)=0.184535\ldots$ by our calculation. The new estimate keeps track of the residues modulo three and uses ten linear forms. Proposition 4 concerns the relaxed matrix inequalities. It gives no assertion that an integer orbit can keep repeating a critical cycle.

## Related frequency bounds

**Bibliographic note, 27 December 2026.** The [prime and composite count](https://github.com/lefttosolve2/open-math-agents/blob/8ac22e4b8099151283bad4f7aa8d6a0c796ebd09/reductions/Arxiv.1207.5099.conjecture.R1.lean) credited to perturbedmuffin and the [divisor-weighted criterion](https://github.com/lefttosolve2/open-math-agents/blob/009180db74e0017b4893fcbcaf8f67c40ed893f2/reductions/Arxiv.1207.5099.conjecture.R2.lean#L275-L302) credited to qtyan0721 appear in the Open Math Agents repository. I inspected the statements without rebuilding that project.

By the contrapositive of the second criterion the cumulative score on a nonperiodic orbit tends to $+\infty$. It adds 9 at a prime sum, subtracts at least 4 at an odd composite sum and adds zero at an even composite sum. Along our runs it is bounded above by $13H_N-8N+O(1)$, giving $\liminf H_N/(2N)\ge4/13$. Our bound raises this unweighted threshold and adds the $J_N$ correction. The earlier score also distinguishes the least prime factors of odd composite sums.

## What is checked

- **Exact factors.** The paper derives the three factors from eigenvalues. [certificate.py](checks/certificate.py) uses rational intervals and checks 216 transitions, 560 target rows and 1,946 strict endpoint inequalities. Five further row identities are proved algebraically in the paper. The script checks their matrices and characteristic polynomials, the displayed decimal intervals and the rounded table.
- **Rational theorem in Lean.** In [SubprimeSlope](lean/SubprimeSlope.lean), `SubprimeIndependent.Envelope.nonperiodic_frequency` constructs a segmentation satisfying `ActualSegments` under the positivity and nonperiodicity assumptions. The theorem `frequency` applies to every segmentation with that property under the same assumptions. For every fixed $K\ge0$, all sufficiently large $N$ satisfy $25000H_N>15809N+4324J_N+K$. Thus $H_N/(2N)>0.31618+0.08648J_N/N$ eventually. The algebraic factors and their optimality in the real matrix system are paper arguments.
- **Proof structure.** [SubprimeSegments](lean/SubprimeSegments.lean) constructs the runs. [SubprimeEnvelope](lean/SubprimeEnvelope.lean) checks the ten rational forms with integral arithmetic. [SubprimeOperator](lean/SubprimeOperator.lean) extends six lengths to all lengths. [SubprimeArithmetic](lean/SubprimeArithmetic.lean) transfers the bound to the actual recurrence. Lean checks both signs of each label and repeats rows so that every label has three entries.

## Reproduction

From the repository root use the [pinned dependencies](../../README.md#checks) and Python 3.10 or later with assertions enabled. The replay recompiles eight modules in a temporary directory and checks 30 axiom reports. Without `--replay` it only counts sources and reports.

```
lake env python -B paper/subprime-runs/checks/Replay.py --replay
python -B paper/subprime-runs/checks/certificate.py
cd paper/subprime-runs
tectonic paper.tex
```

First draft and first public preprint on 27 December 2026 (UTC+08). OpenAI Codex assisted with the mathematics, writing and verification. This work has not undergone peer review.
