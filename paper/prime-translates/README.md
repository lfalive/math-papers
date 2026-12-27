# Avoiding logarithmically many prime translates

**lfalive** · First preprint, 27 December 2026 · [中文说明](README.zh.md) · [PDF](paper.pdf) · [Version history](../../VERSIONS.md#prime-translates) · [Citation](CITATION.cff)

How many even targets in $(2X,3X]$ are missed if one summand must belong to a set of at most $K\log X$ odd primes up to $X$? We use $X$ as the denominator, so the largest possible missed fraction tends to $1/2$. The results leave open a singly exponential lower bound for all choices. An omitted target can have a Goldbach representation with both primes outside the specified set.

## Results

- **Every choice.** [Theorem 1 and Corollary 1](paper.pdf#page=1) give at least $X\exp(-D(1+K)\exp(4 C_2 K))$ missed targets for each fixed $K\ge 1$ and all large $X$, with $C_2$ the twin prime constant. For $C\log H$ arbitrary integer shifts of polynomial diameter in an interval of length $H$, the double exponential uses $2C$ in place of $4C_2K$. Every missed translate counted there can be required to have a small prime divisor.
- **Sieve argument.** Two additional divisor variables control a Fourier integral under a squared weight. This allows the support of each copy of the weight to approach one half. [Section 7](paper.pdf#page=13) determines the degree needed for the variational inequality up to fixed factors.
- **Random choice.** [Theorem 4](paper.pdf#page=15) determines the smallest possible limiting mean when sampling a uniform subset of size asymptotic to $K\log X$ without replacement from any pool of $N$ odd primes up to $X$, with $N/\log X\to\infty$. The missed fraction concentrates around the mean. The pool of all odd primes attains the bound. For pools of positive relative density, equality is equivalent to asymptotic uniformity on the reduced residues modulo each fixed squarefree integer.
- **Sparse pools and constants.** Under the same uniformity tests, sparse pools can realize [every limiting value](paper.pdf#page=21) between the optimum and $1/2$. [Corollary 2](paper.pdf#page=20) shows that a universal lower bound $X\exp(-AK)$ valid at every fixed $K\ge1$ would require $A>2.46$.

The deterministic estimate refines [Aquila's interval theorem](https://hexagonmath.org/pdf/2612.00379v2) using its divisor moments. The same singular-series transform as in the random model occurs for an initial segment of small prime summands in [Aquila's separate paper](https://hexagonmath.org/pdf/2612.01859v1). Here equality for dense pools follows from a six-form mean-square calculation using [Green and Tao, Corollary 1.7](https://arxiv.org/pdf/math/0606088#page=10). See the [references](paper.pdf#page=23) for the other inputs.

## Verification

The [Lean files](lean/) cover the continuous variational inequality and matching construction in Theorems 2 and 3. The last two files verify the inequality on each finite residue orbit and the equality test on the orbit where every odd coordinate is nonzero. The smooth sieve estimate, prime asymptotics, sampling and limiting results have paper proofs. The full list of formal checks is in [verify.py](lean/verify.py).

From a Mathlib project matching Lean 4.36.0, replace PAPER with the path to this directory and run

~~~text
lake env python -B PAPER/lean/verify.py --replay
python -B PAPER/FiniteBound.py
~~~

The first command compiles 17 modules in an empty temporary directory, checks 102 declarations for axiom dependencies and runs the Lean checker. The second uses exact rational arithmetic from the Python standard library to verify the constants in [Corollary 2](FiniteBound.py). Build [paper.tex](paper.tex) with [Typical.tex](Typical.tex) beside it using Tectonic.

This preprint has not been peer reviewed. The author used OpenAI Codex for research, checking and preparation.
