# The parallelogram equation on prime pairs

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/) · [Arithmetic checks](check.py) · [中文说明](README.zh.md) · [Versions](../../VERSIONS.md#prime-parallelogram)

## Which pairs determine the function?

Let $f$ be complex-valued, with $f(1)=1$ and $f(ab)=f(a)f(b)$ whenever $a,b$ are coprime. Suppose that for all primes $p>q$,

$$
f(p+q)+f(p-q)=2f(p)+2f(q).
$$

[Theorem 1](paper.pdf#page=1) gives exactly two possibilities on the positive integers. One is $n^2$. The other takes value 1 on odd numbers, 0 on twice an odd number, and 4 on multiples of four. Prescribe $f(0)=0$ and add any single diagonal test $p=q$ to leave only the square function.

[Pak and Kang](https://arxiv.org/abs/2302.04037v3) use binary Goldbach in their proof with diagonal tests. [Park’s survey, Theorem 3.8](https://krims.kangwon.ac.kr/cms/etcResourceDown.do?key=%24cms%24IwfVAZgOgBwEwGZA&site=%24cms%24NYJwlgtgzkA#page=6) asks about removing the hypothesis. Our proof uses a table of small pairs and a sieve that first determines all prime values. It then recovers a higher prime power from a suitable multiple of it. See the [example with 10,201](paper.pdf#page=5).

[Theorem 2](paper.pdf#page=6) shows how few equations suffice. For each large prime $p$ one can choose a single smaller prime $q$, adding a second test at an infinite sequence of primes that can grow arbitrarily fast. If only finitely many rows have a second test, infinitely many multiplicative solutions survive even with all diagonal equations.

## Determination from distant sums

Drop multiplicativity and prescribe square values at zero and at primes. For each pair $p\ge q$, join $p+q$ to $p-q$. With $I=[2X,2X+X/(\log X)^B]$, keep equations with sum in $2I$. For almost all $2\le m\le X$, the least number of sums one must delete to leave $f(2m)$ undetermined is asymptotic to the number of $y\in I$ for which $y\pm m$ are both prime.

[Theorem 3 and Corollary 1](paper.pdf#page=8) prove this by assigning paths with at most seven edges and pairwise disjoint internal vertices. The exception count saves any fixed power of the logarithm. The argument uses quantitative Gowers uniformity of the primes. It allows exceptional targets and gives no proof of binary Goldbach. The [seven-edge example](paper.pdf#page=12) determines $f(66)$ using sums between 400,000 and 420,000.

## What the checks cover

The paper proves all three theorems without assuming a prime-pattern conjecture. Lean 4.36.0 verifies the two models, the initial algebra, all 47 rows of [Table 1](Offsets.tex), the induction through 10,000 and the implications from two arithmetic inputs to the classification and diagonal conclusion. Those inputs are `PrimeStep` and `PowerStep` in [PTransfer.lean](lean/PTransfer.lean). Lemmas 4 and 5 establish them on paper. The sparse tests and the disjoint paths are also paper proofs.

From the repository root with the pinned Mathlib dependencies available, run

```sh
python -B paper/prime-parallelogram/check.py
lake env python -B paper/prime-parallelogram/lean/verify.py
tectonic paper/prime-parallelogram/paper.tex
```

The Python arithmetic check uses only the standard library. It matches the 85 branch-specific prime pairs in the table to the Lean witnesses, checks primality by trial division, and verifies the examples and elementary bounds. The Lean replay compiles four modules in a fresh directory and checks 25 declarations for axiom dependencies.

First draft and first public preprint on 27 December 2026. This preprint has not been peer reviewed. OpenAI Codex assisted with research, formalization, checking and writing.
