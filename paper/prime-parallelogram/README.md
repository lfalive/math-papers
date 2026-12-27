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

## Omitting the prime 2

[Theorem 4](paper.pdf#page=13), added in v3, classifies the solutions if we require the equation only for distinct odd primes. In addition to the square function there are three cases.

- For any complex $a$, take 1 on odd numbers, $a$ on twice an odd number and $4-a$ on multiples of four.
- Multiply the factor $-2$ for even numbers by the factor $-3$ for multiples of three, using 1 for each absent factor.
- Take any multiplicative function vanishing at all primes and at every sum or positive difference of distinct odd primes.

With $f(0)=0$, even one odd diagonal test leaves just the square, the first family with $a=4$ and the last case. [Proposition 3](paper.pdf#page=16) characterizes the forced zeros of the last case. They are precisely the integers having a unitary divisor that is prime or is a sum or positive difference of distinct odd primes.

[Corollary 2](paper.pdf#page=13) shows that adding **only the pair $(3,2)$** to the strict odd tests recovers the two solutions of Theorem 1. This pair cannot be omitted. The indicator of $\{1\}$ passes all other tests, even the diagonal ones with $f(0)=0$.

## Determination from distant sums

Drop multiplicativity and prescribe square values at zero and at primes. For each pair $p\ge q$, join $p+q$ to $p-q$. With $I=[2X,2X+X/(\log X)^B]$, keep equations with sum in $2I$. For almost all $2\le m\le X$, the least number of sums one must delete to leave $f(2m)$ undetermined is asymptotic to the number of $y\in I$ for which $y\pm m$ are both prime.

[Theorem 3 and Corollary 1](paper.pdf#page=8) prove this by assigning paths with at most seven edges and pairwise disjoint internal vertices. The exception count saves any fixed power of the logarithm. The argument uses quantitative Gowers uniformity of the primes. It allows exceptional targets and gives no proof of binary Goldbach. The [seven-edge example](paper.pdf#page=12) determines $f(66)$ using sums between 400,000 and 420,000.

## What the checks cover

[Version 1](https://github.com/lfalive/math-papers/blob/b09fd1eb5752491857f4267c9534f92d21c96cf4/paper/prime-parallelogram/paper.pdf) gave the paper proofs of all three theorems and verified the classification in Lean under two arithmetic inputs. [Appendix A](paper.pdf#page=17), added in [v2](https://github.com/lfalive/math-papers/blob/72e09c1ed6b98336cf65fd6b0ddc502142614562/paper/prime-parallelogram/paper.pdf), gives a second sieve using Ramanujan sums. The accompanying Lean code now proves [Theorem 1](paper.pdf#page=1) with both inputs discharged. The sparse tests and the disjoint paths remain paper proofs.

- [PPrime](lean/PPrime.lean) proves that every integer $x>10{,}000$ has a smaller odd prime $q$ for which neither $x+q$ nor $x-q$ has a prime power divisor $r^j>10{,}000$ with $j\ge2$.
- [PLift](lean/PLift.lean) proves the recovery step for every $n=\ell^j$ with $j\ge2$ and every odd prime $q\ne\ell$ up to $Y$, where $Y=n$ if $\ell=2$ and $Y=4n$ otherwise. The larger prime can be arbitrarily large.
- The main declarations are `PrimeLaw.strict_solutions`, `PrimeLaw.with_one_diagonal` and `PrimeLaw.all_pairs`. The arithmetic inputs use a Chebyshev lower bound and the prime number theorem in a single fixed progression from Mathlib.

- Under `PrimeLaw.OddPairs`, [OClass](lean/OClass.lean) gives `strict_iff`, `one_diagonal` and `all_iff`. [OBlock](lean/OBlock.lean) proves `forced_zero` and `dyadic_iff`. [OSingle](lean/OSingle.lean) checks sufficiency and both counterexamples when $(3,2)$ is omitted.

From the repository root with the pinned Mathlib dependencies available, run

```sh
python -B paper/prime-parallelogram/check.py
lake env python -B paper/prime-parallelogram/lean/verify.py --replay
tectonic paper/prime-parallelogram/paper.tex
```

The Python arithmetic check uses only the standard library. It matches the 85 branch-specific prime pairs in the table to the Lean witnesses, checks primality by trial division, verifies the four linear combinations on page 14 and the two factorizations, and checks the examples and elementary bounds. The Lean 4.36.0 check compiles 26 modules in a fresh directory and checks 161 declarations for axiom dependencies. The option `--replay` also runs Lean’s checker on the local declarations.

First draft, first public preprint, v2 and v3 on 27 December 2026. The full Lean proof of Theorem 1 and Appendix A first appear in v2. The classification for odd primes, the single-pair criterion and the forced zeros first appear in v3. This preprint has not been peer reviewed. OpenAI Codex assisted with research, formalization, checking and writing.
