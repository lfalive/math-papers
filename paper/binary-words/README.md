# Goldbach pairs containing all binary words

lfalive · [Preprint](https://github.com/lfalive/math-papers/blob/38768cb7ae5cc050240fe965b67458b76c19864e/paper/binary-words/paper.pdf) · [中文说明](README.zh.md) · [LaTeX](paper.tex) · [Proofs and checks](checks/) · [Citation](CITATION.cff) · [History](../../VERSIONS.md#binary-words)

The first draft and first public preprint date to 1 January 2027 (UTC+08). This preprint has not been peer reviewed.

Let $X=2^k$ and $N$ be even in $[X,2X)$. In a prime pair $p+q=N$ take $X/4\le p<X/2$. Search the low $k$ bits of each summand separately for words of length $h$, including zeros at either end. A word must occur in consecutive positions without wrapping around. Write $m=2^h$.

## How often are both strings complete?

Choose a representation uniformly. When $k/m-\log m\to t$ is finite, [Theorem 1](paper.pdf#page=2) shows that, outside an exceptional set of $O_A(X k^{-A})$ targets for every fixed $A>0$, the two numbers of missing words tend jointly to independent Poisson variables of mean $e^{-t}$. The chance that both strings are complete tends to

$$
\exp(-2 e^{-t}).
$$

[Sections 2–7](Distribution.tex) treat the dependence caused by subtraction. A string seen on one side restricts what the opposite side can show at nearby positions. The proof bounds the overlaps using the digits of the target and transfers tests involving few positions from fair bits to prime pairs.

## Can one still find a complete pair?

At $h=\lfloor\log_2 k\rfloor-1$ there are at most $X\exp(-c k/\log k)$ complete pairs for every target. Existence at this length remains open for large targets. The following shorter lengths are attainable.

- At $h=\lfloor\log_2 k\rfloor-3$, [Theorem 2](paper.pdf#page=2) gives a pair of primes for all but $O(X\exp(-(\log X)^{.14}))$ targets. Prescribe a low block in the first prime and a high block in the second. [Sections 8–10](Forcing.tex), [11](Characters.tex) and [12–13](Short.tex) estimate primes in the resulting short intervals and progressions.
- At $h=\lfloor\log_2 k\rfloor-6$, [Theorem 3](paper.pdf#page=2) works for every sufficiently large target if $q$ may also be a squarefree product of two primes greater than $N^{.092}$. [Section 14](Union.tex) proves a lower bound on an arbitrary union of $r$ disjoint intervals in a fixed proportional interior having total length at least $N^{.973}\sqrt r$. Different complete strings give the intervals.

The prime estimates and the sieve use the [second edition of the earlier digit paper](https://github.com/lfalive/math-papers/blob/dc7291155de1b5926e2548a16a8c4dbee171270c/paper/prime-digits/paper.pdf). The analytic and probability arguments are paper proofs.

## A finite range

[Section 15](Finite.tex) proves existence at the longer length $h=\lfloor\log_2 k\rfloor-1$ for all 133,693,440 even targets from $2^{20}$ through $2^{28}-2$. Here $h=3$. Lean checks the prime pairs and the word coverage using integer masks. [Verification instructions](checks/README.md) separate this finite proof, the general combinatorial lemmas and independent computations.

The author used OpenAI Codex for mathematical development, writing, code and verification.
