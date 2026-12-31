# Gaps in prime rank among Goldbach summands

lfalive · Research preprint · First draft, first public release and first preprint on 1 January 2027

[Preprint](https://github.com/lfalive/math-papers/blob/d3be34d31b9d4e7d2edf12af68c6e1ef42c34586/paper/prime-ranks/paper.pdf) · [LaTeX](paper.tex) · [中文](README.zh.md) · [Checks](checks/README.md) · [Version history](../../VERSIONS.md#prime-ranks)

Write down the odd primes below an even number $n$ in increasing order. Mark $p$ if $n-p$ is prime. A gap of four ranks means that two positions in the list are four steps apart. It makes no assertion about the numerical difference of the primes.

At $n=30$, the six marks form a single run, from $7$ to $23$. For almost all sufficiently large targets, a proportion $1-o(1)$ of the marks have no marked neighbour.

## Two exceptional set sizes

Let $N$ be large and even, $L=\log N$, $N^{8/33+\varepsilon}\le H\le N/8$ and $n=N+2h$ with $1\le h\le H$. Fix the desired gap $d=d(N)$ before choosing $n$.

* [Theorem 6](paper.pdf#page=17) allows $o(H)$ exceptions. One can retain a proportion $1-o(1)$ of the marks, all isolated in the original list and with rank gaps exceeding $d$, **if and only if $d=o(L)$**. The retained set is closed under $p\mapsto n-p$.
* [Theorem 1](paper.pdf#page=2) allows $O_A(H/L^A)$ exceptions for every fixed $A>0$. The same conclusion holds for $d=o(L/((\log L)^2\log\log L))$. If $M$ is the length of the list, every interval of $b\ge M/L^D$ ranks retains $(1+o(1))\sigma_n b/L$ marks for any fixed $D>0$, where $\sigma_n$ is the Goldbach singular series.
* The stronger exceptional set bound requires $d\le(e^{-\gamma}+o(1))L/\log\log L$ by [a packing argument](paper.pdf#page=18) on highly divisible targets. There is room between the necessary and sufficient estimates.

## Shorter blocks

[Theorems 2 and 3](paper.pdf#page=3) count complete blocks carrying at least $\sigma_n b/(4L)$ retained marks. All widths and offsets with a complete block work simultaneously. With $O_A(H/L^A)$ exceptions at least

$$
\gg_A \frac{\sigma_n M}{(b+\lceil L\rceil)\log L\log\log L}
$$

blocks qualify. With $\tau H$ exceptions for fixed $0<\tau<1$, the bound improves to $\gg \tau\sigma_n^2 M/(b+\lceil L\rceil)$. Even in the latter case, some blocks may have no marks.

[Theorem 4](paper.pdf#page=4) treats an arbitrary sparse graph on the primes fixed before the target is chosen. Its matching bound holds on every interval of polynomial length. To obtain the sharper rank estimates, the paper conditions on the smallest primes, averages arithmetic factors between disjoint edges and makes the removal local to short cells.

## Evidence and limits

The finite [Lean proofs](checks/) cover a rational upper-bound sieve, matching counts, rank and reflection arguments and block inequalities. The twenty modules have 84 axiom reports. The paper proves the asymptotic statements using, among other inputs, the unconditional prime case in the [short-window profile theorem](https://github.com/lfalive/math-papers/blob/4753d0939246799bbc7def433f12b34e48846379/paper/common-summands/Profile.tex) of *Common prime summands for shifted Goldbach problems*, fifth edition.

The estimates leave individual targets and individual short blocks open. This preprint has not been peer reviewed.
