# Prime midpoints and simultaneous Sidon selections in Goldbach representations

lfalive · [First PDF](https://github.com/lfalive/math-papers/blob/e41c5245a78c0fe39d84b41c049796e1be43a4ce/paper/prime-midpoints/paper.pdf) · [中文说明](README.zh.md) · [Source](paper.tex) · [Citation](CITATION.cff) · [History](../../VERSIONS.md#prime-midpoints)

First draft, first public release and first preprint on 30 December 2026 (UTC+08). This research preprint has not been peer reviewed.

## Six primes at two neighbouring rows

For instance, $2\cdot8802=2203+15401$ and $2\cdot8808=2803+14813$. The two column means, $2503$ and $15107$, are both prime. The four endpoints have ten different two-term sums. [Page 3](paper.pdf#page=3) continues this example to a branching tree. The step six is forced as the smallest possible positive index difference once both columns and their means exceed three.

[Theorem 1](paper.pdf#page=2) makes **one choice for all surviving indices** outside a fixed set of size $O_A(X/(\log X)^A)$ on each $[X,2X]$, for every fixed $A>0$. It gives primes $p_n+q_n=2n$, $n/4\le p_n\le n/3$.

* For every two surviving indices $n,n+6$ both column means are prime, even if $n+3$ was discarded.
* In every sufficiently late window of length $\lfloor\delta n^{1/3}/(\log n)^{4/3}\rfloor$, the selected endpoints form a Sidon set. Unordered sums include doubles. Keep any subset of those rows. Their sums hit exactly their own targets among all even targets in that window.
* Endpoints and means also avoid prescribed forbidden sets at their respective indices, with budget $\delta n/(\log n)^4$ for a small fixed $\delta>0$.

[Theorem 2](paper.pdf#page=4) allows a prescribed increasing forest. Each edge $n\to m$ has $n<m\le2n$, $6\mid m-n$ and an admissible midpoint. The graph is specified after the exceptional set. An alternative budget gives an exceptional set of size $O(X\exp(-(\log X)^c))$ with some $c>0$ and allows outdegree up to $(\log n)^c$. [Section 8](paper.pdf#page=25) permits both primes to lie within $n^\theta$ of $n$ for $5/8<\theta<1$, with the budgets, exceptional counts and Sidon lengths rescaled to that length.

## Including every large row

[Theorem 5](paper.pdf#page=28) keeps every row and every step-six edge. At exceptional indices only, allow the second prime to be a product of two distinct primes greater than $(2n)^{1/6}$. This applies separately at the endpoint and midpoint indices. The first summand stays prime throughout. The argument works on every admissible forest of bounded degree, with no middle row discarded. [Proposition 6](paper.pdf#page=29) gives the underlying lower bound with a nonnegative finite Fourier weight. [Proposition 7](paper.pdf#page=47) gives a short interval criterion, conditional on a signed sieve estimate.

## Scope and checks

The proofs use the [quadratic Gowers estimates of Leng](https://arxiv.org/pdf/2212.09635v3#page=2) and the [restriction argument of Green and Tao](https://arxiv.org/pdf/math/0405581v2#page=10). Only the short interval extension requires [Teräväinen's short interval preprint](https://arxiv.org/pdf/2610.03707v2#page=2). The analytic estimates and final prime-pair conclusions are paper proofs. The two-prime conclusion on every row remains open.

The [nine Lean files](checks/) cover the finite Fourier identities and equal-lattice mixing, simultaneous pruning, the online construction on abstract lists and the exact conclusion for every subset of a window. [The combined theorem](checks/MidThread.lean) assumes weighted cut and supply bounds. Strict compilation, 25 axiom reports and individual kernel replays used only the standard axioms. [Exact.py](checks/Exact.py) independently checks the displayed tree, all 32 subsets, 13,856 local compatibility tests and 7,371 fourth moment identities.

Run from the repository root with Python 3.10 or later, Lean 4.36.0 and the pinned Mathlib dependency.

~~~sh
python -B paper/prime-midpoints/checks/Exact.py
python -B paper/prime-midpoints/checks/Sieve.py
lake env python -B paper/prime-midpoints/checks/Replay.py --replay --kernel
cd paper/prime-midpoints
tectonic paper.tex
~~~

The author used OpenAI Codex for mathematical development, writing, code and verification.
