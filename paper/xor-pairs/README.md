# Partial binary translations and correlations of Goldbach representations

lfalive · [First PDF](https://github.com/lfalive/math-papers/blob/b501c2213eec81af25cdea48b1ce06a3efc2a2ee/paper/xor-pairs/paper.pdf) · [中文说明](README.zh.md) · [Source](paper.tex) · [Digital sieve](Digital.tex) · [Citation](CITATION.cff) · [Versions](../../VERSIONS.md#xor-pairs)

The combinatorial draft dates to 29 December 2026. The digital sieve, first public release and first version marked as a preprint date to 30 December 2026 (UTC+08). This preprint has not been peer reviewed.

## A graph on ordered pairs

Let $A$ be a set of at least two $b$-bit words. A mask $r$ sends $x$ to $x\oplus r$ if that word belongs to $A$ and fixes $x$ otherwise. The same mask acts on both coordinates of an ordered pair of distinct words. Let $a$ be the size of $A$. Write $m_r$ for the number of $x\in A$ with $x\oplus r\in A$ and set $\lambda_r=a-m_r$.

[Theorem 1](paper.pdf#page=2) determines the distance bounds, with infinite diameter for a disconnected graph.

| Question | Answer |
| --- | --- |
| Can one ordered pair reach another? | Yes if and only if their XOR differences agree or both differences have positive loss $\lambda$. Four moves always suffice in this case. |
| Do two moves suffice throughout? | Exactly when no four distinct points of $A$ have XOR zero. |
| Do three suffice throughout? | Exactly when $\lambda_{r\oplus s}<\lambda_r+\lambda_s$ for every two distinct nonzero masks $r,s$ with $m_{r\oplus s}>0$. |

The obstruction to three moves has a [geometric description](paper.pdf#page=4). At least one square with axes $r,s$ must be full, and every other such square must be empty, full or occupied along a single side. [Eight points suffice for diameter four](paper.pdf#page=8). The same section gives a family of graphs of diameter three where one nontrivial cut has an even number of crossing edges in every colour.

For a uniformly random subset of $N=2^b$ words conditioned to have size at least two, [Theorem 5](paper.pdf#page=9) gives

$$
\Pr(\operatorname{diam}\ne 3)\sim\Pr(\operatorname{diam}=4)
   \sim\binom{N-1}{2}(3/8)^{N/4}.
$$

## Correlations at a prescribed mask

Let $A_n$ consist of the words $0\le x<N$ for which $2x+1$ and $n-2x-1$ are prime. [Theorem 6](paper.pdf#page=10) gives the unconditional bound

$$
 m_r\ll_K N(\log b)^{12}/b^4
$$

uniformly for fixed $K>1$, even $4N\le n\le N^K$ and every $0<r<N$. Earlier [binary cube estimates](https://github.com/lfalive/math-papers/blob/e3dc7bd13eee72001a58b0927b22a0870efa37f2/paper/xor-cubes/paper.pdf) concern a sum over directions. Here [Theorem 8](paper.pdf#page=11) selects one colour class of any two-colouring of the bit positions. Its random binary subsums give a probability bound $O_{t,K}(((\log b)^3/b)^t)$ for simultaneous prime values of a fixed number $t$ of nonconstant integral linear forms with distinct roots and coefficients bounded in absolute value by $N^K$.

If the size of $A_n$ exceeds a sufficiently large constant times the correlation bound, the diameter is exactly three for large $b$. This lower bound remains open pointwise. In $[4N,CN]$ with fixed $C>4$, the conclusion holds outside $O_{B,C}(N/b^B)$ exceptions for any fixed $B>0$. [Corollary 7](paper.pdf#page=16) uses the weighted estimate of [Akeno, Theorem 1.1](https://arxiv.org/pdf/2606.29559v2#page=3) at modulus one.

## Verification

[Lean](lean/) verifies the pair classification, the sufficient odd crossing condition, explicit sharp examples, and discrete parts of the binary sieve. The [replay](checks/Replay.py) covers 23 modules and 74 axiom reports. The digital files prove [colour selection at all scales](lean/DigitSelect.lean), the [local moment](lean/DigitMass.lean) and its [global bound](lean/DigitGlobal.lean) assuming an injective prefix code, the three-bit penalty and the numerical parameter conditions in Section 17. The random subset asymptotic, analytic estimates and the application to primes are paper proofs.

[Finite.py](checks/Finite.py) runs breadth-first search on 4,334 translation classes in dimension four. Their translates give 65,519 sets of size at least two. [Sieve.py](checks/Sieve.py) compares the Selberg square and its diagonal form for all 167 nonempty divisor-closed families on four primes, at dimensions one through four. It checks the four affine forms with both choices of free bits for three even targets at each bit length up to six. These small tests are independent of the asymptotic proof.

From the repository root with the pinned Lean version, Mathlib cache and Python 3.10 or later, run

```sh
lake env python -B paper/xor-pairs/checks/Replay.py --replay
python -B paper/xor-pairs/checks/Finite.py
python -B paper/xor-pairs/checks/Sieve.py
cd paper/xor-pairs
tectonic paper.tex
```

OpenAI Codex assisted with the mathematics, formalization, checks and writing.
