# Uniform selections in bands 16, 17 and 18

Set $N=2^k$. Take any $n$ distinct even integers in $[N,2N)$ with $n$ as in the table. One can choose a pair of primes summing to each target with the smaller prime at most $N/2$. All endpoints are distinct and all unordered sums of two endpoints are distinct, including doubles. The three simultaneous guarantees each increase the unrestricted batch size of [Whole](../Whole.md) by one.

| $k$ | $n$ | Certified floor in units of $10^{-9}$ | Variables | Gram matrices | Multiplier entries |
|---|---:|---:|---:|---:|---:|
| 16 | 9 | 12008843 | 461 | 110 | 1232 |
| 17 | 11 | 43622183 | 597 | 154 | 1640 |
| 18 | 14 | 27732443 | 801 | 220 | 2252 |

Each probability refers to independent uniform choices on **trimmed** lists. Omit the prime 3, use both endpoints in every list, and remove each pair having a doubled endpoint equal to another target of the full batch. Uniform choice of a remaining endpoint induces uniform choice of a remaining pair. Each pair has two distinct endpoints since the smaller prime is strictly below $N/2$. At most $2(n-1)$ endpoints are lost per row. For smaller batches one may adjoin fresh targets and restrict the resulting selection, giving existence.

Run `python -B Lower.py` from this directory with assertions enabled. Files needed are [Lower.py](Lower.py), [Check.py](Check.py), [Slice.py](Slice.py) and [lower16.txt](lower16.txt), [lower17.txt](lower17.txt), [lower18.txt](lower18.txt). Verification uses only standard Python integer and rational arithmetic. [FindLower.py](FindLower.py) and [Generate.py](Generate.py) optionally search for certificates with Clarabel, NumPy and SciPy. These computations check the final system, leaving the earlier row inputs and the derivation below separate.

## Inputs

No numerical input for a new prime row is used. Full endpoint lists are taken for **all** target residues, including multiples of 3. In the notation of [Small](../Small.md) and [SmallInputs.py](../SmallInputs.py), the constants for $k=16,17,18$ respectively are

| $k$ | $m$ | $E$ | $D$ | $T$ | $R$ | $G$ | $t$ | $b$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 714 | 78.285 | 97.122 | 161.1 | 145.3 | 321.532 | 177 | 132 |
| 17 | 1278 | 38.649 | 48.042 | 79.4 | 68.3 | 169.388 | 168 | 108 |
| 18 | 2328 | 19.024 | 23.176 | 37.9 | 32.6 | 87.194 | 150 | 150 |

These bound list length from below, difference square and cube sums by $E$ and $D^2$, single-direction and three-position mean by $T,R$, and nonzero difference peak by $G$. As before the moment units are $10^{-6},10^{-12}$. The transform errors are those of [Small](../Small.md), already included in the quoted caps. The two final columns are threshold and total excess in thousandths with normalization $m$. Thus with $K=10^6/m$ the bound on off-diagonal mass for $j$ distinct goals is
$$
 X_j=\min\{ Gj(j-1)/K,\ (tj+b)(j-1)/1000\} .
$$
Each nonzero difference is used at most $j-1$ times. Use the integer overlap and parity checks of [WholeRows.py](../WholeRows.py) in [Whole](../Whole.md), also given on S4, with the following caps.

| $k$ | $\pi$ | $\gamma$ | $\beta$ | $P$ |
|---|---:|---:|---:|---:|
| 16 | .038 | .411 | .547 | 5954 |
| 17 | .033 | .401 | .522 | 1376 |
| 18 | .030 | .395 | .507 | 304 |

The same bounds apply to every pair or row independently of the batch size. In particular the cap $P$ on the parity-restricted cubic sums is at least $D^2/2$.

## From rows to the harmonic constraints

Put $\alpha=1-2(n-1)/m$, so the loss factor per endpoint sample is at most $\alpha^{-1}$. Use [the support indicators and projection notation](README.md), keeping the full prescribed set throughout. Take
$$
 (u_1,u_2,u_3)=(4/m,48/10^6,48/10^6),\quad
 (s_1,s_2,s_3)=(5,35a,15a),\quad a=2^{19-k}.
$$

**Two rows.** For any $d$ old rows and a fixed incoming row combine their endpoint vectors as in [Gram19](../Gram19.md), using the overlaps of [Whole](../Whole.md). The prime support is the whole set of primes in $(3,2N)$ in all residues. The goals are the other $n-1$ targets, which include the old one and so account for equal endpoints by reflection. An additional even midpoint is in the band and distinct from these two row labels. Count it at half cost only when absent from the list. Thus use
$$
 c(d)=\alpha^{-2}\left(
 \sqrt{(\gamma+(1-\gamma)/d)((n-1)\beta+X_{n-1})}
 +\beta/2+2\pi\right).
$$
Here the off-diagonal estimate $X_j$ drops the prime support condition. The argument for [the two-row conditional second moment](README.md) gives
$$
 \mu_1\le c(n-1),\quad z_{1,0}\le c(1)\mu_1,\qquad
 Z_{1,1}\le\frac{(\sqrt{\alpha^2 c(n-1)+(X_{n-1}+X_n)/2}+2\sqrt\pi)^2}{\alpha^3}.
$$

**Three rows.** Apply the three-position estimate from [Small](../Small.md), the parity inequality of [Whole](../Whole.md) and the four-shift second-moment argument from [README](README.md). The signs, repeated positions and four shifts are independent of the classes of the targets. The repeated pair among the four shifts is possible at just one doubled position, and only when one label is the midpoint of the others. This gives
$$
 \mu_2\le R/\alpha^3,\quad z_{2,0}\le R\mu_2/\alpha^3,\quad
 Z_{2,1}\le\sqrt{KPR}/\alpha^5,\quad
 Z_{2,2}\le\frac{KR/4+3(K^2G^2P)^{1/3}/4+KT/24}{\alpha^4}.
$$

**Four rows.** The basic bounds from [Batch20](../Batch20.md) suffice. For the high-order moment the coincidence fraction among six shifts is at most $8/36$ and $KE\ge GT$. The one-sign-change estimate uses $D\sqrt{KT}$. Hence
$$
 \mu_3\le E/\alpha^4,\quad z_{3,0}\le E\mu_3/\alpha^4,\quad
 Z_{3,2}\le D^2/\alpha^6,\quad
 Z_{3,3}\le\frac{(2KE+7GT)/36+3D\sqrt{KT}/4}{\alpha^5}.
$$

**Final step.** For each band use [the harmonic expansion on the labels](Slice.md) with $n$ in place of 19, including the same correlation and annihilation constraints. All three input mean caps for fixed incoming rows are the indicated $c(d),R/\alpha^3,E/\alpha^4$. The three means are stored in units $1,2a,2a$ respectively. With these scales every variable of the actual solution has modulus at most 20. Indeed [Lower.py](Lower.py) checks this for the means, and it checks that each $z_{r,j}/s_r^2$ is bounded by 4 using the highest second-moment inequality for that support size. All success masses are bounded by one and the cross products by Cauchy. Consequently the integer Schur and rational residual tests of [Check.py](Check.py) apply unchanged. Each of the three floors in the table exceeds $10^6$, so in all three cases the probability is at least $1/1000$.

This argument uses the already checked scalar harmonic identities and the external row inputs of [Whole](../Whole.md). The total application and the three new certificates have not been checked in Lean.
