# Nineteen pure rows via harmonic components on the labels

Any 19 distinct even targets in $[2^{19},2^{20})$ in the same nonzero residue class modulo 3 have a simultaneous selection with the requirements of [the eighteen-row result](README.md). In the same independent experiment, omitting 3 and then trimming for all 19 red targets, success has probability at least $1/10000$. This adds the full profile $(19,0,0)$. It also implies the 18-row existence result by deletion, though that argument alone does not imply its stated probability bound.

Run `python -B Slice.py` in this directory with Python assertions enabled. Only the standard library, [Check.py](Check.py), [Slice.py](Slice.py) and [slice.txt](slice.txt) are required to check the new rational inequalities. To search for a certificate optionally use `python -B FindSlice.py new.txt` with [Generate.py](Generate.py), NumPy, SciPy and Clarabel. The solver is outside the verification. As before, the proof also depends on the external v5 row calculations and the mathematical deductions below.

## 1. Changes to the moments

Use the notation of [Sections 1–3](README.md), with $n=19$ rows, $h$ of class $H$, $t=h/n$ and $\alpha=4186/4222$ (at most 36 endpoints deleted per list). The set of prescribed sums remains all 19 targets, even on a smaller subproblem. Keep $u_r,s_r,F_T,\mu_r,z_{r,j},Z_{r,j}$ as there. Here $\mu_r$ and $z_{r,j}$ refer to kernels on $r+1$ rows and averaging over the full label set, independently of the current subset size. Put
$$
 K=10^6/4222,\qquad \bar K=(1-t)K+t\,10^6/4444,\qquad T_0=18.20 .
$$

### Two-row means and second moments

Use the two-row formula of [README](README.md), changing 17 ordinary goals to 18. In the new $c(d)$ the term $\gamma$ can be set to the `piG` sequence from [Pad19.py](../Pad19.py) for $1\le d\le16$ (its value is immaterial at 1). It bounds the mean off-diagonal overlap within any such group of neighbours. For $d=17,18$ average the 16-row bound over all 16-subsets, which gives the same bound since each ordered pair occurs equally often.

When using the ordinary list before trimming, require $x\ne y$ for each **external** goal $x+y=s$. An equality $x=y$ is already covered by reflecting the old endpoint in the goal $j$. Add the half-cost midpoint equation only if the even midpoint is absent from the ordinary goals. This convention agrees with or reduces each cost used in the rank calculation. In the off-diagonal upper bound alone one may drop the condition $x\ne y$.

For $k$ neighbours of type $H$ and an incoming row of type $H$, the untrimmed mean cap is
$$
 B'_k=\frac{17}{16}B_{\min(k,17)}
$$
with the $B$ table of [Section 3](README.md). For each pair there are 17 external goals. Omit a uniformly random one. The remaining 16 can be bounded by the largest 16 costs over the entire band for that pair. The endpoint-intersection, midpoint and triple-endpoint costs in the rank upper bound are unchanged. Multiplication by $17/16$ thus covers the full cost after averaging. The ranking calculation of S3 and [RankMeans19.py](../RankMeans19.py) first ranks goals **separately for each pair**. This permits the omitted goal to differ from pair to pair. For $k=18$, average the 17-neighbour result over all 17-subsets.

Let $C_0$ be the smaller of $c(18)$ and, when $h\ge2$,
$$
 \frac{h(h-1)B'_{h-1}/\alpha^2+2h(n-h)c(h)+(n-h)(n-h-1)c(n-h-1)}{n(n-1)}.
$$
Then $\mu_1\le C_0$ and $z_{1,0}\le c(1)\mu_1$. In the ordinary second moment use the mean $\alpha^2 C_0$ before trimming. The off-diagonal factor $m/M_j$ on the fixed old row $j$, previously bounded by 1, averages to at most $\bar K/K$. Hence
$$
 Z_{1,1}\le \alpha^{-3}\left(
 \sqrt{\alpha^2 C_0+(.090\cdot18^2+.0065)\bar K/K}
 +2\sqrt{.0284}\right)^2.
$$

### Three- and four-row inputs

Use the S12 line for each type and the S15–S16 losses, checked by [PhaseBounds.py](../PhaseBounds.py) and explained in [Phase19](../Phase19.md). With $P_i,D_i^2$ there and rows of either type, the required caps after the indicated deductions are

| Expression | Upper bound |
|---|---:|
| $(P_i+P_j)/2-\delta_W(i,j)$ | 57.68 |
| $(P_i+P_j)/2-\delta_U(i,j)$ | 58.4 |
| $(D_i^2+D_j^2)/2-\delta_B(i,j)$ | 102.3 |
| $P_i-\delta_V(i)$ | 57.52 |

For example the first row is the maximum of $54.64-2.08$, $(54.64+69.12)/2-4.20$ and $69.12-13.40$. Use $K_i=10^6/4444$ for $H$ and $K$ for $L$. The numerical inputs are independent of the subset size.

Set $q=(11.80+.85t)/\alpha^3$. The S13 mean bound applied to all triples gives $\mu_2\le q$. For a fixed triple the cap is $12.65/\alpha^3$, so $z_{2,0}\le(12.65/\alpha^3)\mu_2$. By the first loss bound and averaging $K_i$ over the fixed coordinate the conditional third moment is at most $\bar K\cdot57.68/\alpha^7$. Cauchy then gives
$$
 Z_{2,1}\le \sqrt{\bar K\cdot57.68\,q/\alpha^7}.
$$

For $Z_{2,2}$ fix the label of the remaining row, then average the other two over the other 18 labels. Apply the four-shift estimate $U'$ of [Parity19](../Parity19.md) with $d=18$, as a second moment without subtracting the mean squared. As on S16 apply the second loss bound to the nonzero shift terms, using Hölder on positions and row pairs together. The peak factor there is bounded by $K$, while the diagonal $K_i\cdot12.65/4$ can be averaged using $\bar K$. The mean nonzero difference cap is $32.5+45/17\le35.15$, and the repetition proportion is at most $(9+17)/(3\binom{18}2)\le.057$. Consequently
$$
 Z_{2,2}\le \alpha^{-4}\left(
 \bar K\cdot12.65/4+\tfrac34((35.15K)^2\,58.4)^{1/3}+.057 KT_0/8\right).
$$

The four-row bounds are
$$
 \mu_3\le(8.036+1.365t)/\alpha^4,\quad
 z_{3,0}\le(9.401/\alpha^4)\mu_3,\quad
 Z_{3,2}\le\frac{8(95.51+31.53t)+28(87.24+30.05t+\varepsilon)}{36\alpha^6}
$$
with $\varepsilon=44.151K(K+44.151)/10^6$ as in [README](README.md). For the last second moment use $H'$ from [Parity19](../Parity19.md). The repetition proportion is at most $3/16$ and $32.5+45/16\le35.313$. Average the same-sign term using $\bar K$ and the uniform mean cap $9.401$. For the other signs, the last two loss bounds above and S16 with $\lambda=6/5$ give, by Cauchy on the row choices,
$$
 Z_{3,3}\le \alpha^{-5}\left(
 \frac{6.375\bar K\cdot9.401+30\cdot35.313 T_0}{144}
 +\frac34\sqrt{\frac{\bar K T_0}{3.6}
      (2\cdot102.3+1.2^3\cdot57.52)}\right).
$$
This use of 18 neighbours applies to averaged moment constraints on $J_T$ over the global label set. For fixed-label caps and running costs we continue to use the actual $d$ for pairs and the universal triple and quadruple mean bounds.

## 2. A second orthogonal decomposition

Retain the relations for success on nested subsets and the annihilation constraint from [Sections 4–5](README.md), now up to 19 labels. To relate all the averages there, decompose the functions again, this time over the **labels**. This also retains correlations across different support sizes. We give the finite linear algebra argument.

Fix $U$ of size $j\le3$. The remaining $m'=n-j$ labels form a ground set. For each $D$ take the space of functions on its $D$-subsets with values in the Hilbert space of endpoint functions on $U$, using the uniform inner product on subsets. The upward map from size $D$ to size $D+1$ averages the values on the $D$-subsets of its argument. Its adjoint averages over one-label extensions, by double counting.

Call $f$ on $k$-subsets harmonic when it averages to zero over extensions of each $(k-1)$-subset. For $k=0$ take all functions on the singleton space. Lift $f$ to size $D\ge k$ by
$$
 f_D(B)=\binom Dk^{-1}\sum_{V\subseteq B,\ |V|=k}f(V).
$$
Thus the upward map sends $f_D$ to $f_{D+1}$. The adjoint sends $f_{D+1}$ to $\rho_{D,k} f_D$ where
$$
 \rho_{D,k}=\left(1-\frac{k}{D+1}\right)
             \left(1-\frac{k}{m'-D}\right).
$$
Indeed the new terms use a $(k-1)$-subset of $B$ and the extra label. Their sum over labels outside $B$ equals minus their sum over labels in $B$ completing that subset. This subtracts $k$ copies of each old $k$-subset from the total over $m'-D$ extensions. Division by $\binom{D+1}k$ gives the formula.

At every size the space is the orthogonal sum of these lifts for $0\le k\le\min(D,m'-D)$. To prove this by induction, split into the range of the upward map and the kernel of its adjoint. The new kernel is harmonic by definition. The adjoint formula shows that orthogonality of earlier degrees persists, and that a lift dies on reaching size $m'-k+1$. A new nonzero harmonic space at $k>m'/2$, $k<m'$, is impossible since the squared norm after one lift would be $\rho_{k,k}<0$ times the original squared norm. At $k=m'>0$ the adjoint is injective.

Define $L_{D,k}=\binom{m'-D}{k}/\binom Dk$ for the allowed degrees, and zero otherwise. Normalize the harmonic inner product at degree $k$ by dividing the uniform inner product on $k$-subsets by $L_{k,k}$. Write this new product as $[f,g]_k$. For a uniform nested pair $B_D\subseteq B_E$ of sizes $D\le E$ in the allowed range,
$$
 \mathbb E\langle f_D(B_D),g_E(B_E)\rangle=L_{E,k}[f,g]_k .
$$
Indeed the squared norm of a lift is multiplied by $\rho_{D,k}=L_{D+1,k}/L_{D,k}$, and averaging over $B_D$ inside $B_E$ simply lifts to level $E$. Distinct degrees have zero cross product. We also average these inner products uniformly over $U$ of size $j$. Equivalently take the direct sum over $U$ with uniform weights.

## 3. Translating to the program

Use $D=d-j$ for a $d$-row set $S$ containing $U$. Write $p_{d,k}$ for the harmonic coefficients of $P_U G_S$ as a function of $S\setminus U$. Similarly use $f_{r,k}$ for the coefficients of $P_U F_T$ on the $R=r+1-j$ layer, for $j\le r\le3$. Suppress the index $j$ on coefficients. The function `weight(d,j,k)` returns $L_{D,k}$.

At fixed degree $k$, the contributions to $x_{d,j}$, $t_j$ and $z_{r,j}$ of [README](README.md) are respectively
$$
 \binom dj L_{D,k}[p_{d,k},p_{d,k}]_k,\quad
 \binom dj L_{D+1,k}[p_{d,k},p_{d+1,k}]_k,\quad
 s_r^2 L_{R,k}[f_{r,k},f_{r,k}]_k .
$$
Use zero for unavailable coefficients. These formulas use the uniform law of $U$ first, followed by the uniform nested subsets containing it. The middle expression is the cross product denoted by `u[j]` in the code. At $j=0$ the unscaled degree-zero vectors have means $g_d,\mu_r/s_r$ against the constant one.

For $d\ge r+1$ the contribution to $a_{r,d,j}$ is $L_{D,k}[p_{d,k},f_{r,k}]_k$ since the conflict average lifts to size $D$. For $d\ge r$ that to $b_{r,d,j}$ is
$$
 \left(1-\frac{k(m'-k+1)}{R(m'-D)}\right)L_{D,k}[p_{d,k},f_{r,k}]_k .
$$
Indeed, lifting to size $D+1$ averages the old and incoming parts with weights $1-\lambda,\lambda$, where $\lambda=R/(D+1)$. In the inner product with the old success projection this gives $L_{D+1,k}$ times the harmonic product. Solving for the incoming term gives the coefficient $1+(\rho_{D,k}-1)/\lambda$. When $d=r$ only the incoming term occurs and $\lambda=1$, so the same formula works without an old term.

Only $k\le4-j$ is needed for the conflicts. The matrices in the first loop of `system` are the Gram matrices in this harmonic product at fixed $j,k$ for
$$
 p_{d,k},\quad p_{d+1,k},\quad
 (f_{r,k})_{\max(1,j,j+k-1)\le r\le3},
$$
using the second vector only when it exists and $d+1<n$. Adjoin one at $j=k=0$. Multiply each vector by a positive power of two (allowing negative exponents), using `normalize` of $\binom dj L_{D,k}$ for $p_{d,k}$ and of $L_{R,k}$ for $f_{r,k}$. The adjacent coefficient formulas divide out both factors. These scalings only improve conditioning. For the remaining degrees of success use the residual two by two Gram matrix after subtracting the contributions through $4-j$ from $x_{d,j},y_j,t_j$. If the old residual mass is zero because $\min(D,m'-D)\le4-j$, the residual cross product vanishes. The pooled endpoint levels four and above use the original two by two matrix.

The remaining constraints follow from [Sections 4–5](README.md) with the fixed-label caps of Section 1 above. In particular the annihilation estimate is applied to the **sum** of all degrees. The moment comparisons in `moments` round square and cube roots upwards. By the chosen normalizations, each diagonal for success is bounded by 1 and each conflict diagonal by $z_{r,j}/s_r^2<4$. This follows from the displayed moment bounds and the nonnegativity of the projection masses. The other matrix entries are bounded by Cauchy, and all variables have modulus at most 20 as required in [the residual calculation](README.md).

One certificate gives a lower bound for every $h$ from 0 through 19. The last line of `Slice.py` reports 1141 variables, 330 positive semidefinite blocks, 3272 multiplier entries and a minimum floor of 593972 in units $10^{-9}$, attained at $h=16$. Thus the asserted positive probability holds across the full band.

## 4. Lean scope

[SliceHarmonic.lean](../../lean/SliceHarmonic.lean) proves the scalar label argument for arbitrary finite ground sets in Lean 4.36.0 with Mathlib. The main results are `decomposition`, `orthogonal`, `parseval`, `lift_value`, `nested_pair`, `incoming_pair` and `incoming_top`. They cover existence of harmonic expansions, inner products on one and two consecutive layers, and the coefficient for supports containing an incoming label, including the degree that disappears when the old layer is one short. The finite-dimensional argument for existence uses the deletion sum and its adjoint with rank-nullity. The vector-valued assembly over endpoint choices, the remaining probabilistic estimates, row calculations and semidefinite certificate are outside that formalization.
