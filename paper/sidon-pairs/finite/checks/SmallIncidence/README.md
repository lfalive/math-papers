# Residues and conditional success on the last three layers

## Statement

Set $N=2^k$. Choose $n$ distinct even integers in $[N,2N)$, with no restriction on their span. Count the targets in the two nonzero residue classes modulo three, in decreasing order $A\ge B$, and put $C=n-A-B$. In each entry below, all batches satisfying the condition have simultaneous prime representations with smaller prime below $N/2$. All $2n$ endpoints are distinct and all unordered two-term endpoint sums, including doubles, are distinct.

Each row lists sufficient alternatives. For example $(12,1)$ denotes $A=12,\ B\ge1$. The floor is a lower bound in units of $10^{-9}$ on the success probability for **every fixed batch** in the stated classes. The last column concerns the fraction of all unordered $n$-element target sets in the band that fall in these classes.

| $k$ | $n$ | $A$ at most | Further alternatives $(A,B_{\min})$ | Classes | Floor | Fraction at least |
|---:|---:|---:|:---|---:|---:|---:|
|16|10|9| |35/36|2441578|0.9999662279|
|16|11|7|(8,1), (9,2)|36/42|11318651|0.9960207747|
|16|12|6|(7,2), (8,3)|34/49|198688|0.9539535893|
|17|13|11|(12,1)|54/56|1399549|0.9999824691|
|17|14|9|(10,1), (11,2)|55/64|691186|0.9988096210|
|17|15|7|(8,1), (9,2), (10,4)|50/72|332768|0.9797364716|
|18|16|14|(15,1)|79/81|1288529|0.9999992113|
|18|17|13|(14,2)|82/90|631432|0.9999489683|
|18|18|11|(12,1), (13,3), (14,4)|82/100|641204|0.9989233653|

Use the independent experiment of [Lower](../Flag/Lower.md) and [Deletion](../Flag/Deletion.md). Each row consists of all representations with smaller prime below $N/2$ and both primes greater than 3. Delete a representation if either doubled endpoint equals another target in the full batch. Choose uniformly among the remaining representations of each row. All displayed probability floors exceed $1/10000$.

The unrestricted batch sizes in Theorem S5 are $9,11,14$ for these bands. Theorem S6 increases them to $9,12,15$. The sizes in each new group of three are one, two and three beyond the S6 size for that band. The [separation](../Flag/Separated.md) and [terminal interval](../Flag/Window18.md) statements of S6 apply to all residue classes in their own ranges. Here the residue conditions apply throughout each band, including to sets meeting both ends of the band. The excluded profiles are outside this argument. In particular the unrestricted all-pure batches at the new sizes remain open by these estimates.

The fraction uses the actual numbers $r,t,z$ of even targets in the three residue classes with $z$ counting multiples of three. A profile accounts for
$$
 \left(\binom rA\binom tB+[A\ne B]\binom rB\binom tA\right)\binom zC
$$
sets. Sum over the indicated profiles, divide by $\binom{N/2}n$ and round down. These counts give no weight to classes outside the table even if some of their individual batches satisfy earlier interval conditions.

## 1. Sampling and basic parameters

Write $V_i$ for the full untrimmed set of endpoints of row $i$, $M_i=|V_i|$. Sampling one endpoint and obtaining the other by reflection gives the same law on representations. Relabel the two nonzero residues simultaneously, by negating modulo three if needed, so that type 0 has both endpoints red (residue 1), type 1 both blue (residue 2), and type 2 one of each. Write $p=(A,B,C)$ for the type counts. The target residues are respectively $2,1,0$. On mixed rows one may also sample just the red half and recover the other endpoint by reflection. All conflict indicators are invariant under flipping the orientation of any row. The conditional second moments computed by fixing a subset of the rows are therefore unchanged.

Use the full rows for two-row estimates. For three and four rows use the pure full rows and the red halves of mixed rows. Let $m$ be the common lower bound on the lengths of the latter lists. In particular the full mixed length is at least $2m$. In a pure row at most $2(A-1)$ or $2(B-1)$ entries are deleted. Each other target of the same type forbids at most one representation. In a mixed half-row at most $A+B$ entries are deleted. Use
$$
 \alpha=1-\max(0,2(A-1),2(B-1),\mathbf{1}_{C>0}(A+B))/m .
$$
Each sample costs a factor at most $1/\alpha$ in passing from an untrimmed nonnegative expectation to a trimmed one. For a second moment conditioned on $h$ of $r+1$ labels there are $2(r+1)-h$ samples, with $h$ shared and the rest independent.

Use the indicators $J_T$ and $G_S$ of [the support calculation](../Flag/README.md). They use the **full** list of external goals for all $S$. Keep the scales and units
$$
 a_0=2^{19-k},\quad (s_1,s_2,s_3)=(5,35a_0,15a_0),\qquad
 (u_1,u_2,u_3)=(4/m,48/10^6,48/10^6).
$$
For $|T|=r+1$ set $F_T=J_T/(u_rs_r)$, $q_T=\mathbf E(J_T/u_r)$ for the fixed labels. Write $\mu_r=\mathbf E_T q_T$, $z_{r,0}=\mathbf E_T q_T^2$, and $Z_{r,h}$ for the averaged second moment of the conditional mean of $J_T/u_r$ given a uniform $h$-subset of the rows in $T$. Thus $Z_{r,h}=\sum_{j=0}^h\binom hj z_{r,j}$.

Take $K=10^6/m$. On each list used for three and four rows let $r_i$ be its difference law. Use the bounds
$$
 10^6\sum r_i^2\le E,\quad 10^{12}\sum r_i^3\le D^2,\quad
 10^{12}\sum_{v\ne0}r_i(v)^3\le O,\quad 10^6\max_{v\ne0}r_i(v)\le G.
$$
The individual three-term mean bound is $T_*$ and the homogeneous mean bound after averaging directions and repeated positions is $R$. Here and below a homogeneous support has all its labels in a single **pure** type. Bounds for means are scaled by $10^6$ and for second moments by $10^{12}$ in these three- and four-row calculations.

|$k$|$m$|$E$|$D$|$O$|$G$|$T_*$|$R$|$P$|
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|16|714|78.285|97.122|7944|321.532|161.1|111.3|5954|
|17|1278|38.649|48.042|1953|169.388|79.4|53.4|1376|
|18|2328|19.024|23.176|479|87.194|37.9|26.0|304|

The parity-restricted bound $P$ of [Whole](../Whole.md) is used only on homogeneous triples. The whole-row bounds from [Lower](../Flag/Lower.md) remain valid for their original full lists. Section 6 describes the additional row checks.

## 2. Two-row estimates

Write $\mathcal P$ for the primes strictly between 3 and $2N$. Use the full rows here, with $f_i=1$ on pure rows and $f_i=1/2$ on mixed rows, so $m/M_i\le f_i$. For distinct labels $i,s$ take
$$
 \frac{m|V_i\cap(s-\mathcal P)|}{M_i^2}\le\beta_{is}.
$$
Use $p$ and $c$ as subscripts in this table for pure and mixed. The four subscripted columns are in thousandths, as are $\pi,\gamma,\gamma_c,\beta$. The two-row triple-endpoint bound $\pi$, full overlap bound $\gamma$, and unrestricted $\beta$ are from [Whole](../Whole.md). The improved overlap $\gamma_c$ applies between any two different full mixed rows.

| $k$ | $\pi$ | $\gamma$ | $\gamma_c$ | $\beta$ | $\beta_{pp}$ | $\beta_{pc}$ | $\beta_{cp}$ | $\beta_{cc}$ | $t$ | $b$ | $h$ | $e$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|16|38|411|201|547|534|547|137|260|177|132|123|83|
|17|33|401|196|522|520|522|129|250|168|108|110|60|
|18|30|395|190|507|507|507|125|243|150|150|100|34|

For distinct goals different from the incoming row $i$, put $X_0=X_1=0$ and otherwise
$$
 X_l=\min\left(\frac{G l(l-1)}{K},\frac{(tl+b)(l-1)}{1000},
                  \frac{h l(l-1)+e}{1000}\right).
$$
The first two terms are those of [Lower](../Flag/Lower.md). The last term uses the prime-restricted calculation of [Deletion](../Flag/Deletion.md), extended to band 16. It bounds the sum over ordered distinct goals $s,s'$ of
$$
 \frac{m}{M_i^2}\sum_{y\in\mathcal P} 1_{V_i}(s-y)1_{V_i}(s'-y).
$$
Consequently the unrestricted incoming cap for a fixed row and $d$ old labels is
$$
 c(d)=\alpha^{-2}\left(\sqrt{(\gamma+(1-\gamma)/d)((n-1)\beta+X_{n-1})}+
                                      \beta/2+2\pi\right).
$$
This implies $z_{1,0}\le c(1)\mu_1$.

For finer bounds fix $i$ and $d$ old labels of one type, denoting an old label by $j$. Take ordinary goals $s\ne i$ from the full batch, including $j$ to account for equal endpoints by reflecting the old one. Delete goals that cannot equal $x+y$ for $x\in V_i,y\in V_j$. Let $l$ be the remaining count, $l_c$ the number mixed. A possible extra even midpoint $(i+j)/2$ need only be used if absent. Its permission is denoted by $b_0$. The two equations $3x=i+y$, $3y=j+x$ are handled separately, with $a_0'$ denoting permission for at least one. In the second and third cases below let $M$ count the pure type involved, and in the first let $M$ be the common type count.

| Types of $i,j$ | $l$ | $l_c$ | $b_0$ | $a_0'$ |
|---|---:|---:|---:|---:|
| same pure | $M-1$ | 0 |1|1|
| pure, mixed | $M+C-1$ | $C$ |0|1|
| mixed, pure | $M+C-1$ | $C-1$ |0|1|
| opposite pure | $C$ | $C$ |1|0|
| mixed, mixed | $n-1$ | $C-1$ |1|0|

The entries follow by reducing the equations modulo three. For a mixed incoming row further bound $X_v$ by $Gv(v-1)/(2K)$, using the **full** mixed-row peak. Call this minimum $X'_v$ and otherwise put $X'_v=X_v$. In the pure, mixed case one old endpoint cannot simultaneously satisfy a pure and a mixed goal with two incoming endpoints. Use $\min(X'_l,X'_{M-1}+X'_C)$ there. For two mixed rows two ordinary goals of opposite pure types cannot share $y$, since one would require a red $y$ and the other a blue $y$. Use the minimum of $X'_v$ and
$$
 \frac{G}{2K}\left(v(v-1)-2AB\right)
$$
for $v=l,l+1$, the extra goal being mixed when it occurs. Denote the resulting bounds by $Y_v$ and set $\bar Y=(Y_l+Y_{l+b_0})/2$.

Let $\gamma_j$ be $\gamma_c$ for a mixed old type and $\gamma$ otherwise. Let $\beta_{ip},\beta_{ic}$ use the type of $i$ in the first subscript. The normalized ordinary-goal mean averaged over the old labels is at most
$$
 v=\min\left(
 \sqrt{(\gamma_j+(f_j-\gamma_j)/d)((l-l_c)\beta_{ip}+l_c\beta_{ic}+Y_l)},
 \quad f_i/2+\sqrt{f_i^2/4+f_jY_l}\right).
$$
Indeed, take the inner product over primes $y$ of the average of $\sqrt m\,1_{V_j}(y)/M_j$ and $\sqrt m\sum_s1_{V_i}(s-y)/M_i$. Their squared norms are bounded by the two factors under the first root. For the other bound put $L(y)=(m/M_i)\sum_s1_{V_i}(s-y)$, with $y$ chosen uniformly in a random old row. The diagonal in $\mathbf E L^2$ is at most $f_i\mathbf E L$ and the remaining terms total at most $f_j Y_l$. Apply Jensen and solve the quadratic.

For either opposite pure type pair we may also use $l\beta_{ic}$. For each goal this follows from either order by taking the smaller of the two length ratios $M_i/M_j,M_j/M_i$. The midpoint when permitted costs at most $\beta_{ip}/2$ for the same pure type and $\beta_{ic}/2$ otherwise. Here again the relevant two directions of the bound have the same $\beta$ so one can use the smaller length ratio. The factor $1/2$ uses simultaneous reflection. Call the resulting bound for ordinary goals plus midpoint $v_{ij}(d)$.

For fixed $i$ and $d$ old labels of the chosen type, the cap for their average of $q_{\{i,j\}}$ is
$$
 c_{ij}(d)=(v_{ij}(d)+2a_0'\pi)/\alpha^2 .
$$
For a random ordered pair conditional on both types let $d_j=p_{\mathrm{type}(j)}-[\mathrm{type}(i)=\mathrm{type}(j)]$ and define $d_i$ by reversal. We can use $v_*=\min(v_{ij}(d_j),v_{ji}(d_i))$. The two ordinary-goal sums have identical means since the only change is exchanging the equality goals $i$ and $j$, each equivalent by reflection to endpoint equality. This reversal is used for type averages only.

Average the following bounds over ordered pairs to bound $\mu_1,Z_{1,1}$ respectively,
$$
 \frac{v_*+2a_0'\pi}{\alpha^2},\qquad
 \frac{\left(\sqrt{f_i v_*+f_j\bar Y}+
                  a_0'\sqrt{\lambda\pi f_i}\right)^2}{\alpha^3},
 \qquad \lambda=\begin{cases}4&\text{same pure type},\\2&\text{otherwise}.\end{cases}
$$
For the ordinary and midpoint part average over the two old orientations, using the midpoint for just one when needed. Jensen gives the diagonal bound $f_i v_*$ and the off-diagonal bound $f_j\bar Y$. The triple-endpoint terms have mean at most $2\pi$ and pointwise bound $2f_i$. If one row is mixed only one of the two equations can occur, reducing the latter bound to $f_i$. Use the triangle inequality in $L^2$ before trimming.

## 3. Three and four rows

For a support let $f$ count the surviving oriented equations modulo three divided by 48. For a triple use all $2^3$ endpoint orientations and all three choices of doubled position $i$ in the equations $2x=y+z$ and $2x+y=i+z$. For a quadruple use all $2^4$ orientations and all three partitions into two pairs. Every following bound is per support, with the conditioned positions chosen uniformly from it. Average with the exact multivariate hypergeometric weights given by the type counts.

For homogeneous triples the three bounds on $q_T,Z_{2,1},Z_{2,2}$ are the ones in [Lower](../Flag/Lower.md), with the new $R$,
$$
 \frac R{\alpha^3},\qquad
 \frac{\sqrt{KPR}}{\alpha^5},\qquad
 \frac{KR/4+3(K^2G^2P)^{1/3}/4+KT_*/24}{\alpha^4}.
$$
On all other triples use
$$
 \frac{fT_*}{\alpha^3},\qquad
 \frac{f^2 D\sqrt{KT_*}}{\alpha^5},\qquad
 \frac{f^2KT_*}{\alpha^4}.
$$
Indeed, each surviving equation has mean at most $T_*$ by Fourier inversion and Hölder. With one position fixed, its conditional mean is the value of a two-term sum distribution at an injective affine function of the fixed endpoint. By the three-copy difference argument of [Batch20](../Batch20.md) this distribution has cubed sum at most $D^2$ in the indicated units. The conditional mean therefore has third moment at most $KD^2$, so Cauchy yields the stated second moment. With two positions fixed the conditional mean is at most $K$. Use Jensen on the surviving directions. The factors $f^2$ come from squaring their fraction. The program checks $fT_*\le R$ for each nonhomogeneous triple, giving $z_{2,0}\le(R/\alpha^3)\mu_2$.

On four rows the mean is at most $fE/\alpha^4$ by four-factor Hölder, so $z_{3,0}\le (E/\alpha^4)\mu_3$. To bound the next two moments, center each sampled endpoint at half its target. For the $M=48f$ surviving forms, group the four coefficient signs up to a simultaneous reversal, fixing the first sign positive. A group $g$ of size $n_g$ uses shifts from the three half-differences of pair sums and their negatives. In a group there is at most one entry of each partition and orientation. Distinct partitions never give equal shifts up to sign because the four labels are distinct. At most one partition can have zero shift. For a possible zero partition $t$, let $e_g(t)$ count ordered pairs in $g$ with the same partition and either the same orientation or partition $t$.

Assume $M>0$, taking both moments zero otherwise. Put
$$
 \theta=\max_t\frac1M\sum_g\frac{e_g(t)}{n_g},\quad
 L_0=\min(D^2,O+(K^2G+KG^2)/10^6).
$$
The bound for $Z_{3,2}$ is
$$
 \frac{f^2}{\alpha^6}\left(\theta D^2+(1-\theta)L_0\right).
$$
In fact Jensen between groups gives weight $n_g/M$. Within a group use [the shift average](../ShiftFour19.md). For clarity, condition on rows $a,b$ and write $c,d$ for the other two. If $F_i$ are the characteristic functions and $\psi$ averages the shifts of the group, the second moment of the group's conditional mean is at most
$$
 \iint |F_a(u+v)F_b(u+v)|
    \prod_{w=u,v}|F_c(w)F_d(w)\psi(w)|\,du\,dv
$$
on normalized circles. Apply $2|xy|\le |x|^2+|y|^2$ to each of the three row pairs and the two $\psi$ factors. By interchanging $u,v$ and using orthogonality it suffices to bound
$\mathbf E_{\Delta}\sum_h r_i(h)r_j(h)r_k(h+\Delta)$, where $\Delta$ is the difference of two independent shifts of the group. Use $D^2$ by Hölder at zero shift. Otherwise single out $h=0,-\Delta$ and use the off-origin cubic bound on the rest, giving $L_0$.

For $Z_{3,3}$ on a homogeneous support use the estimate in [Lower](../Flag/Lower.md),
$$
 \frac{(2KE+7GT_*)/36+3D\sqrt{KT_*}/4}{\alpha^5}.
$$
For the other supports put $b=\max_t\sum_g e_g(t)$ and $s=\sum_g n_g^2$. For each unconditioned row $i$, count ordered pairs of forms whose sign groups differ by changing just sign $i$ up to overall reversal. Denote the mean of these four counts by $v$. Use
$$
 \frac{(b+v)KE+(s-b)GT_*+(M^2-s-v)D\sqrt{KT_*}}{48^2\alpha^5}.
$$
To justify this, for two forms in the same group with the same shift, or with a sign change at $i$ alone, use $KE$ from the pointwise and mean bounds. At different shifts within a group the two required values of the unconditioned endpoint have a fixed nonzero difference, and the other three terms have sum distribution bounded by $T_*$. This gives $GT_*$. For all remaining pairs choose the global sign of the second equation so that the three old signs differ in just one position. The missing variable may then use a reflected row. The one-sign-change bound $D\sqrt{KT_*}$ of [Batch20](../Batch20.md) remains valid by [Palette](../Palette.md), since both the convolution cubic bound and the three-term bound hold for reflected distributions. As $KE\ge GT_*$ it suffices to take the largest possible $b$. This accounts for all ordered pairs without assuming symmetry of any mixed half-row.

## 4. Conditional means by composition

Keep every constraint of [Deletion](../Flag/Deletion.md) in [Layers.py](Layers.py), with its inputs replaced by Sections 1–3 above. The incoming caps on $q_T$ for $r=1,2,3$ are $c(d),R/\alpha^3,E/\alpha^4$ in the same averaged sense as there. Here are additional constraints used for some profiles, implemented in `profile_constraints` of [Residues.py](Residues.py).

First condition $q_T$ on the composition $\tau$ of $T$, obtaining a variable $q_\tau$ for each occurring $\tau$. Let $w_\tau$ be the fraction of supports of that composition. Use the corresponding type-averaged cap on $q_\tau$ from Sections 2–3. In the two-label case this is the bound using $v_*$, and concerns the average over the type pair. Then
$$
 \sum_\tau w_\tau q_\tau=\mu_r,\qquad
 \sum_\tau w_\tau q_\tau^2\le z_{r,0}.
$$

Next fix $n-3\le d<n$. Let $S$ be a uniform $d$-subset and $i$ a uniform label outside it. Write $\sigma$ for the composition of $S$ and $l$ for the type of $i$. Let $H_S=\mathbf E G_S$, $h_\sigma=\mathbf E(H_S\mid \sigma)$, and $g_d=\mathbf E H_S$. We have $0\le h_\sigma\le1$, $\mathbf E h_\sigma=g_d$ and $\mathbf E h_\sigma^2\le x_{d,0}$. When $d+1<n$ write $\sigma'=\sigma+\mathbf e_l$. Conditional on $\sigma,l$, both $S$ and $S+i$ are uniform at their respective compositions. Indeed each possible enlarged set has exactly $\sigma_l+1$ choices of the marked label. As $H_{S+i}\le H_S$ we get
$$
 h_{\sigma'}\le h_\sigma,\qquad
 \mathbf E(h_\sigma-h_{\sigma'})^2
 \le x_{d,0}-2t_0+x_{d+1,0},
$$
where $t_0=\mathbf E(H_SH_{S+i})$ is the adjacent product stored in `corr[d,0]`. These are conditional Jensen inequalities for the ordinary means at fixed labels.

For each **fixed** $S,i$ let $Q(S,i)$ be the average of $q_T$ over $T$ formed by adjoining $i$ to a uniform $r$-subset of $S$. Use $C_r(\sigma,l)$ as an upper bound for $Q(S,i)$. For $r=1$ take the minimum of $c(d)$ and
$$
 \sum_{j:\sigma_j>0}\frac{\sigma_j}d\,c_{lj}(\sigma_j).
$$
Here $l,j$ denote types in the arguments of Section 2. This estimate uses only the forward bound with a fixed new label. For $r=2,3$ average the support caps of Section 3 over the hypergeometric law of the $r$ old types in $\sigma$, adding type $l$.

Let $X=\mathbf E[C_r(\sigma,l)h_\sigma]/s_r$ and, if $d+1<n$, $Y=\mathbf E[C_r(\sigma,l)h_{\sigma'}]/s_r$. Use the exact incidence weights $\Pr(\sigma)(p_l-\sigma_l)/(n-d)$. The three constraints are
$$
 b_{r,d,0}\le X,\qquad a_{r,d+1,0}\le Y,\qquad
 b_{r,d,0}-a_{r,d+1,0}\le X-Y,
$$
with just the first at $d=n-1$. The left sides are the expectations of $Q(S,i)/s_r$ times $H_S,H_{S+i},H_S-H_{S+i}$ respectively. For the second identity the marked support is uniform inside the enlarged set after averaging the marked label. The multipliers of $Q$ are nonnegative, so its bound applies **before** averaging over the incoming type. This order matters in the last inequality.

The new squares are represented by matrices $\left(\begin{smallmatrix}z&y\\y&1\end{smallmatrix}\right)\succeq0$, with feasible value $z=y^2$. For the support means take $y=q_\tau/s_r$ and use $q_\tau\le4s_r$, checked directly. Every new variable has modulus at most 16 in this construction. The old rescalings obey the bounds checked in `build`. The conditional second moment caps divided by the squares of the scales are at most five, and the old modulus bound 20 of [Deletion](../Flag/Deletion.md) suffices throughout.

## 5. Final rational checks

[Verify.py](Verify.py) uses 41 integer certificates in [Witness](Witness), covering 506 compositions. For a shared certificate use the maximum over the indicated profiles of the old incoming and degree-zero caps $c(d),R/\alpha^3,E/\alpha^4$ (the profile-dependent means and second moments remain separate). Such certificates omit the additional constraints of Section 4. For individual certificates use the exact profile caps and all of Section 4. Every claimed application is checked separately, in full, with the rational Schur complement and residual checker of [Check.py](../Flag/Check.py). No floating-point optimizer output is taken on trust.

There is one further profile, $(12,1,0)$ at $k=17$. Use the 12-row estimate of [Deletion](../Flag/Deletion.md) on the first pure type. Appending the opposite row changes no trimming and this new row loses no representation. Given success on the first twelve, old-old, old-new and new-new sums lie in three distinct residue classes. The only possible new coincidence is between two cross sums. Its equation determines the oriented endpoint from an ordered difference of distinct old endpoints. Hence at most $24\cdot23$ choices are forbidden among at least 1278. The success probability is at least
$$
 \frac{2463670}{10^9}\frac{1278-24\cdot23}{1278}\ge\frac{1399549}{10^9}.
$$

## 6. Row checks and replay

Use the earlier whole-band inputs of [Lower](../Flag/Lower.md) and [Deletion](../Flag/Deletion.md). The following additional programs require the same local CUDA, NumPy and SciPy setup. [PairClasses.py](PairClasses.py) uses PyTorch integer matrix products. All arrays are built in memory.

* [PairClasses.py](PairClasses.py) forms the indicator rows $V_i$ and $(i-\mathcal P)\cap\mathcal P$ on the primes of $\mathcal P$. Dot products cover every ordered pair of different labels, grouped by residue. Both products have sums below $2N$ in signed 32-bit arithmetic, and scaled comparisons use 64 bits. The mixed-mixed overlap maxima rounded upward in millionths are 200285, 195018, 189427. The four $\beta$ maxima in table order are $(533844,546318,136136,259294)$, $(519379,521930,128623,249785)$ and $(506376,506125,124574,242702)$.
* [Support16.py](Support16.py) is the band 16 version of [DeletionSupport.py](../Flag/DeletionSupport.py) with threshold .123. It selects 657937 row and positive difference pairs by the same integer convolution, finds 155 with positive excess, and checks the ordered excess sum at most .083 by exact integer comparisons.
* [MixedRows.py](MixedRows.py) uses the [Palette](../Palette.md) split into a half $V$ and its reflection. The full convolution square sum is six times the half-row square sum, and on the central residue class the full convolution is twice the half-row difference count. Its cube sum on that class is eight times the required cube sum. For $L=|V|$ the noncentral full peak divided by $2L^2$ bounds the half-row peak and equals twice the normalized full-row peak. The minima of $L$ are 746, 1345, 2405. [OffDiagonal.py](OffDiagonal.py) repeats the raw cube check on both types and subtracts the origin count $L^3$ for a list of length $L$. The largest off-origin values rounded up in thousandths are 7943700, 1952743, 478039. The integer transform length $2^{20}$ prevents wrapping, and all row lengths are below 20000, so the total of raw cubed coefficients is bounded by $20000^4$ within 64 bits.
* For $T_*$, [PureMoments.py](PureMoments.py) and [MixedRows.py](MixedRows.py) put each fixed endpoint orientation on the step-six lattice. After removing its residue the integer coordinate is $\lfloor(p-1)/6\rfloor$. The opposite orientation in a mixed row is a reflection plus a constant, preserving frequency magnitudes. A compatible equation becomes an integer equation, relaxed to the cyclic group of size $2^{19}$. Apply Hölder using the averages of $|F(h)|^3$ and $|F(2h)|^3$ of the characteristic function of each row. Both are computed in the common transform, using weight 1. The worst values scaled by $10^{12}$ including the error allowance are 160772356, 79209609, 37729944 on pure rows, and 149262805, 73531833, 35662671 on the mixed halves.
* [PhaseCaps.py](PhaseCaps.py) uses the step-two lattice and the same cosine calculation as [Deletion](../Flag/Deletion.md), Section 2. The positive coefficient searches use $1\le t<N/2$ and the transform length is still $2^{19}$. The integer maxima with weights $(2,1,2,1)$, **including** the allowance 6000 and before division by $6\cdot10^6$, are 667548447, 319961134, 155778678. In both frequency checks the transform, mass normalization, dyadic weight range and error allowance per coefficient of 1000 after scaling by $10^{12}$ are as in [Phase19](../Phase19.md), Section 5. Counts obtained by a library transform are checked against actual row lengths on every row. The independent frequency comparisons at selected rows are diagnostics.

From this directory, after verifying the cited earlier inputs, use the following commands with assertions enabled.

~~~powershell
python -B PairClasses.py
python -B Support16.py
python -B MixedRows.py
python -B PureMoments.py
python -B OffDiagonal.py
python -B PhaseCaps.py
python -B Cases.py
python -B Verify.py
~~~

[Cases.py](Cases.py) independently recomputes 117 ordered type configurations and the nine coverage percentages, using concrete shift orientations and the actual numbers of even integers of each residue in each band.

The last two commands need only standard Python and the cited local sources. The final checker reports the band, batch size, included and total compositions, certificate count, individual certificate count, floor scaled by $10^9$ and set fraction scaled by $10^{10}$. The additional profile in band 17 uses the cited 12-row floor from the previous checker. Optional [Find.py](Find.py) searches for missing certificate files using Clarabel, SciPy and NumPy. It temporarily omits $g_n\ge0$ during the search and restores it with multiplier zero. Its quick screening of shared certificates is separate from the exhaustive final checks. The proof combines written arguments, externally checked row inputs and exact dual certificates. The full calculation has not been formalized in Lean.

[Incidence.lean](../../lean/Incidence.lean) checks the new combinatorial step of Section 4 in Lean 4.36.0 and Mathlib. For any finite set of labels with a map to a finite colour type, it proves the two exact fibre sizes of the marked insertion relation (left_degree, right_degree). It deduces both marginal sum identities, a finite Jensen bound for squares, and all three product inequalities and the difference-square inequality on each pair of adjacent compositions (conditional_bounds). It treats the success function as an arbitrary nonnegative decreasing set function on these incidences and assumes the fixed-label cost cap. The proofs do not verify the caps, earlier projection formulas, row calculations, or dual certificates.
