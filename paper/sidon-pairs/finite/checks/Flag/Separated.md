# Separated and terminal intervals in bands 16, 17 and 18

Write $N=2^k$ and let $S$ be a set of $n$ even integers in $[N,2N)$. A separated batch satisfies
$$
 2\min S-\max S\ge 3N/2.
$$
In particular any subset of $[7N/4,2N)$ satisfies the condition. We also consider the narrower terminal intervals listed below. For the indicated sizes, every such batch has simultaneous prime pairs with smaller prime at most $N/2$, distinct endpoints and distinct unordered endpoint sums including doubles. The probability floors refer to independent uniform choices after omitting the prime 3. There are no further deletions from these rows.

| Band | Condition | $n$ | Floor in units $10^{-9}$ | Variables | Gram blocks | Multipliers |
|---|---|---:|---:|---:|---:|---:|
| 16 | separated | 10 | 36175316 | 572 | 170 | 1514 |
| 16 | $[130048,131072)$ | 11 | 13174664 | 682 | 214 | 1776 |
| 17 | separated | 13 | 2435854 | 942 | 323 | 2359 |
| 17 | $[260096,262144)$ | 14 | 1004764 | 1094 | 389 | 2683 |
| 18 | separated | 16 | 10048077 | 1447 | 546 | 3404 |
| 18 | $[522240,524288)$ | 17 | 8623712 | 1650 | 638 | 3804 |

These increase the sizes in [Upper](../Upper.md) by one for band 16 and two for bands 17 and 18. Smaller separated batches are covered by the unrestricted results of [Lower](Lower.md) and [Deletion](Deletion.md). For smaller terminal batches one can extend with fresh targets in the same interval and restrict.

## 1. Orientation

Use the [separation argument](../Orient19.md) and [Upper](../Upper.md). In small-side coordinates write $x_i$ for the prime below $N/2$ and $i-x_i$ for its partner. The three types of sums, with zero, one, or two large endpoints, are in disjoint ranges. A doubled endpoint cannot equal another target. Neither triple-endpoint equation of the two-row classification can hold. The other two-row conflicts are covered by the ordinary and midpoint goals. For three rows $i,j,k$ with $i$ doubled there are four shifts
$$
 2x_i-x_j-x_k\in\{0,2i-j-k,i-j,i-k\}.
$$
For four rows the shifts for one sign pairing are
$$
 x_i+x_j-x_k-x_\ell\in
  \{0,i+j-k-\ell,i-k,i-\ell,j-k,j-\ell\}.
$$
Together these give 12 and 18 equations per three- and four-row support. Use the normalization, all support indicators, projections and constraints of [Deletion](Deletion.md), with the full batch of goals reserved from the outset. The averages of the 12 and 18 equations therefore enter with factors $1/4$ and $3/8$ respectively before taking moments. Sampling the small endpoint or either orientation of the full list induces the same uniform distribution on decompositions. All events are invariant under orientation, including conditional means in one row.

## 2. Pair bounds

For separated batches take the constants $m,\gamma,\beta$ and the **original unrestricted** $X_j$ from [Lower](Lower.md). Use
$$
 c(d)=\sqrt{(\gamma+(1-\gamma)/d)((n-1)\beta+X_{n-1})}+\beta/2,\qquad
 Z=c(n-1)+(X_{n-1}+X_n)/2.
$$
The ordinary and midpoint terms are unchanged. The trimming factor is one, and there is no triple-endpoint term. No additional prime-support enumeration is required.

For the terminal intervals use [Joint](../Joint.md), Section 2. Take the following previously checked maxima, in the same order as the intervals above.

| Band | Original size $l$ | First moment $c_0$ | Second moment $Z_0$ |
|---|---:|---:|---:|
|16|10|1.563|3.096|
|17|12|1.751|3.843|
|18|15|1.922|4.539|

Let $\rho=(n-2)/(l-2)$. For each row pair keep the mandatory terms and average over uniform $(l-2)$-subsets of the $n-2$ external **labels**. In [Joint](../Joint.md), terms for identical external shift sets are counted just once. One may assign each distinct external shift set to a single representative among the labels and count it only when that representative is sampled. Each then occurs with probability $1/\rho$. There are at most $l-2$ distinct selected terms and the mandatory terms are included for every subset. Hence the full upper bound $Y$ is at most $\rho$ times the subset average. Apply Jensen to its square. Thus
$$
 c(d)=\rho c_0,\qquad Z=\rho^2 Z_0 .
$$
In either case the normalized pair moments satisfy $\mu_1\le c(n-1)$, $z_{1,0}\le c(1)\mu_1$ and $Z_{1,1}\le Z$.

## 3. Small-side rows

Use the following inputs. Here $m_0$ bounds the length below. The other entries bound the difference square sum, cubic sum $D^2$, cubic sum $O$ excluding zero, full direction mean for three rows, single direction mean for three rows, nonzero difference peak, and parity-restricted cubic sum. The scaling is $10^6$ or $10^{12}$ as in [Upper](../Upper.md).

| Band | Range | $m_0$ | $E$ | $D^2$ | $O$ | $R$ | $T$ | $G$ | $P$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
|16|separated|357|168|54344|34500|290|378|629|54344|
|16|terminal|368|165|51867|33688|280|369|587|51867|
|17|separated|639|82|11700|8500|135|177|339|11700|
|17|terminal|654|81|11689|8240|123|177|307|7724|
|18|both|1164|40|2618|2061|65|84|174|2618|

Except for band 17 terminal, take [Upper](../Upper.md) unchanged, with $P=D^2$ by the unconditioned two-row convolution bound. In the exceptional line keep its $T=177$ and use [Terminal17.py](Terminal17.py) on all 1024 rows. It sieves ordinary primes and forms the small-side lists, compressing $p$ to $(p-1)/2$. Direct integer difference histograms verify $m_0,E,D^2,O,G$ and [the parity bound](../Parity19.md) $4h_i\le7724$. Each list has at most 3000 entries. Counts are at most 3000, with total at most $3000^2$. Thus the cubic sums fit in signed 64-bit arithmetic. All scaled comparisons use Python integers. Also $D^2/2\le7724$. Reflection of a row merely permutes its parity classes.

For the new $R$ use [the phase estimate](Deletion.md), Section 2, with just the small-side list. No reflection symmetry of that list is needed. In fact for the doubled position $i$ the four shifts are the sumset with multiplicities of $\{0,i-j\}$ and $\{0,i-k\}$. On dividing by two the normalized phase average has modulus $|\cos(\theta(i-j)/4)\cos(\theta(i-k)/4)|$. The relevant nonzero cosine indices are strictly below 1024. Use cyclic length $2^{16}$. Congruence contains equality and the absolute value is taken only after summing the shifts.

The transform in `Terminal17.py` uses explicit binary64 additions, subtractions and multiplications with bit-reversed input and 16 butterfly stages. The roots are obtained as in [Phase19](../Phase19.md), Section 5, with 14 half-angle steps instead of 17 and at most $2^{16}$ successive rotations. The same bound $2^{-48}$ on root error applies. The normalized input has mass one. There are now 16 butterflies and no separate twiddle multiplications, so the same path bound $2^{-45}$ per butterfly and the same $10^{-12}$ bound after the first pass suffice. Use common symmetric dyadic weights of denominator 4096 in $[1/4,4]$, checked directly. The packed cubed magnitudes have error below $10^{-10}$ and modulus at most 17 as in that analysis. The final result divided by the transform length has error below $2\cdot10^{-10}$ per coefficient. The script reserves 1000 units per coefficient after scaling by $10^{12}$. The largest weighted integer sum is 669956685. Adding 6000 and dividing by $6\cdot10^6$ gives less than 123. The library FFT used to choose weights and spot-check 24 rows is separate from these error bounds.


## 4. Conditional moments

Let $K=10^6/m_0$, $d=n-1$ and
$$
 p_3=\frac{\lfloor d/2\rfloor+d-1}{3\binom d2},\qquad
 p_4=\frac3{d-2}.
$$
The full three-row mean gives the support-wise cap $q=R/4$, and for four rows the cap is $e=3E/8$. In particular $\mu_2\le q,\ \mu_3\le e,\ z_{2,0}\le q\mu_2,\ z_{3,0}\le e\mu_3$.

For three rows use
$$
 Z_{2,1}\le\frac{\sqrt{KPR}}{16},\qquad
 Z_{2,2}\le\frac1{16}\left(\frac{KR}4+
   \frac34(K^2G^2P)^{1/3}+\frac{p_3 KT}8\right).
$$
For the first estimate, conditional on one coordinate, each equation has value given by a two-row convolution. Each possible index identifies at most one value of the fixed coordinate. The cubic sum over attainable indices is bounded by $P$ as in [Parity19](../Parity19.md). Thus the third moment of the conditional average over equations is at most $KP$ in scaled units. Cauchy with the first moment $R$ proves the bound after applying the factor $(1/4)^2$. For the second estimate, apply [Orient19](../Orient19.md) with the same convolution improvement and the repetition count of [Parity19](../Parity19.md). The only possible repeat among the four shifts requires the doubled row to be the midpoint. For a given incoming label, at most $\lfloor d/2\rfloor$ pairs center there. For an old center at most $d-1$ pairs work, since a farthest old label cannot be the center. Each repeat contributes two ordered terms bounded by $KT$, accounting for $p_3KT/8$.

For four rows let $A=O+KG(K+G)/10^6$. Use
$$
 Z_{3,2}\le\frac{(6+2p_4)D^2+(30-2p_4)A}{256},
$$
$$
 Z_{3,3}\le\frac9{64}\left(
 \frac{(6+2p_4)KE+(30-2p_4)GT}{108}
 +\frac23 (D^2)^{1/3}P^{1/6}\sqrt{KT}\right).
$$
For each pairing in Section 1 the six shifts have at most one repeated pair. A repeat requires two target sums to coincide. With one row fixed the other three are chosen from $d$ labels, and the two rows opposite the fixed row determine its partner. Thus the proportion is at most $\binom d2/\binom d3=p_4$. Apply [ShiftFour19](../ShiftFour19.md), Section 1, using the resulting bound $(6+2p_4)/36$ for the zero-difference weight. Here $A\le D^2$. The denominator 256 accounts for the factor $9/64$.

For the second formula, the two sign pairings agree in one third of the ordered cases. Use the same repetition proportion in [Orient19](../Orient19.md) on this part, with $GT\le KE$. For distinct pairings, after reflecting one equation the signs disagree at just one old variable. The product bound in [Parity19](../Parity19.md) applies. More explicitly, in compressed coordinates the function
$$
 J_0(t)=\sum_x \nu(x)\mu(t+x+u)\mu'(t-x+v)
$$
uses the differing old row $\nu$ and two copies of the incoming small-side row, possibly reflected. It has total mass at most $T$ in first-moment units by the individual three-row bound on the form with coefficients $2,1,1$. In ordinary units it is bounded by $m_0^{-1}(\mu*\mu')(2t+u+v)$. This last convolution is sampled on one parity class. Its cubic sum there has cap $P$ in cubic-sum units. Interpolation with the total mass bound and Hölder against the two remaining old rows, whose sum law has cubic cap $D^2$, give $(D^2)^{1/3}P^{1/6}\sqrt{KT}$ in second-moment units. No independence of the row labels is needed.

## 5. Verification

In addition to the previously checked inputs from [Upper](../Upper.md), [Lower](Lower.md) and [Joint](../Joint.md), run

~~~powershell
python -B Terminal17.py
python -B Separated.py
~~~

The first script uses NumPy and standard Python. The second requires standard Python only and checks all six certificates `separated16.txt` through `separated18.txt` and `terminal16.txt` through `terminal18.txt` with the sources of [Deletion](Deletion.md). It does not require the unrelated full-band row improvements of [Deletion](Deletion.md), Sections 1 and 2. [FindSeparated.py](FindSeparated.py) is the optional Clarabel search. The system uses the same scales and arithmetic normalization as [Deletion](Deletion.md), with upper rounding of each non-rational comparison. Each success mass is at most one. The three largest conditional moments divided by the squared scales are checked to be at most five, so the same bound on all Gram entries applies. The exact dual tests give the six floors in the table.

The Lean results on scalar harmonic identities and deletion counts from [Deletion](Deletion.md) apply unchanged. The full argument and numerical inputs have not been formalized.


[MomentExtension.lean](../../lean/MomentExtension.lean) imports [JointMoment.lean](../../lean/JointMoment.lean). For arbitrary nonnegative mandatory and optional columns it proves the first- and second-moment enlargement factors in Section 2. The proof averages over one omitted column at a time and iterates. It applies to the terminal estimate after assigning a single representative to each distinct external shift set, setting any other column for that set to zero.
