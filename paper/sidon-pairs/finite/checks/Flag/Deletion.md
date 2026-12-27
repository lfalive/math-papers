# Counting successful deletions in bands 17 and 18

Let $N=2^k$. Take **any** $n$ distinct even integers in $[N,2N)$ with the sizes below. They admit simultaneous Goldbach pairs with smaller prime at most $N/2$, distinct endpoints and distinct unordered endpoint sums including doubles. The sizes improve [Lower](Lower.md) by one in each of these bands.

| $k$ | $n$ | Certified probability floor in units $10^{-9}$ | Variables | Gram blocks | Multipliers |
|---|---:|---:|---:|---:|---:|
| 17 | 12 | 2463670 | 805 | 265 | 2057 |
| 18 | 15 | 1043080 | 1262 | 463 | 3031 |

The experiment uses independent uniform choices from each trimmed row. Omit decompositions involving 3, list both orientations and delete a pair if a doubled endpoint equals any other target in the full batch. The retained fraction is at least $\alpha=1-2(n-1)/m$. As in [Lower](Lower.md), this gives existence for smaller batches by extension and restriction.

The following computations use [Lower](Lower.md) including the earlier [Small](../Small.md) and [Whole](../Whole.md) inputs. We give the two new row estimates in Sections 1 and 2. The new constraints in Sections 3 and 4 use the [conflict and success indicators](README.md) and the [harmonic decomposition](Slice.md). They keep track of every endpoint and label degree for the success indicator. The last section lists the checks.

## 1. Prime support

For fixed incoming label $i$, let $V_i$ be its original endpoint set with $M_i$ elements. Put $m=1278,2328$ for $k=17,18$, respectively. For distinct even goals $s,s'$ in the band, both different from $i$, let
$$
 A_i(s,s')=\#\{x\in V_i:x+s'-s\in V_i,\ s-x\text{ is prime and }>3\}.
$$
Interchanging $s,s'$ amounts to a change of variable. [DeletionSupport.py](DeletionSupport.py) verifies the following bounds, over all **ordered** goal pairs for each $i$.
$$
 \sum_{s\ne s'}(m A_i(s,s')/M_i^2-c)_+\le\eta.
$$

| $k$ | $c$ | $\eta$ | Rows | Candidate row and positive difference pairs | Pairs with at least one excess |
|---|---:|---:|---:|---:|---:|
|17|.110|.060|65,536|2,707,924|107|
|18|.100|.034|131,072|10,943,134|34|

Consequently the off-diagonal bound in both pair estimates of [Lower](Lower.md) can use $X_j=cj(j-1)+\eta$. The relevant common endpoint $s-x$ lies in a row of primes greater than 3, irrespective of target residue. The $n-1$ base goals omit $i$. An extra midpoint goal, when integral and even, is different from $i$ and is added only when absent. See [Pad19](../Pad19.md) and [the pair second moment](README.md) for the orientation and diagonal counts. No restriction to one residue class is used here.

Write $i=2a$ and compress odd endpoints by $p\mapsto(p-1)/2$. The compressed list is invariant under $x\mapsto a-1-x$. For each positive difference $d=(s'-s)/2<N/2$, the unrestricted overlap equals the convolution at $a-1+d$. This coefficient is obtained by the integer modular transform in [GoldEnergy](../GoldEnergy.py), with zero padding to length $2^{20}$. No endpoint sum wraps. Each coefficient is at most the row length, smaller than the prime modulus. The kernel also checks the sum of all coefficients against the square of the length. The code saves every difference passing $1000m\,\#\mathrm{overlap}>(1000c)M_i^2$ and checks all buffer limits.

For each saved pair it reconstructs the overlap directly, checks its size and tests all $h=s/2$ from $N/2$ through $N-1-d$ except $a,a-d$. For compressed $x$ in the overlap, the primality test uses index $h-1-x$ with out-of-range entries zero. A short test packs four consecutive composite or excluded indicators in the four bytes of a word, adding at most 240 such words so that no byte overflows. It skips the full test only if all four counts already disqualify their shifts. The kernel reports the last exceptional shift per pair. A separate sieve in uncompressed coordinates recomputes **all** shifts of every flagged pair, checks the last shift, and sums twice the exact excesses per row. The final bound is an integer comparison. The same direct check is made at five additional indices.

## 2. A three-row mean in band 17

Keep the entire row, including both endpoint residues when present. Use coordinates $(p-1)/2$ and cyclic length $L=2^{19}$. The argument of [Phase19](../Phase19.md), Section 1, works on this lattice with
$$
 d=(b-a)/2,\qquad e=(c-a)/2,\qquad
 1\le |d|,|e|<2^{16}
$$
for three distinct even targets $a,b,c$, doubled position $a$. Indeed in centered coordinates the four shifts are $\pm(b+c-2a)/4,\pm(c-b)/4$. Their phase average is $\cos(d\theta/2)\cos(e\theta/2)$, $\theta=2\pi h/L$. This identity uses the centered expressions after imposing the cyclic equality on integer coordinates. The cyclic condition contains the ordinary one.

Write $F_j(h)$ for the characteristic function of the compressed row and $u_h$ for positive even frequency weights. Let $P_j(t),B_j(t)$ denote the cosine coefficients of $u_h|F_j(h)|^3$ and $u_h^{-2}|F_j(2h)|^3$, with normalization $1/L$. Use superscript $+$ for the maximum of zero and the coefficients over $1\le t<2^{16}$. The weighted arithmetic-geometric mean and $4|\cos x\cos y|\le 2+\cos(2x)+\cos(2y)$ give the three-position mean bound by the average over the three labels of
$$
 \big(2P_j(0)+B_j(0)+2P_j^++B_j^+\big)/6.
$$

[DeletionPhase.py](DeletionPhase.py) chooses common weights from a deterministic sample. Only the checked dyadic values $u_h\in[1/4,4]$ with denominator 4096 enter the proof. It reuses [Phase19.cu](../Phase19.cu) and the same integer construction of the roots. The changes select the step-two lattice, bound the smaller endpoint by $2^{16}$, restrict the coefficient search to $t<2^{16}$ and permit a larger diagnostic range for the unnormalized transform. The FFT length, arithmetic and two transform passes are unchanged. In particular the error analysis of [Phase19](../Phase19.md), Section 5, uses only total mass one, the weight range, and these transform parameters. Each coefficient scaled by $10^{12}$ and rounded upward has an allowance of 1000 units including final scaling. Rounding negative maxima up to zero is safe. Every row length is independently checked, with 24 additional comparisons to real FFTs. The largest integer with weights $(2,1,2,1)$ is $319955134$. Adding 6000 then dividing by $6\cdot10^6$ gives less than $53.4$.

In **all** the three-row estimates in [Lower](Lower.md) use $R=53.4$ for band 17. It enters through the mean of the full direction average, including in the Cauchy bound for the first conditional moment and the diagonal term of the second conditional moment. Keep the original $T=79.4$ for individual directions. Band 18 uses the original $R=32.6,T=37.9$. All other row inputs and formulas are unchanged except for $X_j$ above and the new batch sizes in $\alpha$ and the Gram cap.


## 3. Products on neighboring layers

As in [Slice](Slice.md), for each endpoint set $U$ of size $j$ take harmonic components of $P_U G_S$ as $S$ varies over size $d$ containing $U$. Now keep all $j\le d<n$ and all harmonic degrees $0\le k\le\min(d-j,n-d)$. Here $k$ denotes degree, independently of the band index. Keep the adjacent Gram blocks and the conflicts of sizes $r+1$, $1\le r\le3$, using $j\le r$ for those conflicts. Write
$$
 M=n-j,\quad D=d-j,\quad R=r+1-j,\quad \xi=k(M-k+1),\quad
 \rho_D=1-\frac{\xi}{(D+1)(M-D)}.
$$
With notation as in [Slice](Slice.md), let $x_{d,j,k}=\binom dj L_{D,k}[p_{d,k},p_{d,k}]_k$. The array `mass[d,j]` is $\sum_k x_{d,j,k}$. The array `corr[d,j]` is the adjacent product from Section 3 of [Slice](Slice.md), summed over all degrees. Retain the earlier conditions on $x,t,Y$ using exact masses
$$
 y_j=(1-j/(d+1))\sum_k x_{d+1,j,k},\qquad 0\le j\le d
$$
when $d+1<n$. The auxiliary `x[d][4]` in the annihilation matrix still pools all endpoint degrees at least four.

For uniform $S,S'$ of size $d$ with $|S\cap S'|=d-1$ and identical endpoint choices on common labels, put
$$
 B_d=d\,\mathbb E(G_S G_{S'})=
   \sum_{j,k}\left(d-j-\frac{\xi}{n-d}\right)x_{d,j,k}.
$$
To see the identity, only $U\subseteq S\cap S'$ contributes. For a size-$j$ subset of $S$, the chance to avoid the removed label is $(d-j)/d$. Conditional on this, $S'\setminus U$ is a uniform single exchange on $S\setminus U$. For $D>0$, the one-incoming coefficient of [Slice](Slice.md) applied to the same level, with $R=D$, is $1-\xi/(D(M-D))$. For $D=0$ the term has zero weight, which agrees with $k=0$. The program stores $B_d$ as `neighbor[d]`.

A second product uses a uniform pair $S,T$ with sizes $d,r+1$ and $|T\setminus S|=2$. Denote $\mathbb E(G_S F_T)$ by $O_{r,d}$. Adjoin to $S$ one of the two missing labels, chosen uniformly, forming $S^+$. Since $G_S\ge G_{S^+}$ and $F_T\ge0$,
$$
 O_{r,d}\ \ge\ \sum_{j=0}^r\binom rj b_{r,d+1,j}
 \qquad(\max(1,r-1)\le d\le n-2).
$$
On the right the pair $S^+,T$ is uniform with one label missing. For the left use $0\le j\le r-1$ and define
$$
 B_1(D)=1-\frac{\xi}{R(M-D)},\qquad
 B_2(D)=B_1(D)+\frac{D+1}{R-1}
 \left(\rho_D B_1(D+1)-B_1(D)\right).
$$
Then the program computes
$$
 O_{r,d}=\sum_{j,k}\binom{r-1}{j}B_2(D)L_{D,k}[p_{d,k},f_{r,k}]_k.
$$
In fact, fix a shared $U$ and remove it from the label sets. First lift the old function from size $D$ to $D+1$ by averaging over the deletion of one label. Pair this with the one-incoming average from the size-$R$ layer. The harmonic product acquires the coefficient $\rho_D B_1(D+1)$ relative to its weight at size $D$. It vanishes if the lift dies. The deleted label lies in the support with probability $(R-1)/(D+1)$, giving the two-missing-label average. Otherwise we get the one-missing-label average. Solving this equation gives $B_2(D)$ and shows that different degrees still have zero cross product. At $D=R-2$ only the two-missing-label case occurs and the $B_1(D)$ terms cancel. Finally the shared subset $U$ can be chosen in $\binom{r-1}{j}$ ways.

## 4. Counting deletions

For $e=d+1\le n$ let
$$
 v_r=u_rs_r\binom dr\sum_{j=0}^r \binom rj b_{r,d,j},\quad
 C=\sum_r v_r,\qquad W=\sum_r r v_r,\qquad
 L=B_d-dg_e,\qquad A=C-g_d+g_e .
$$
Here the sums range over $1\le r\le \min(d,3)$. In addition to the earlier union estimate $A\ge0$, use
$$
 \boxed{\quad A\le W-L\le 6A.\quad}
$$

Choose a uniform $e$-set $E$ and one assignment of all its endpoints. Count the distinct supports $T\subseteq E$ for which $J_T=1$, counting each support just once even if multiple equations hold. Write $m_0$ for the number, and for $m_0>0$ let $b$ be the size of their intersection. Exactly $b$ deletions leave a successful set. Set $b=0$ when $m_0=0$, since successful assignments are already subtracted in the formulas below. Averaging over the assignment and $E$ gives
$$
 e(g_d-g_e)=\mathbb E b,\quad eL=\mathbb E b(b-1),\quad
 eC=\mathbb E (bm_0),\quad eW=\mathbb E\left(b\sum_{T\ {\rm active}}(|T|-1)\right).
$$
Indeed the second identity counts ordered pairs of distinct successful deletions after removing the entirely successful assignments. For the last two, each successful deletion in a failing assignment belongs to every active support, so the incoming sum counts all of them.

When $b>0$, the active supports all have size at least two. Thus
$$
 m_0-1\ \le\ \sum_{T\ {\rm active}}(|T|-1)-(b-1)
 \ \le\ 6(m_0-1).
$$
For the lower inequality, reserve one support to pay $b-1$ and use each remaining support to pay at least one. For the upper inequality there is equality at zero for $m_0=1$, and otherwise $3m_0\le6(m_0-1)$. Multiplying by $b$ and taking expectations proves the boxed inequalities. This argument uses that every active support triggers the same set of equations whether evaluated on $E$ or after deleting a different row. The full list of external goals must therefore be fixed throughout.

## 5. Verification

From this directory with assertions enabled, run

~~~powershell
python -B DeletionPhase.py
python -B DeletionSupport.py
python -B Deletion.py
~~~

The first two require the [GoldEnergy](../GoldEnergy.py) CUDA environment, NumPy, and for the first also SciPy. They reuse the sources in the parent directory. No stored row arrays or temporary files are needed as input. The final script requires only standard Python and the local sources [Check.py](Check.py), [Slice.py](Slice.py), [Lower.py](Lower.py), and certificates [delete17.txt](delete17.txt), [delete18.txt](delete18.txt). [FindDeletion.py](FindDeletion.py) with [Generate.py](Generate.py) optionally searches for new certificates using Clarabel, NumPy and SciPy.

As in [Lower](Lower.md), all numerical constraints in the final system are rational. The script checks the upper bounds for actual mean variables in their chosen units. The largest conditional second moments divided by the squares of the scales are at most **five**, so every rescaled Gram diagonal is bounded by five and Cauchy bounds all off-diagonals. This suffices for the modulus bound 20 in the dual residual calculation. The exact Schur and residual checks give the two floors in the table, both above $10^6$ in units $10^{-9}$.

The result combines the written argument, the previously documented row inputs, the two new row checks, and the final rational certificates. This combined proof has not been checked in Lean.


[DeletionCount.lean](../../lean/DeletionCount.lean) proves the combinatorial part of Section 4. For an arbitrary family of active supports it defines success on all subsets by avoiding those supports, identifies the successful deletions with the common intersection on a failing assignment, counts the losses, ordered pairs of distinct deletions and weighted incoming costs, and proves the pointwise and arbitrary finite weighted-average inequalities. This does not cover the label harmonic identities of Section 3, endpoint moment estimates, CUDA checks or rational certificates.

[SliceExchange.lean](../../lean/SliceExchange.lean) imports [SliceHarmonic.lean](../../lean/SliceHarmonic.lean). In scalar coordinates it proves the single-exchange coefficient in Section 3, the two-incoming-label identity, its action on harmonic lifts including the top degrees, and the same-degree product formula. Both `SliceExchange.lean` and `DeletionCount.lean` have been checked with Lean 4.36.0 and Mathlib. The endpoint and label decompositions together and the full primal feasibility argument are outside those checks.
