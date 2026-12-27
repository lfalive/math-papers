# Eighteen pure rows in band 19

Let $N=2^{19}$. Fix **any** 18 distinct even targets in $[N,2N)$ in one nonzero residue class modulo 3. Each is to be written as a sum of two primes, the smaller at most $N/2$. There is a selection with distinct endpoints and distinct unordered pair sums, including doubles. One arbitrary target in the other nonzero residue class can be added.

The profiles treated here are $(18,0,0)$ and $(18,1,0)$. This calculation gives a quantitative bound with only the eighteen red targets reserved. [Nineteen pure rows](Slice.md) and [one or two mixed rows](Mixed.md) cover $(19,0,0),(18,0,1),(17,0,2)$. Together with S12 these results give **all 110 profiles** at size nineteen. [Theorem S4](../../../paper.pdf#page=57) also gives a shorter proof of existence for the two profiles here, by deletion and insertion.

The proof below uses the v5 external row calculations, a finite product-space argument and one rational certificate. To verify the final bounds run

~~~powershell
python -B Check.py
~~~

in this directory with assertions enabled. This needs only the Python standard library and [dual.txt](dual.txt). It checks the scalar arithmetic and all dual constraints. It does not rerun the v5 row computations and does not formalize the argument in Lean. [Generate.py](Generate.py) is an optional search with NumPy, SciPy and Clarabel. Its floating-point output plays no role without the rational checks.

## 1. Experiment and events

Call the first 18 rows red. Omit decompositions containing 3. All red endpoints have one common nonzero residue $r$ modulo 3. For each target $i$, the untrimmed list $V_i$ consists of both endpoints of all allowed decompositions. Its size is $M_i\ge m=4222$. The endpoints of any such pair are distinct since the smaller prime is strictly below $N/2$. As on S9, delete both endpoints of any pair having an endpoint whose double is one of the other **17** red targets. The retained fraction in each row is at least
$$
 \alpha=(m-34)/m=4188/4222.
$$
Choose one endpoint independently and uniformly in each retained list and take its partner too. The lower bound below of $1/1000$ is for this experiment, for each fixed batch. It applies equally to uniform choices of the remaining unordered decompositions, since the lists are reflection invariant.

For each set $T$ of two, three or four red row labels, let $J_T$ be the **indicator** of the union of the corresponding conflicts in [the support classification](../README.md), using the full set of 18 targets at every stage. In the equations below $x,y,z,w$ may independently use either endpoint of their row, starting with row labels $i,j$ for $x,y$.

* For two rows use $x=y$, $3x=i+y$, $3y=j+x$, $2(x+y)=i+j$, or $x+y=s$ for any other red target $s$.
* For three rows use $2x=y+z$ and $2x+y=i+z$, for each of the three repeated positions. There are 48 oriented equations.
* For four rows use equality of the two sums for any of three pairings. There are 48 oriented equations.

No singleton conflict remains. Write $G_S=\prod_{T\subseteq S}(1-J_T)$ over the indicated support sizes. In particular $G_\varnothing=1$. The desired probability is $\mathbb E G_{[18]}$. A sum over oriented equations will be used as an upper bound on $J_T$ only when evaluating nonnegative moments.

## 2. Orthogonal coordinates and moment units

For any function of the independent row variables let $P_U$ be its orthogonal component indexed by $U$. Average out all rows outside $U$ and in each remaining row apply identity minus averaging in that row. Indeed the averaging operators are commuting orthogonal projections, so these operators $P_U$ give an orthogonal decomposition. In particular $P_\varnothing$ is expectation over endpoints for fixed row labels. Conditioning on a set $I$ of coordinates retains exactly the components with $U\subseteq I$.

For $r'=|T|-1$ we use the index $r'$ as $r$ below. With $r=1,2,3$ define
$$
 (u_1,u_2,u_3)=(4/m,48/10^6,48/10^6),\qquad
 (s_1,s_2,s_3)=(5,35,15),\qquad F_T=J_T/(u_rs_r).
$$
Let $\mu_r=\mathbb E(J_T/u_r)$ and $z_{r,j}=\mathbb E\|P_U(J_T/u_r)\|_2^2$. Average uniformly over $T$ of size $r+1$ from all 18 rows and $U\subseteq T$ of size $j$. The norm is over the endpoint choices. The second moment of the conditional mean of $J_T/u_r$ given $i$ uniformly selected coordinates of $T$, averaged over the labels, is
$$
 Z_{r,i}=\sum_{j=0}^i\binom ij z_{r,j}.
$$
A pointwise bound $c$ for the mean of $J_T/u_r$ for every fixed $T$ implies $z_{r,0}\le c\mu_r$.

## 3. Row inputs and rounding

As on S3 and S12 use class $H$ if [Score19.py](../Score19.py) gives at least $17/64$, and class $L$ otherwise. Let $h$ count the $H$ rows and $l=18-h$. The score serves only to choose valid upper bounds, with no restriction on their mix. All finite decimals are rational. The numerical inputs are for untrimmed rows. In a nonnegative expectation, each sampled endpoint costs at most $1/\alpha$ on passing to the trimmed lists, counting shared and independent copies separately.

### Two rows

Use $\beta=.485$, $\gamma=.378$ from [Gram19](../Gram19.md), and $\pi=.0284$, $X_t=.090t(t-1)+.0065$ for $t\ge2$ from [Pad19](../Pad19.md). These use the individual overlap and prime-support counts of `Gram19.py`, `PairGram19.py` and `PairSupport19.py`. In particular $\gamma$ applies to each pair and therefore also to groups of 17 neighbours. No extrapolation of a ranked 16-neighbour constant is needed.

For a fixed incoming row and **any** $d$ old rows the mean of $J_T/u_1$ averaged over these $d$ choices is at most
$$
 c(d)=\alpha^{-2}
 \left(\sqrt{(\gamma+(1-\gamma)/d)(17\beta+X_{17})}
                 +\beta/2+2\pi\right).
$$
Use $c(0)=0$ for empty sums. In `gram` positive square roots are bounded upwards on the $10^{-6}$ grid. In fact, for incoming $i$ take the 17 goals different from $i$. The goal $j$ handles endpoint equality with old row $j$ by reflecting the old endpoint. The square norm calculation in [Gram19](../Gram19.md) uses the prime-support refinement (1) of [Pad19](../Pad19.md) on these 17 goals. The midpoint $(i+j)/2$ need only be added when even and absent from the list. It costs at most $\beta/2$ since simultaneous reflection preserves that equation. The two triple-endpoint equations together cost at most $2\pi$.

For external goals count only $x+y=s$ with $x\ne y$ before trimming, since $x=y$ is covered by the goal $j$ after reflection. For two $H$ rows use the 18-target line of `BUDGET` in [Rank19.py](../Rank19.py). It is checked by the `l=18` iterations of [RankMeans19.py](../RankMeans19.py) for both residue classes, with the exact intersection and ranking checks in [Rank19](../Rank19.md) and Lemma S1 on S1–S3. Write $B_k$ for the `HH[k]` entry of [Check.py](Check.py) divided by 1000. For a fixed $H$ row the mean over any $k$ other $H$ rows before trimming is at most $B_k$, with the 16 external targets allowed to have either score class. Thus $\mu_1\le c(17)$ and when $h\ge2$ we also have
$$
 \mu_1\le\frac{h(h-1)B_{h-1}/\alpha^2+2hlc(h)+l(l-1)c(l-1)}{18\cdot17}.
$$
Take the $L$ row as incoming in the cross term. Also $z_{1,0}\le c(1)\mu_1$.

For the second moment first fix one old endpoint and work before trimming. Multiply each oriented conditional probability by $m$ and average over four orientations. For ordinary goals and midpoint call the resulting bound $Y$. Equivalently average over the two old orientations, including the midpoint for just one of the two when needed. This covers both distinct midpoint equations as the new endpoint runs over its two orientations. For each such orientation, the list sum is at most $(m/M_i)\sum_s 1_{V_i}(s-y)$ with at most 17 or 18 distinct goals. Its square has diagonal at most itself and expected off-diagonal at most $X_{17}$ or $X_{18}$ by the same prime-support estimate ($m/M_j\le1$). Jensen and the average over labels give
$$
 \mathbb E Y^2\le4+(X_{17}+X_{18})/2
$$
since $\mathbb E Y\le \alpha^2c(17)<4$. The two triple-endpoint terms together are at most 2 pointwise and have mean at most $2\pi$, hence second moment at most $4\pi$. Use the triangle inequality in $L^2$, then charge one fixed and two independent incoming samples. This gives
$$
 Z_{1,1}\le\alpha^{-3}
 \left(\sqrt{4+(X_{17}+X_{18})/2}+2\sqrt\pi\right)^2\le37.
$$

### Three rows

Set $K=10^6/m,\ G=44.151,\ T_0=18.20,\ P=69.12,\ Q=12.65$. From here on, the untrimmed means and second moments quoted for three and four rows are in units $10^{-6}$ and $10^{-12}$ respectively, before the orientation factors. Use the S8/S12 row data [Phase19](../Phase19.md), the full-band nonzero difference peak and unweighted cubic bound [Small](../Small.md), and the parity inequality (1) of [Parity19](../Parity19.md). The integer moment and support bounds include the v5 upward rounding. The single-direction bound $T_0$ includes the fixed-point transform error in [Small](../Small.md). For the full three-row direction average use the S13 shift and frequency estimate, with the S18 transform error allowances (1000 integer units per maximum in the $10^{12}$ scaling). The $H$ cap $Q$ dominates the $L$ cap $11.80$. These results for individual rows or triples are independent of the batch size.

After averaging the 48 directions, the union indicator divided by $u_2$ is dominated by $10^6$ times the averaged equation indicator. Thus $\mu_2\le Q/\alpha^3\le13$ even for fixed labels, giving $z_{2,0}\le13\mu_2$. Fixing one endpoint, the conditional mean has third moment at most $KP/\alpha^7$ by Jensen, the parity inequality for each of the remaining two-row convolutions, and the atom bound on the fixed coordinate. There is one shared sample and six other samples. Cauchy gives
$$
 Z_{2,1}\le\sqrt{KPQ/\alpha^{10}}\le475 .
$$

Fixing two endpoints, use the four shifts of [Parity19](../Parity19.md) for each choice of doubled row $a$ and sign class. With the two other labels $b,c$ they are $\pm(b+c-2a)/2,\ \pm(c-b)/2$. Of the 16 ordered pairs in the square, four diagonal terms cost $K$ times their means, which average at most $Q$ across all classes. Each nonzero difference costs at most $(K^2G^2P)^{1/3}$ by the nonzero difference peak, the same parity estimate and Hölder as in [Parity19](../Parity19.md). Repeated shifts off the diagonal are possible only if $2a=b+c$, in at most one of the three doubled positions. Then two ordered terms can cost $KT_0$ each. Bounding all 12 off-diagonal positions at the nonzero rate and adding this extra cost gives
$$
 Z_{2,2}\le\alpha^{-4}
 \left(KQ/4+3(K^2G^2P)^{1/3}/4+KT_0/24\right)\le2480.
$$

### Four rows

The unsigned four-row mean bound in [Parity19](../Parity19.md) gives $\mu_3\le9.401/\alpha^4\le9.72$ even for fixed labels, hence $z_{3,0}\le9.72\mu_3$. For three fixed coordinates use the averaged-sign calculation in [Batch20](../Batch20.md) with the band 19 parameters of [Parity19](../Parity19.md). This yields
$$
 Z_{3,3}\le\alpha^{-5}
 \left((2K\cdot9.401+7GT_0)/36+3\sqrt{127.04KT_0}/4\right)\le870.
$$

For two fixed coordinates use the six-shift estimate on S6 and S9, with **full** lists centered at half their targets. The proof of [ShiftFour19](../ShiftFour19.md) Section 1 applies to these integer laws. Take the S12 caps $(D_i^2,O_i)$ on the cubic sums of the difference law $r_i$ including and excluding zero, respectively. They are $(95.51,87.24)$ on $L$ and $(127.04,117.29)$ on $H$.

To see the averaging weights, fix two positions $a,b$ and average over the remaining $c,d$. For each choice of signs let $f_i$ be the endpoint characteristic function, $g_i=|f_i|^2$ and $\psi$ that of the six shifts. Using all signs and the reflected shifts has the same direction average as the original 48 equations. By the triangle inequality in the double Fourier integral for the second moment and $|xy|\le(|x|^2+|y|^2)/2$, the bound is the average over $i\in\{a,b\}$ and independent $j,k\in\{c,d\}$ of
$$
 10^{12}\iint g_i(u+v)g_j(u)g_k(v)|\psi(v)|^2\,du\,dv
 =10^{12}\mathbb E_\Delta\sum_t r_i(t)r_j(t)r_k(t+\Delta),
$$
with normalized circle measure and $\Delta$ the difference of two independent shifts. The two possibilities for $|\psi|^2$ agree by interchanging $u,v$. For zero difference Hölder and the arithmetic mean give $(D_i^2+D_j^2+D_k^2)/3$. Otherwise isolate $t=0,-\Delta$ and get $(O_i+O_j+O_k)/3+\varepsilon$, where $\varepsilon=KG(K+G)/10^6$. At most 8 of 36 ordered shifts have zero difference, and $D_i^2-O_i\ge\varepsilon$ for both caps. Thus the zero weight may be increased to $8/36$. After averaging over all supports and fixed positions, each role $i,j,k$ is uniform on the 18 labels. With two fixed and four other samples, each class contributes at most
$$
 \frac{8D_i^2+28(O_i+\varepsilon)}{36\alpha^6}
 \le \begin{cases}96&i\in L,\\128&i\in H.\end{cases}
$$
Consequently $Z_{3,2}\le96+32h/18$.

All final numerical comparisons above are in `row_arithmetic`. No new empirical row bound or assumed distribution of targets is used.

## 4. Success on nested random subsets

Choose a uniform random ordering of the 18 row labels independently of all endpoints. Write $S=S_d$ for its first $d$ labels, $i$ for the next one and $S^+=S\cup\{i\}$. Write $\mathbb E_i$ for integration in the endpoint variable of row $i$ at fixed labels. Put
$$
 A=G_S,\qquad Y=\mathbb E_iG_{S^+},\qquad
 W=\sum_{T\subseteq S^+,\,i\in T}\mathbb E_i J_T .
$$
All inner products and expectations now also average over the indicated label choices. Write $g_d=\mathbb E A$. We have $g_0=g_1=1$ and $0\le A-Y\le AW$ by the union bound. In particular
$$
 g_d\ge g_{d+1},\qquad
 \langle A,W\rangle\ge g_d-g_{d+1},\qquad
 \langle A-Y,W\rangle\ge g_d-2g_{d+1}+\|Y\|^2 .
$$
The last follows by multiplication by $A-Y$ since $A(A-Y)=A-Y$ and $AY=Y$.

For $0\le j\le3$ sum over $U\subseteq S$ of size $j$, and for $j=4$ sum over all sizes at least four. Let $x_{d,j},y_j,t_j$ be these sums, averaged over labels, of the squared norms of $P_U A$, $P_U Y$ and of their inner product respectively. The variable `u[j]` in the implementation represents $t_j$. Then
$$
 \sum_j x_{d,j}=g_d,\quad \sum_j t_j=g_{d+1},\quad \sum_j y_j=\|Y\|^2 .
$$
The $2$ by $2$ blocks with these diagonal and cross entries are Gram matrices, as are their level-zero versions augmented by the constant one. Empty levels have zero mass. Conditional on $S^+$ the removed row is uniform, so
$$
 y_j=(1-j/(d+1))x_{d+1,j}\quad(j\le3),\qquad
 y_4\le\max(0,1-4/(d+1))x_{d+1,4}.
$$
For fixed labels write $p_S=P_\varnothing G_S$. Then $0\le p_{S^+}\le p_S$, giving $x_{d+1,0}\le t_0\le x_{d,0}$. Also the conditional expectation of $G_{S^+}$ given just the endpoint of $i$ is between zero and $p_S$ by independence. Its second moment is at most $p_S p_{S^+}$. Subtracting $p_{S^+}^2$ and averaging gives
$$
 x_{d+1,1}\le(d+1)(t_0-x_{d+1,0}).
$$
All conditions involving $Y$ can be omitted at $d=17$.

## 5. Projected averages of conflicts

Fix $r\le d$ and $0\le j\le r$. Choose $U$ uniformly among the $j$-subsets of $S$. For $d\ge r+1$ let
$$
 H_d=\operatorname{avg}_{U\subseteq T\subseteq S,\ |T|=r+1} P_U F_T .
$$
Let $H_{d+1}$ be the same average in $S^+$, and $H^+_d$ the average in $S^+$ restricted to $i\in T$. Define the entries stored as `v`, `a` and `b` in the program by
$$
 v_d=\|H_d\|^2,\quad a_d=\langle P_U A,H_d\rangle,\quad
 b_d=\langle P_U A,H^+_d\rangle .
$$
All three depend on $r,j$. The norm includes the random labels and subset $U$. In particular $v_{r+1}=z_{r,j}/s_r^2$. Put
$$
 \lambda=\frac{r+1-j}{d+1-j},\qquad
 H_{d+1}=(1-\lambda)H_d+\lambda H^+_d .
$$
When $d=r$, omit $H_d$ and use $H_{d+1}=H^+_d$.

Given $S^+,U$, the removed $i$ is uniform in $S^+\setminus U$. Consequently $H_d$ averages to $H_{d+1}$ by symmetry of the labels outside $U$. Hence $\Delta=H_d-H_{d+1}$ is orthogonal to $H_{d+1}$, to the constant and to $P_U Y=P_U G_{S^+}$. In particular
$$
 e=\|\Delta\|^2=v_d-v_{d+1}\ge0,\qquad
 v_{d+1}+\left(\frac{1-\lambda}{\lambda}\right)^2e
   =\|H_d^+\|^2\le v_{r+1}
$$
by Jensen, since the induced pair $(T,U)$ has the uniform incidence law. The marginal law of $U$ in $S^+$ is uniform too.

Write $f=\lfloor\sqrt{\binom dj}\rfloor$. The main blocks in `system` are the Gram matrices of
$$
 fP_U A,\quad H_{d+1},\quad\Delta,\quad fP_U Y,\quad 1 .
$$
Omit $\Delta$ when $d=r$, the fourth vector when $d=17$, and the constant when $j>0$. The $(A,Y)$ entries use $x_{d,j},t_j,y_j$ multiplied by $f^2/\binom dj$. The unscaled remaining cross entries are
$$
 \langle P_U A,H_{d+1}\rangle=(1-\lambda)a_d+\lambda b_d,\qquad
 \langle P_U A,\Delta\rangle=\lambda(a_d-b_d),\qquad
 \langle P_U Y,H_{d+1}\rangle=a_{d+1}.
$$
At $j=0$ the entries against the constant are $g_d,\mu_r/s_r,0,g_{d+1}$. For that level put $C_r(d)=c(d),13,9.72$ respectively. For each fixed choice of labels the mean of $H_d^+$ at level zero is at most $C_r(d)/s_r$. Also its average given $S^+$ equals $H_{d+1}$. Hence
$$
 b_d\le C_r(d)g_d/s_r,\qquad
 b_d-a_{d+1}\le C_r(d)(g_d-g_{d+1})/s_r,\qquad a_{d+1}\ge0 .
$$
For the middle inequality use the nonnegative factor $p_S-p_{S^+}$.

Restoring the indices $(r,d,j)$, expand the two costs in Section 4 by orthogonality. For each support containing the incoming row only the $r$ old coordinates can occur. Each level has $\binom rj$ terms and the same incidence law as above. Thus
$$
 \langle A,W\rangle=
 \sum_{r=1}^{\min(3,d)}u_rs_r\binom dr\sum_{j=0}^r\binom rj b_{r,d,j}.
$$
For $\langle Y,W\rangle$ replace $b_{r,d,j}$ by $a_{r,d+1,j}$, since $H_d^+$ averages to $H_{d+1}$ given $S^+,U$.

**The missing top component.** For every $T\subseteq S^+$, $G_{S^+}F_T=0$ pointwise. Expand this identity in inner products and average over the supports $T$ of size $r+1$. The levels through $r$ sum to
$$
 R=\sum_{j=0}^r\binom{r+1}j a_{r,d+1,j}.
$$
The remaining inner product at $U=T$ must equal $-R$ after averaging. Its square is at most
$$
 x_{d+1,r+1}\frac{\mu_r/s_r}{u_rs_r\binom{d+1}{r+1}} .
$$
Indeed, for the first vector, averaging its squared norm over $T$ gives the mass divided by the number of supports, with an upper bound if $r+1=4$ because higher levels are pooled. The second squared norm is bounded by that of $F_T$, whose average is $\mu_r/(u_rs_r^2)$ since $J_T$ is an indicator. This gives the last $2$ by $2$ block for the correlation in `system`.

## 6. Checking the certificate

Every actual probabilistic variable has absolute value at most 20. In fact $g,x,y,|t|\le1$ and $\mu_r\le13$. Each $v_d\le v_{r+1}<4$ by Section 3 and the scales $s_r$. The mixed products $a,b$ have modulus at most 2 by Cauchy. These bounds are needed only on the actual variables.

Write the affine constraints as equalities $L=0$, inequalities $B\ge0$ and symmetric matrices $M\succeq0$. The certificate gives a positive integer denominator $D$, signed integer multipliers for the equalities, nonnegative integer multipliers for the inequalities and positive semidefinite integer matrices $Z$ for the blocks. Entries are ordered as in `system`, using the upper triangles column by column. The checker tests each $Z$ by a recursively scaled Schur complement, requiring a zero row on a zero pivot. Thus $\operatorname{tr}(ZM)\ge0$. Subtract the indicated linear combination of these constraints and traces from $Dg_{18}$. If the residual affine function is $r_0+\sum_i r_i w_i$, then
$$
 g_{18}\ge\frac{r_0-20\sum_i|r_i|}{D}.
$$
This pays explicitly for approximate stationarity. All operations in [Check.py](Check.py) are integer or rational. The same certificate applies for $0\le h\le18$. The displayed lines give $h$ followed by the floor of $10^9$ times the certified lower bound. The last line reports 620 variables, 300 matrix blocks, 2936 multiplier entries and a minimum floor of 1554967. In particular every composition satisfies $g_{18}\ge1/1000$.

## 7. Adding one pure blue row

The optional extra target $t$ is in the other nonzero residue class. After omission of 3, both its endpoints have residue $-r$ when red endpoints have residue $r$. The sums red-red, red-blue and blue-blue have three distinct residues. In particular the extra target could never occur as a red-red sum, including a double. There is no cost for reserving it during the red experiment.

Given a successful choice of the 36 red endpoints, the pure blue list has at least 4222 oriented choices $x$, with partner $y=t-x\ne x$. The only new collisions possible are between two red-blue sums. Avoiding the nonzero ordered red differences for $x-y=2x-t$ suffices. This excludes at most $36\cdot35$ choices by injectivity, strictly fewer than 4222. This is the S11 argument without any previously selected blue endpoint or mixed pair. If one also samples the blue row independently on its untrimmed list omitting 3, the joint success probability is at least $(1-1260/4222)/1000$.
