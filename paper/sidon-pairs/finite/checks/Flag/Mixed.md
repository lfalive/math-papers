# One or two mixed rows in a nineteen-target batch

Let $a+c=19$ with $c=1$ or 2. Use $a$ pure red targets, all in the same nonzero residue class modulo 3, and $c$ multiples of 3. There is a simultaneous selection throughout band 19. In the independent experiment below, the probability of success is at least $1/10000$. Both profiles use the **same** rational certificate as [the pure 19-row calculation](Slice.md).

Consequently $(17,0,2),(18,0,1),(19,0,0)$ are all covered. [The eighteen-row proof](README.md) supplies $(18,1,0)$. Together with the 106 complete profiles of S12 in Supplement S, **every** set of 19 distinct even integers in $[2^{19},2^{20})$ can be represented by pairs of primes with the smaller at most $2^{18}$, all endpoints distinct and all unordered sums including doubles distinct. Fewer targets follow by adjoining arbitrary fresh targets in the same band and restricting the selection. The displayed probability bound concerns the indicated experiments and profiles only.

Run `python -B Mixed.py` here with assertions enabled. This needs [Check.py](Check.py), [Slice.py](Slice.py), [slice.txt](slice.txt) and [Mixed.py](Mixed.py). The last file counts the allowed orientations, checks the moment arithmetic and verifies the certificate on the resulting common bounds. As in [Slice](Slice.md), this is a proof with external row calculations, not a Lean proof of the application.

## 1. Sampling

Normalize colors modulo 3 so that the pure targets have color 2 and the pure endpoints color 1. As in [Palette](../Palette.md), after omitting the prime 3 a mixed row has one endpoint of each nonzero color. Sample uniformly from its color-1 half-list and take the partner as well. Pure rows still use both endpoints. In both cases every pair in the list has equal probability.

In every row delete choices whose doubled endpoint is another prescribed sum. A pure row loses at most $2(a-1)$ endpoints. A mixed row loses at most $a$ choices, since only its color-1 endpoint can meet a red target on doubling. Mixed half-lists have size at least 4275 by [Line19](../Line19.md). Thus the retained fraction is at least $\alpha=4186/4222$ throughout. Sample independently in these trimmed lists. Keep the entire set of 19 targets reserved for all subsets. The indicators $J_T$ and scales $u_r,s_r$ are those of [README](README.md) with this experiment.

All bounds before trimming below use the full pure or mixed half-lists, with the orientation of an endpoint determining whether a reflection is needed. They use the uniform inputs $K=10^6/4222$, $G=44.151$, $E=9.401$, $D^2=127.04$, $T_0=18.20$ of [Small](../Small.md) and [Palette](../Palette.md). For any orientation these are the peak, nonzero difference peak, difference square and cube sums and one-equation three-row bound, in the same units as [README](README.md). Reflections and translations preserve the required bounds. No symmetry of a mixed half-list about its target midpoint is assumed.

## 2. Pair means

Normalize by $1/u_1=m/4$ with $m=4222$. Write $C(d)=\alpha^2 c(d)$ for the **untrimmed** 19-row cap from [Slice](Slice.md). The goal here is a mean at most $C(d)$ for any incoming row and any $d$ old rows. This will retain the same cap $c(d)$ after trimming.

**One pure and one mixed.** Write $i$ for the pure target and $j$ for the mixed target. Let $x$ run over the two orientations of $i$ and $y$ be the color-1 endpoint of $j$. After the residue test, the possibilities for each $x$ are
$$
 x+y=s\quad(s\text{ any of the }a\text{ red targets}),\qquad
 x+j-y=t\quad(t\text{ one of the other }c-1\text{ mixed targets}),\qquad
 3x=i+y .
$$
The first list includes $s=i$ to cover endpoint equality by reflecting $x$. A midpoint equation is impossible because it would require $x$ plus one mixed endpoint to have color 1. No triple-endpoint equation with the mixed endpoint tripled survives.

For one fixed orientation, put $Z=m\Pr(x+y\text{ is a red target}\mid x)$ on untrimmed lists. By the mixed half-list difference excess in [Palette](../Palette.md),
$$
 \mathbb E Z^2\le\mathbb E Z+X^C_a,\qquad
 X^C_a=(a-1)(.137a+.131).
$$
Indeed each nonzero difference occurs in at most $a-1$ ordered goal pairs. The diagonal coefficient and $m/M_i$ are at most one. Hence $\mathbb E Z\le1/2+\sqrt{1/4+X^C_a}$. The second list contributes at most $c-1$ after multiplication by $m$. For the last equation the [MixedGram19.py](../MixedGram19.py) bound is $.0361$, as in [Parity19](../Parity19.md). Multiplying by $2/4$ for the two pure orientations and the chosen normalization gives
$$
 \tfrac12\big(1/2+\sqrt{1/4+X^C_a}+c-1+.0361\big)\le4.
$$

**Two mixed.** Here $c=2$. There are at most 17 red goals, each requiring both color-1 endpoints. There are two same-color equalities and one midpoint equation (the two opposite-color directions are equivalent by simultaneous reflection). No triple-endpoint or external mixed-target equation is possible. Conditional on either row there are at most 20 choices in the other list, giving a pointwise normalized bound $20/4=5$.

**Combining the rows.** If the incoming row is mixed, at most one neighbour is mixed. The mean is at most $4+1/d\le C(d)$ by direct comparison for $1\le d\le18$. If it is pure and all neighbours are pure, the pure bound still applies with fewer red goals. If it is pure and $k\ge1$ neighbours are mixed, write $v=d-k$. For the pure neighbours the ordinary bound with $a-1$ goals and $\gamma=.378$ is
$$
 C_a(v)=\sqrt{\big(.378+.622/v\big)
 \big((a-1)\cdot.485+.09(a-1)(a-2)+.0065\big)}+.485/2+2\cdot.0284
$$
for $v>0$, and use zero at $v=0$. The checker compares $v C_a(v)+4k\le d C(d)$ for $1\le k\le\min(c,d)$ and $C_a(a-1)\le C(18)$ for each allowed $a$. Thus $\mu_1\le c(18)$ and $z_{1,0}\le c(1)\mu_1$.

## 3. Pair second moments

The pure-pure argument in [README](README.md) with up to 18 ordinary goals, $X=(X_{18}+X_{19})/2$ and mean at most $C(18)$ over all pure pairs gives
$$
 Z_{1,1}^{\rm pure}\le\alpha^{-3}
 (\sqrt{C(18)+.09\cdot18^2+.0065}+2\sqrt{.0284})^2\le40 .
$$
For two mixed rows use $5^2/\alpha^3\le40$. For one mixed and one pure take the ordinary list $x+y=s$ above. Conditional on either variable, the second moment of the probability multiplied by $m$ for this list in one orientation is at most
$$
 a+a(a-1)G/K .
$$
The diagonal is at most $a$. For a nonzero difference use the remaining list's difference peak and $m$ times the fixed row's atom bound at most one. The other two kinds of equations together have pointwise bound $c$ in the same units, since each equation is injective in either unknown endpoint. The triangle inequality and the two orientations give the trimmed upper bound
$$
 \frac{(\sqrt{a+a(a-1)G/K}+c)^2}{4\alpha^3}\le40.
$$
It follows that $Z_{1,1}\le40$ without a restriction on the score composition.

## 4. Larger supports

By [the residue test](../Palette.md), the numbers of oriented equations for three and four rows are respectively $(48,48)$ on pure supports, $(20,24)$ with one mixed row and $(14,20)$ with two. The short function `counts` checks this by enumerating the endpoint colors and all repeated positions or pairings. Put $u=20/48$ and $v=24/48$.

On pure supports use the arguments of [README](README.md) with $\alpha=4186/4222$, throughout using the larger of the two score-class caps. These give the first numerical column below. For a support with at least one mixed row, use Jensen on the remaining terms with the reduced direction factors. In particular the three-row mean is at most $uT_0/\alpha^3$. For one fixed coordinate, a single equation's conditional mean has third moment at most $K D^2/\alpha^7$. This uses the ordinary cubic convolution bound in [Batch20](../Batch20.md) for the two other rows, allowing nonzero dilations. Cauchy with the mean then gives $u^2\sqrt{K D^2 T_0}/\alpha^5$. For two fixed coordinates the remaining atom bound suffices.

For four rows and any direction, the mean cap is $E$ before trimming by Cauchy on the two sum laws. With two fixed coordinates the second moment is bounded by $D^2$ by Hölder on these laws. With three fixed coordinates use the remaining atom bound times the mean. These estimates give the second column.

| Quantity | Pure support | At least one mixed row |
|---|---:|---:|
| Mean for $r=2$ | 13 | $u T_0/\alpha^3\le7.8$ |
| $Z_{2,1}$ | 476 | $u^2\sqrt{K D^2 T_0}/\alpha^5\le140$ |
| $Z_{2,2}$ | 2490 | $u^2 K T_0/\alpha^4\le800$ |
| Mean for $r=3$ | 9.73 | $v E/\alpha^4\le4.89$ |
| $Z_{3,2}$ | 129 | $v^2 D^2/\alpha^6\le34$ |
| $Z_{3,3}$ | 875 | $v^2 K E/\alpha^5\le590$ |

For fixed-label means and the bounds on $z_{r,0}$ retain the unrounded upper bounds $12.65/\alpha^3$ and $9.401/\alpha^4$ for $r=2,3$ respectively. These also cover the mixed estimates.

## 5. One certificate

A uniform support of size $r+1$ contains any one designated mixed label with probability $(r+1)/19$. Hence for every line of the table the full average is at most the convex combination with weight $(r+1)/19$ on the mixed column. This is valid also with two mixed labels. No incidence average conditional on a smaller batch uses this reduction.

All remaining constraints of [Slice](Slice.md) are unchanged. The harmonic decomposition uses uniform labels and allows different independent endpoint laws in different rows. The scales and the bound of 20 on the variables remain valid. Substituting the new moment bounds in the same system and using the same multipliers gives `PASS 1141 330 3272 634851`. Thus the certified lower bound exceeds $1/10000$ for both profiles.
