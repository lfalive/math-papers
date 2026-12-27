# All 18 targets in the last 96 rows of band 18

Take **any 18 different even integers in $[524096,524288)$**. For every one choose a prime pair summing to it with the smaller prime at most $131072$. The choices can be made so that all endpoints are distinct and all unordered sums of two endpoints are distinct, including doubles. The success probability of independent uniform choices, after omitting the prime 3 and with no further trimming, is at least $501939/10^9$. The same existence statement for any smaller batch in this interval follows by extension and restriction. This meets the full batch size for band 18 on this interval only.

Set $N=2^{18}$. The separation condition $2\min S-\max S\ge3N/2$ holds. Apply [Separated](Separated.md), Sections 1 and 4, with $n=18$ and the inputs below. Keep the original normalization $m=2328$ for the two-row events. All sampling can be done on the small endpoints.

## Small-side inputs

The estimates in the notation of [Separated](Separated.md) are
$$
 (m_0,E,D^2,O,R,T,G,P)=(1205,39.01,2504,1971,51.1,84,148,1557).
$$
Take the single-direction three-row bound $T=84$ from [Upper](../Upper.md), valid throughout the upper half of the band. [Terminal18.py](Terminal18.py) checks all remaining entries directly. The row lengths are less than 5000. The integer difference computations and parity restriction are as in [the 17th-band terminal case](Separated.md). The sum of cubes of the raw counts is at most $5000^4$, and the scaled comparisons use Python integers.

For $R$ use the same phase argument on compressed coordinates $(p-1)/2$, with $1\le t<96$ as the range for the nonconstant cosine coefficients. The positive-sign transform now has length $2^{17}$, using 15 half-angle steps, 17 binary butterfly stages and common dyadic weights chosen from all 96 rows. The same error analysis applies. With allowance 1000 per scaled entry, the weighted integer maximum 303136381 gives $(303136381+6000)/(6\cdot10^6)<51.1$. The independent library FFT checks on 24 rows are separate from the transform used for verification.

## Pair costs

Use [Joint](../Joint.md), Sections 1 and 2, directly with $l=18$. There are at most 16 distinct external shift sets per ordered row pair, in addition to the mandatory shifts for endpoint equality and the midpoint. In compressed small-side coordinates index the 96 targets by $i=0,\ldots,95$. For incoming $i$ and old $j$, the mandatory shifts are $0,i-j$ and also $(i-j)/2$ if integral. An external label $s$ gives $s-j,i-s$. A coincident pair of shifts is already covered by the midpoint. The mirror $i+j-s$ gives the same two shifts and only one representative need be retained.

For each ordered pair of distinct rows the script forms the indicator-sum columns on the old row. It computes their dot products with packed bits. Write a column as $u+2v$ with binary vectors $u,v$. The dot product with $a+2b$ is the sum of the four intersection sizes with weights $1,2,2,4$, respectively. The first moment takes the mandatory column and the largest 16 external counts. The second takes the mandatory diagonal and the largest 16 external charges. Each external charge adds its diagonal, twice its product with the mandatory column and its 15 largest products with other external columns. The raw bound on a second numerator is $35^2\cdot5000$. Multiplication by $2328^2\cdot1000$ and the upward rounding offset fit in signed 64-bit arithmetic.

After normalizing as in [Joint](../Joint.md) and rounding **each pair** upward to the next thousandth, the largest first and second bounds are 1.322 and 2.338. Sorting over all old rows at each fixed incoming row, the averages of the 17 largest entries are at most 1.218 and 2.030 respectively. This holds simultaneously for every selection of 17 neighbors, even though the two sorts can use different orderings. Thus take
$$
 c(d)=1.322\quad(1\le d<17),\qquad c(17)=1.218,\qquad Z=2.030.
$$
The smaller final constants are used only on averages over all 17 neighbors. For $z_{1,0}\le c(1)\mu_1$ the pointwise bound remains 1.322.

## Checks

In this directory with assertions enabled, run

~~~powershell
python -B Terminal18.py
python -B Window18.py
~~~

The row script needs NumPy. The final script checks [window18.txt](window18.txt) with standard Python and the source dependencies of [Deletion](Deletion.md). The output gives 1872 variables, 740 Gram blocks, 4232 multipliers and probability floor 501939 in units of $10^{-9}$. To search for a certificate use `round_solution(s,find(s,dynamic=False))` from [Generate.py](Generate.py) with `s=window_system()`. The search is independent of the exact certificate checks.

The proof uses the written arguments in [Separated](Separated.md) and [Deletion](Deletion.md), the indicated $T$ input and the two checks above. The ancillary Lean results have the same scope as for those arguments. The full interval statement and numerical calculations have not been formalized.
