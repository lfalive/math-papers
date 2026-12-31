<a id="english"></a>

# Goldbach representations

[All topics](../README.md#papers) · [中文导读](#chinese) · [PDF history](../VERSIONS.md#topic-goldbach) · [Checks](../README.md#checks)

The first paper removes the Goldbach assumption from a multiplicative uniqueness result. The next eleven study a possible exceptional real zero, density thresholds for prime subsets, quadratic characters on the summands, prime midpoints, prescribed digits, binary words, counts along sparse shifts, prime pairs in growing moduli, sparse bases, the spectrum of the representation matrix and gaps in prime rank. Other papers study quadratic overlap, missed targets, common summands, binary shifts, sparse prime classes and erasures. The interval certificate checks every even number within its stated ranges. The binary Goldbach conjecture remains open.

### [The parallelogram equation on prime pairs](../paper/prime-parallelogram/README.md)

For distinct prime inputs there are exactly two multiplicative solutions. With $f(0)=0$, one diagonal equation leaves only the square function. The paper also gives a sparse choice of tests and disjoint paths from almost all even targets. [Theorem 4](../paper/prime-parallelogram/paper.pdf#page=13) classifies the odd-prime solutions. The test at $(3,2)$ alone then recovers the original two solutions. [Appendix A](../paper/prime-parallelogram/paper.pdf#page=17) gives a second sieve used to formalize the entire multiplicative classification in Lean.

[PDF](../paper/prime-parallelogram/paper.pdf) (20 pages) · [LaTeX](../paper/prime-parallelogram/paper.tex) · [Lean](../paper/prime-parallelogram/lean/) · [Checks](../paper/prime-parallelogram/check.py) · [Versions](../VERSIONS.md#prime-parallelogram)

### [Real zeros and rough Goldbach representations in arithmetic progressions](../paper/rough-responses/README.md)

Count $n=p+x$ with $p$ prime and $x$ a product of $k$ primes all exceeding $n^{1/u}$. For each even residue class of an even modulus $D=X^{o(1)}$, [Theorem 1](../paper/rough-responses/paper.pdf#page=3) gives a relative mean square formula retaining the local contribution of a possible exceptional real zero. [Theorem 4](../paper/rough-responses/paper.pdf#page=21) characterizes the real zero-free intervals equivalent to upper or lower bounds on the composite layers. These intervals remain open.

[PDF](../paper/rough-responses/paper.pdf) (30 pages) · [LaTeX](../paper/rough-responses/paper.tex) · [Lean and checks](../paper/rough-responses/checks/) · [History](../VERSIONS.md#rough-responses)

### [Goldbach counts in dense prime subsets at logarithmic exceptional scales](../paper/rough-subsets/README.md)

[Theorem 1](../paper/rough-subsets/paper.pdf#page=2) finds the threshold $1-\alpha/2$ for a prime set to miss fewer than $X/\log^a X$ even targets for every fixed $a>0$. Densities are measured on prefixes ending in $[X,2X]$ in every reduced class modulo the product of primes through $(\log\log X)^\alpha$, with $0<\alpha<1$. [At the threshold](../paper/rough-subsets/paper.pdf#page=31) a fixed set can miss more than $X/\log X$ targets infinitely often, whereas $a<1$ still gives the bound. [Theorem 4](../paper/rough-subsets/paper.pdf#page=6) exchanges remainders simultaneously over a whole list of widths.

[PDF](../paper/rough-subsets/paper.pdf) (54 pages) · [LaTeX](../paper/rough-subsets/paper.tex) · [Lean and checks](../paper/rough-subsets/checks/) · [History](../VERSIONS.md#rough-subsets)

### [Prescribing all Legendre symbols among Goldbach summands](../paper/prime-patterns/README.md)

For almost every even $n$ of size $X$, [Theorem 1](../paper/prime-patterns/paper.pdf#page=2) counts systems of $s\le c\log X$ representations with all $\binom{2s}2$ Legendre signs prescribed and all primes distinct. [Theorem 10](../paper/prime-patterns/paper.pdf#page=49) counts monochromatic progressions with specified signs on their two sides under a size condition. [Theorem 12](../paper/prime-patterns/paper.pdf#page=61) gives the adjacent-sign version for every sufficiently large even integer when the second summand may be a product of two primes.

[PDF](../paper/prime-patterns/paper.pdf) (74 pages) · [LaTeX](../paper/prime-patterns/paper.tex) · [Lean and checks](../paper/prime-patterns/checks/) · [History](../VERSIONS.md#prime-patterns)

### [Prime midpoints and simultaneous Sidon selections in Goldbach representations](../paper/prime-midpoints/README.md)

[Theorem 1](../paper/prime-midpoints/paper.pdf#page=2) selects primes $p_n+q_n=2n$ outside one fixed exceptional set. Whenever $n,n+6$ both occur, both column means are prime. In each short window the selected endpoints are Sidon and their sums avoid the omitted targets. [Theorem 2](../paper/prime-midpoints/paper.pdf#page=4) permits branching. [Theorem 5](../paper/prime-midpoints/paper.pdf#page=28) keeps every large row, allowing squarefree semiprimes only in the second column on exceptional rows.

[PDF](../paper/prime-midpoints/paper.pdf) (51 pages) · [LaTeX](../paper/prime-midpoints/paper.tex) · [Lean and checks](../paper/prime-midpoints/checks/) · [History](../VERSIONS.md#prime-midpoints)

### [Congruent digits in Goldbach representations and rough Chen pairs in moving intervals](../paper/prime-digits/README.md)

[Theorem 1](../paper/prime-digits/paper.pdf#page=2) selects one sequence of representations in which the last $76j$ binary or ternary digits of the index determine the last $j$ digits of both endpoints in the same base. The first endpoint is prime. The second can be a rough semiprime on exceptional rows. [Theorems 3–6](../paper/prime-digits/paper.pdf#page=4) count Chen pairs in moving intervals and progressions. [Theorem 10](../paper/prime-digits/paper.pdf#page=58) allows a positive fraction of arbitrary binary positions of one summand to be prescribed, with a uniform asymptotic for two primes outside one small exceptional set. [Corollary 11](../paper/prime-digits/paper.pdf#page=59) permits adaptive tests on both summands.

[PDF](../paper/prime-digits/paper.pdf) (95 pages) · [LaTeX](../paper/prime-digits/paper.tex) · [Lean and checks](../paper/prime-digits/checks/) · [History](../VERSIONS.md#prime-digits)

### [Goldbach pairs containing all binary words](../paper/binary-words/README.md)

Let $X=2^k$ and take $p+q=N$ with $X/4\le p<X/2$ for even $N\in[X,2X)$. In each summand count the missing $h$-bit words among its low $k$ bits. If $k/2^h-\log(2^h)\to t$, [Theorem 1](../paper/binary-words/paper.pdf#page=2) gives independent Poisson limits of mean $e^{-t}$ for a uniform prime pair at almost every target. [Theorems 2–3](../paper/binary-words/paper.pdf#page=2) prescribe longer complete words. [Section 15](../paper/binary-words/Finite.tex) covers every even target from $2^{20}$ to $2^{28}-2$ with both summands prime and all eight three-bit words in each.

[PDF](../paper/binary-words/paper.pdf) (39 pages) · [LaTeX](../paper/binary-words/paper.tex) · [Lean and checks](../paper/binary-words/checks/) · [History](../VERSIONS.md#binary-words)

### [Goldbach asymptotics along sparse shifts and sharp medians for powers](../paper/power-shifts/README.md)

[Theorem 1](../paper/power-shifts/paper.pdf#page=2) uses one moment condition on a sample to obtain the full singular series asymptotic with arbitrary logarithmic precision. At every large $n$ this includes $2(n+\lfloor j^\theta\rfloor)$ with fixed $\theta>0$ and $n^{8/33+\varepsilon}\le J^\theta\le n$. [Theorem 4](../paper/power-shifts/paper.pdf#page=6) finds the best factor comparing the median along integral powers to the central count outside a small exceptional set of centres. For squares the factor rounds to 2.146844.

[PDF](../paper/power-shifts/paper.pdf) (35 pages) · [LaTeX](../paper/power-shifts/paper.tex) · [Lean and checks](../paper/power-shifts/checks/) · [History](../VERSIONS.md#power-shifts)

### [Goldbach sums in individual progressions up to the two-thirds range](../paper/prime-grids/README.md)

[Theorem 1](../paper/prime-grids/paper.pdf#page=3) gives a weighted mean square formula over even targets and compatible residues for each $B\le X^{2/3-\varepsilon}$ whose distinct prime factors have product at most a fixed power of $\log X$. [Theorem 6](../paper/prime-grids/paper.pdf#page=27) treats larger radicals with a possible real zero correction. [Theorem 8](../paper/prime-grids/paper.pdf#page=31) gives simultaneous estimates for high and low bit labels outside a small exceptional set of targets.

[PDF](../paper/prime-grids/paper.pdf) (40 pages) · [LaTeX](../paper/prime-grids/paper.tex) · [Lean and checks](../paper/prime-grids/checks/) · [History](../VERSIONS.md#prime-grids)

### [Prime partners for unique sums in sparse additive bases](../paper/prime-bases/README.md)

[Theorem 1](../paper/prime-bases/paper.pdf#page=2) gives a set of primes and products of two primes of size $\asymp\sqrt{X\log X}$ through $X$. In each large dyadic interval one prime gives uniquely represented sums with all retained small members up to $\eta N/\log^2 N$. [Theorem 2](../paper/prime-bases/paper.pdf#page=3) permits prescribing the number of unique sums in each interval. The all-prime variant requires further hypotheses.

[PDF](../paper/prime-bases/paper.pdf) (47 pages) · [LaTeX](../paper/prime-bases/paper.tex) · [Lean and checks](../paper/prime-bases/checks/) · [History](../VERSIONS.md#prime-bases)

### [Low-rank approximation of Goldbach rows](../paper/prime-rows/README.md)

For $H$ consecutive targets, project the rows $r_n(x)=1_Q(n-x)$ onto one $d$-dimensional space. When both column and partner sets are prime sets and the rows contain enough pairs, the optimal retained fraction has order $\log(2d)/\log(2H)$ for $1\le d\le H$. [Theorem 6](../paper/prime-rows/paper.pdf#page=10) also covers arbitrary steps. [Theorem 13](../paper/prime-rows/paper.pdf#page=28) gives the optimal constant terms in the universal interval lower bounds for integer and prime columns. [Theorem 15](../paper/prime-rows/paper.pdf#page=39) realizes both spectra on actual prime differences.

[PDF](../paper/prime-rows/paper.pdf) (45 pages) · [LaTeX](../paper/prime-rows/paper.tex) · [Lean](../paper/prime-rows/lean/) · [Checks](../paper/prime-rows/checks/) · [Versions](../VERSIONS.md#prime-rows)

### [Gaps in prime rank among Goldbach summands](../paper/prime-ranks/README.md)

On the ordered list of odd primes below $n$, mark $p$ when $n-p$ is prime. In every window of $H$ even targets above $N$ with $N^{8/33+\varepsilon}\le H\le N/8$, [Theorem 6](../paper/prime-ranks/paper.pdf#page=17) gives a sharp criterion for retaining a proportion $1-o(1)$ of marks with gaps exceeding $d$, outside $o(H)$ targets. The criterion is $d=o(\log N)$. [Theorems 1–3](../paper/prime-ranks/paper.pdf#page=2) give stronger exceptional set estimates for smaller gaps and count occupied blocks simultaneously at all scales.

[PDF](../paper/prime-ranks/paper.pdf) (20 pages) · [LaTeX](../paper/prime-ranks/paper.tex) · [Lean and checks](../paper/prime-ranks/checks/) · [History](../VERSIONS.md#prime-ranks)

### [Three translates with small quadratic overlap](../paper/three-translates/README.md)

[Theorem 1](../paper/three-translates/paper.pdf#page=1) mixes three translates of a bounded sequence with weights $1/3,1/6,1/2$. At mass at least $75T/4$ and height at most one, shifts in $[0,T]$ save $T/2$ in the quadratic bound. Two shifts can fail. [Theorem 5](../paper/three-translates/paper.pdf#page=5) gives the sharp asymptotic cost of selecting many shifts under an interval bound. [Corollary 6](../paper/three-translates/paper.pdf#page=6) gives normalized cost 10 up to mass $2.733578Y$ under two explicit interval bounds, with a Lean proof. For rough composites the cited sieve input uses Dirichlet GRH and the mass hypothesis remains open.

[PDF](../paper/three-translates/paper.pdf) (8 pages) · [LaTeX](../paper/three-translates/paper.tex) · [Lean and checks](../paper/three-translates/checks/) · [History](../VERSIONS.md#three-translates)

### [Avoiding logarithmically many prime translates](../paper/prime-translates/README.md)

Restricting one summand to $K\log X$ odd primes up to $X$ leaves a positive fraction of the even targets in $(2X,3X]$ uncovered. This paper sharpens a doubly exponential bound and determines the optimal limiting mean for random subsets. [Theorem 4](../paper/prime-translates/paper.pdf#page=15) gives an equality test for pools of positive relative density. [Theorem 5](../paper/prime-translates/paper.pdf#page=23) supplies a lower tail bound verified in Lean.

[PDF](../paper/prime-translates/paper.pdf) (27 pages) · [LaTeX](../paper/prime-translates/paper.tex) · [Variational proofs](../paper/prime-translates/lean/) · [Sampling](../paper/prime-translates/sample/) · [Checks](../paper/prime-translates/FiniteBound.py) · [Versions](../VERSIONS.md#prime-translates)

### [Common prime summands for shifted Goldbach problems](../paper/common-summands/README.md)

For $n^{8/33+\varepsilon}\le H\le n/8$, every sufficiently large even $n$ has the following property. Apart from $O_A(H/\log^A n)$ shifts, the shifted targets $n+2h$ satisfy both the central prime count and the rough correlation bound of [Theorem 6](../paper/common-summands/paper.pdf#page=28). [Theorem 5](../paper/common-summands/paper.pdf#page=20) gives the distribution of rough summands. [Corollary 5](../paper/common-summands/paper.pdf#page=32) applies these estimates to common prime summands. Without the cost condition, [Theorem 3](../paper/common-summands/paper.pdf#page=11) reaches $H\ge n^{1/15+\varepsilon}$. [Theorems 8–9](../paper/common-summands/paper.pdf#page=34) treat every sieve threshold at once and give a signed formula with Dickman weights. [Theorem 10](../paper/common-summands/paper.pdf#page=47) gives a second-order minimum for exactly $k$ translations when $kY(m)/(m\log^2m)\to\infty$. Theorems 1–2 keep their two hypotheses and the v2 disclosure of Dirichlet GRH.

[PDF](../paper/common-summands/paper.pdf) (60 pages) · [LaTeX](../paper/common-summands/paper.tex) · [Lean](../paper/common-summands/lean/) · [Checks](../paper/common-summands/lean/verify.py) · [Short windows](../paper/common-summands/Profile.tex) · [Weights](../paper/common-summands/Weights.tex) · [Profile checks](../paper/common-summands/profile/) · [Optimal cost](../paper/common-summands/Optimal.tex) · [Discrete proofs](../paper/common-summands/optimal/) · [Versions](../VERSIONS.md#common-summands)

### [Partial binary translations and correlations of Goldbach representations](../paper/xor-pairs/README.md)

For $N=2^b$ and even $4N\le n\le N^K$, with fixed $K>1$, [Theorem 6](../paper/xor-pairs/paper.pdf#page=10) bounds the number of $x<N$ for which both $x$ and its translate by a prescribed nonzero XOR mask give prime pairs of sum $n$. The bound is $O_K(N(\log b)^{12}/b^4)$ for every mask. [Theorem 1](../paper/xor-pairs/paper.pdf#page=2) classifies ordered-pair distances under partial translations. In fixed proportional ranges the diameter is three for almost every even target.

[PDF](../paper/xor-pairs/paper.pdf) (18 pages) · [LaTeX](../paper/xor-pairs/paper.tex) · [Sieve](../paper/xor-pairs/Digital.tex) · [Lean](../paper/xor-pairs/lean/) · [Checks](../paper/xor-pairs/checks/) · [Versions](../VERSIONS.md#xor-pairs)

### [A thin partition of the primes for simultaneous Goldbach representations](../paper/thin-primes/README.md)

One fixed partition into thin classes serves overlapping intervals with an exceptional set. Lean verifies transfer and counting. Analytic estimates give the almost-all application.

[PDF](../paper/thin-primes/paper.pdf) (6 pages) · [LaTeX](../paper/thin-primes/paper.tex) · [Lean](../paper/thin-primes/lean/) · [Checks](../paper/thin-primes/checks/) · [Versions](../VERSIONS.md#thin-primes)

### [Disjoint prime pairs for 25,000 prescribed sums near a billion](../paper/prime-interval/README.md)

Lean certifies at least 100,000 ordered pairs for each of 33,554,432 even targets. Any list of up to 25,000 of these totals admits disjoint prime pairs, including repeated targets.

[PDF](../paper/prime-interval/paper.pdf) (4 pages) · [LaTeX](../paper/prime-interval/paper.tex) · [Lean](../paper/prime-interval/lean/) · [Checks](../paper/prime-interval/checks/) · [Versions](../VERSIONS.md#prime-interval)

### [Sidon erasures in several prime-pair graphs](../paper/sidon-erasures/README.md)

After excluding a sparse set of even targets, the paper gives a uniform lower bound on the number of Sidon sets whose deletion destroys every representation for several targets. It also treats partial erasures.

[PDF](../paper/sidon-erasures/paper.pdf) (8 pages) · [LaTeX](../paper/sidon-erasures/paper.tex) · [Lean](../paper/sidon-erasures/lean/) · [Checks](../paper/sidon-erasures/checks/) · [Versions](../VERSIONS.md#sidon-erasures)

### [A fixed Sidon set of small prime summands](../paper/sidon-banks/README.md)

A single Sidon set of small primes controls both summand size and multiplicity outside an exceptional set. The analytic estimate assumes Dirichlet GRH. Lean checks the transfer.

[PDF](../paper/sidon-banks/paper.pdf) (8 pages) · [LaTeX](../paper/sidon-banks/paper.tex) · [Lean](../paper/sidon-banks/lean/) · [Checks](../paper/sidon-banks/checks/) · [Versions](../VERSIONS.md#sidon-banks)

---

<a id="chinese"></a>

## 哥德巴赫表示

[全部分类](../README.md#chinese) · [English](#english) · [本类版本](../VERSIONS.md#topic-goldbach) · [复核方法](../README.md#checks)

第一篇去掉了乘性唯一性定理中的哥德巴赫假设。接下来十一篇分别研究例外实零点、素数子集的密度门槛、分拆端点间的二次特征、素数中点、指定位、二进制字串、稀疏平移上的表示数、大模数余类中的素数分拆、稀疏加法基、表示矩阵的谱与素数名次间隔。其余论文考察平移的二次交叠、限用一组素数时遗漏的目标、共同素数加数、二进制平移、稀疏分组、删除问题与小素加数。区间证书逐个覆盖指定范围内的偶数。二元哥德巴赫猜想仍未解决。

### [素数对上的平行四边形方程](../paper/prime-parallelogram/README.zh.md)

两素数互异时恰有两个乘性解。规定 $f(0)=0$ 后，任意一道对角方程就能排除另一个解，只留下平方函数。正文另有稀疏选取方程的判据和适用于几乎所有偶数的不交路径定理。[定理 4](../paper/prime-parallelogram/paper.pdf#page=13) 给出互异奇素数对的完整分类，只补 $(3,2)$ 一条就能恢复原来的两解。[附录 A](../paper/prime-parallelogram/paper.pdf#page=17) 给出另一种筛法，乘性分类已完整通过 Lean 核验。

[PDF](../paper/prime-parallelogram/paper.pdf) (20 页) · [源码](../paper/prime-parallelogram/paper.tex) · [Lean](../paper/prime-parallelogram/lean/) · [复核](../paper/prime-parallelogram/check.py) · [版本](../VERSIONS.md#prime-parallelogram)

### [实零点与算术级数中的粗糙哥德巴赫表示](../paper/rough-responses/README.zh.md)

计数 $n=p+x$，其中 $p$ 为素数，$x$ 是 $k$ 个均大于 $n^{1/u}$ 的素数之积。对每个偶模数 $D=X^{o(1)}$ 的任一偶余类，[定理 1](../paper/rough-responses/paper.pdf#page=3) 证明相对均方公式，保留可能存在的例外实零点的局部贡献。[定理 4](../paper/rough-responses/paper.pdf#page=21) 分别刻画合数层上界或下界等价于哪些实无零区间。这些无零区间本身仍未解决。

[PDF](../paper/rough-responses/paper.pdf) (30 页) · [源码](../paper/rough-responses/paper.tex) · [Lean 与复核](../paper/rough-responses/checks/) · [版本](../VERSIONS.md#rough-responses)

### [稠密素数子集中的哥德巴赫表示数与对数尺度的例外集](../paper/rough-subsets/README.zh.md)

[定理 1](../paper/rough-subsets/paper.pdf#page=2)确定了一组素数使遗漏偶数少于任意固定 $X/\log^a X$ 的密度门槛 $1-\alpha/2$。模数取截至 $(\log\log X)^\alpha$ 的素数之积，$0<\alpha<1$，在每个既约剩余类内对终点为 $[X,2X]$ 中任一点的前缀检查密度。[恰在门槛上时](../paper/rough-subsets/paper.pdf#page=31)，同一固定集合可以无穷多次漏掉超过 $X/\log X$ 个目标，$a<1$ 时仍有上界。[定理 4](../paper/rough-subsets/paper.pdf#page=6)用同一对素数同时处理整段低位交换。

[PDF](../paper/rough-subsets/paper.pdf) (54 页) · [源码](../paper/rough-subsets/paper.tex) · [Lean 与复核](../paper/rough-subsets/checks/) · [版本](../VERSIONS.md#rough-subsets)

### [同时指定哥德巴赫分拆中全部素数间的勒让德符号](../paper/prime-patterns/README.zh.md)

对几乎所有大小为 $X$ 的偶数，[定理 1](../paper/prime-patterns/paper.pdf#page=2)给出 $s\le c\log X$ 组分拆的计数，要求全部素数互异并指定所有 $\binom{2s}2$ 个勒让德符号。[定理 10](../paper/prime-patterns/paper.pdf#page=49)在分拆数门槛下计算两侧符号均指定的单色等差三元组。允许第二个加数是两个素数之积时，[定理 12](../paper/prime-patterns/paper.pdf#page=61)的相邻符号版本对每个充分大的偶数成立。

[PDF](../paper/prime-patterns/paper.pdf) (74 页) · [源码](../paper/prime-patterns/paper.tex) · [Lean 与复核](../paper/prime-patterns/checks/) · [版本](../VERSIONS.md#prime-patterns)

### [哥德巴赫分拆中的素数中点与同时 Sidon 选取](../paper/prime-midpoints/README.zh.md)

[定理 1](../paper/prime-midpoints/paper.pdf#page=2)在一个固定例外集之外选取素数 $p_n+q_n=2n$。当 $n,n+6$ 均保留时，两列的中点都是素数。每个短窗内的端点合成 Sidon 集，且两项和避开被跳过的目标。[定理 2](../paper/prime-midpoints/paper.pdf#page=4)允许分支。[定理 5](../paper/prime-midpoints/paper.pdf#page=28)保留所有充分大的行，只在例外行允许第二列取两个不同素数之积。

[PDF](../paper/prime-midpoints/paper.pdf) (51 页) · [源码](../paper/prime-midpoints/paper.tex) · [Lean 与复核](../paper/prime-midpoints/checks/) · [版本](../VERSIONS.md#prime-midpoints)

### [哥德巴赫分拆的同余位数与移动短区间内的粗糙陈氏分拆](../paper/prime-digits/README.zh.md)

[定理 1](../paper/prime-digits/paper.pdf#page=2)对所有充分大的行号同时选取分拆，二进制或三进制下行号的末 $76j$ 位能确定两个加数各自的末 $j$ 位。第一项始终为素数，第二项在少量例外行允许取粗糙半素数。[定理 3–6](../paper/prime-digits/paper.pdf#page=4)估计指定同余类和移动短区间中的陈氏分拆数。[定理 10](../paper/prime-digits/paper.pdf#page=58)允许任选第一项固定正比例的二进位并赋值，在同一小例外集外给出两项均素的统一渐近式。[推论 11](../paper/prime-digits/paper.pdf#page=59)允许根据已读结果选择下一次读哪个加数的哪一位。

[PDF](../paper/prime-digits/paper.pdf) (95 页) · [源码](../paper/prime-digits/paper.tex) · [Lean 与复核](../paper/prime-digits/checks/) · [版本](../VERSIONS.md#prime-digits)

### [两端含全部等长二进制字串的哥德巴赫分拆](../paper/binary-words/README.zh.md)

设 $X=2^k$，偶数 $N\in[X,2X)$，在 $X/4\le p<X/2$ 内均匀选素数分拆 $p+q=N$。若 $k/2^h-\log(2^h)\to t$，[定理 1](../paper/binary-words/paper.pdf#page=2)证明对几乎所有目标，两端低 $k$ 位中缺失的 $h$ 位字串数联合趋于两个独立、均值为 $e^{-t}$ 的泊松变量。[定理 2、3](../paper/binary-words/paper.pdf#page=2)给出较长字串的存在界。[第 15 节](../paper/binary-words/Finite.tex)在 $2^{20}$ 至 $2^{28}-2$ 逐个偶数证明两端均为素数且各含全部八种三位字串。

[PDF](../paper/binary-words/paper.pdf) (39 页) · [源码](../paper/binary-words/paper.tex) · [Lean 与复核](../paper/binary-words/checks/) · [版本](../VERSIONS.md#binary-words)

### [稀疏平移上的哥德巴赫渐近公式与幂次中位数的最优界](../paper/power-shifts/README.zh.md)

[定理 1](../paper/power-shifts/paper.pdf#page=2) 在一个抽样矩条件下给出含完整奇异级数的渐近公式，误差平均可省任意对数幂。对任意大基点 $n$，可取 $2(n+\lfloor j^\theta\rfloor)$，其中 $\theta>0$ 固定，$n^{8/33+\varepsilon}\le J^\theta\le n$。[定理 4](../paper/power-shifts/paper.pdf#page=6) 确定舍去少量基点后整数幂平移中位数与基点表示数之间的最优上界因子。平方时取六位小数为 2.146844。

[PDF](../paper/power-shifts/paper.pdf) (35 页) · [源码](../paper/power-shifts/paper.tex) · [Lean 与复核](../paper/power-shifts/checks/) · [版本](../VERSIONS.md#power-shifts)

### [模数可达三分之二次幂范围的哥德巴赫均方公式](../paper/prime-grids/README.zh.md)

若 $B\le X^{2/3-\varepsilon}$ 且其不同素因子之积至多为 $\log X$ 的某个固定幂，[定理 1](../paper/prime-grids/paper.pdf#page=3) 对每个这样的模数给出在偶数目标和相容余类上平均的加权均方公式。[定理 6](../paper/prime-grids/paper.pdf#page=27) 放宽素因子条件并保留可能的实零点修正。[定理 8](../paper/prime-grids/paper.pdf#page=31) 同时估计高低位标号的度数，允许少量例外目标。

[PDF](../paper/prime-grids/paper.pdf) (40 页) · [源码](../paper/prime-grids/paper.tex) · [Lean 与复核](../paper/prime-grids/checks/) · [版本](../VERSIONS.md#prime-grids)

### [稀疏加法基中共用素数加数的唯一表示](../paper/prime-bases/README.zh.md)

[定理 1](../paper/prime-bases/paper.pdf#page=2) 从奇素数与两个奇素数之积中取出计数函数为 $\asymp\sqrt{X\log X}$ 的集合。在每个充分大的二进区间内，一个素数同时与所有不超过 $\eta N/\log^2 N$ 的保留元素形成只有一种表示的和。[定理 2](../paper/prime-bases/paper.pdf#page=3) 还可精确指定每档唯一表示的数量。纯素数版本另需假设。

[PDF](../paper/prime-bases/paper.pdf) (47 页) · [源码](../paper/prime-bases/paper.tex) · [Lean 与复核](../paper/prime-bases/checks/) · [版本](../VERSIONS.md#prime-bases)

### [哥德巴赫行的低秩近似](../paper/prime-rows/README.zh.md)

把连续 $H$ 个目标对应的行 $r_n(x)=1_Q(n-x)$ 投影到同一个 $d$ 维子空间。若两组加数都是素数且窗口中配对足够多，则 $1\le d\le H$ 时，最多能保留的平方范数占比与 $\log(2d)/\log(2H)$ 同阶。[定理 6](../paper/prime-rows/paper.pdf#page=10) 也处理任意步长。[定理 13](../paper/prime-rows/paper.pdf#page=28) 给出整数列和素数列两类区间通用下界的最优常数项。[定理 15](../paper/prime-rows/paper.pdf#page=39) 用真实素数差矩阵实现这两种谱。

[PDF](../paper/prime-rows/paper.pdf) (45 页) · [源码](../paper/prime-rows/paper.tex) · [Lean](../paper/prime-rows/lean/) · [复核](../paper/prime-rows/checks/) · [版本](../VERSIONS.md#prime-rows)

### [哥德巴赫分拆中素数加数的名次间隔](../paper/prime-ranks/README.zh.md)

把 $n$ 以下的奇素数升序排列，在 $n-p$ 也是素数的位置 $p$ 作标记。取 $N$ 之后连续 $H$ 个偶数，其中 $N^{8/33+\varepsilon}\le H\le N/8$。若允许 $o(H)$ 个例外，[定理 6](../paper/prime-ranks/paper.pdf#page=17) 给出保留比例 $1-o(1)$ 的标记且名次间隔大于 $d$ 的充要条件 $d=o(\log N)$。[定理 1 至 3](../paper/prime-ranks/paper.pdf#page=2) 在较小间隔下缩小例外集，并同时估计各尺度内含较多标记的块数。

[PDF](../paper/prime-ranks/paper.pdf)（20 页）· [排版源码](../paper/prime-ranks/paper.tex) · [Lean 与复核](../paper/prime-ranks/checks/) · [版本](../VERSIONS.md#prime-ranks)

### [三个平移的二次交叠上界](../paper/three-translates/README.zh.md)

[定理 1](../paper/three-translates/paper.pdf#page=1)按权重 $1/3,1/6,1/2$ 混合三个平移。序列非负、上界为一、总质量至少为 $75T/4$ 时，在 $[0,T]$ 选平移能使二次上界节省 $T/2$，两个平移有时做不到。[定理 5](../paper/three-translates/paper.pdf#page=5)给出区间密度限制下选取多个平移的最优渐近费用。[推论 6](../paper/three-translates/paper.pdf#page=6)以两条区间上界为前提，在质量不超过 $2.733578Y$ 时保证归一化费用至多 10，已由 Lean 核验。用于粗合数时，引用的筛法输入依赖狄利克雷广义黎曼猜想，实际质量界仍待证。

[PDF](../paper/three-translates/paper.pdf) (8 页) · [源码](../paper/three-translates/paper.tex) · [Lean 与复核](../paper/three-translates/checks/) · [版本](../VERSIONS.md#three-translates)

### [对数多个素数平移的遗漏下界](../paper/prime-translates/README.zh.md)

限定一个加数只能选自不超过 $X$ 的 $K\log X$ 个指定奇素数，区间 $(2X,3X]$ 中会遗漏正比例的偶数。本文改进双指数下界，另求出随机选取时平均遗漏比例的最优极限。[定理 4](../paper/prime-translates/paper.pdf#page=15) 给出正密度候选池的取等判据。[定理 5](../paper/prime-translates/paper.pdf#page=23) 给出 Lean 已验证的下尾估计。

[PDF](../paper/prime-translates/paper.pdf) (27 页) · [源码](../paper/prime-translates/paper.tex) · [变分证明](../paper/prime-translates/lean/) · [抽样证明](../paper/prime-translates/sample/) · [复核](../paper/prime-translates/FiniteBound.py) · [版本](../VERSIONS.md#prime-translates)

### [平移哥德巴赫表示中的共同素数加数](../paper/common-summands/README.zh.md)

设 $n$ 是充分大的偶数，$n^{8/33+\varepsilon}\le H\le n/8$。除 $O_A(H/\log^A n)$ 个平移量外，平移目标 $n+2h$ 同时满足[定理 6](../paper/common-summands/paper.pdf#page=28)的中央素数计数与粗合数相关代价界。[定理 5](../paper/common-summands/paper.pdf#page=20) 给出粗糙加数的分布。[推论 5](../paper/common-summands/paper.pdf#page=32) 将两项估计用于共同素数加数。去掉代价要求，[定理 3](../paper/common-summands/paper.pdf#page=11) 允许 $H\ge n^{1/15+\varepsilon}$。[定理 8、9](../paper/common-summands/paper.pdf#page=34) 同时处理所有筛限并给出 Dickman 权的有符号公式。[定理 10](../paper/common-summands/paper.pdf#page=47) 在 $kY(m)/(m\log^2m)\to\infty$ 时给出恰取 $k$ 个平移的二阶最小代价。定理 1、2 保留两项假设及第二版对狄利克雷广义黎曼猜想的说明。

[PDF](../paper/common-summands/paper.pdf) (60 页) · [源码](../paper/common-summands/paper.tex) · [Lean](../paper/common-summands/lean/) · [复核](../paper/common-summands/lean/verify.py) · [短窗](../paper/common-summands/Profile.tex) · [权重](../paper/common-summands/Weights.tex) · [短窗核查](../paper/common-summands/profile/) · [最小代价](../paper/common-summands/Optimal.tex) · [离散证明](../paper/common-summands/optimal/) · [版本](../VERSIONS.md#common-summands)

### [二进制部分平移与哥德巴赫表示的相关估计](../paper/xor-pairs/README.zh.md)

设 $N=2^b$，固定 $K>1$。对每个偶数 $4N\le n\le N^K$ 和任意指定的非零异或掩码，[定理 6](../paper/xor-pairs/paper.pdf#page=10) 证明至多有 $O_K(N(\log b)^{12}/b^4)$ 个 $x<N$ 在异或前后都给出 $n$ 的素数对表示。[定理 1](../paper/xor-pairs/paper.pdf#page=2) 刻画两个点同时作部分平移时的距离。在固定比例的区间内，几乎所有偶数对应的有序对图直径都是三。

[PDF](../paper/xor-pairs/paper.pdf) (18 页) · [源码](../paper/xor-pairs/paper.tex) · [数字筛](../paper/xor-pairs/Digital.tex) · [Lean](../paper/xor-pairs/lean/) · [复核](../paper/xor-pairs/checks/) · [版本](../VERSIONS.md#xor-pairs)

### [素数的固定稀疏分组与同时哥德巴赫表示](../paper/thin-primes/README.zh.md)

一个固定稀疏分组适用于重叠区间，允许例外偶数。Lean 验证迁移与计数，适用于几乎全部目标的解析估计见纸笔证明。

[PDF](../paper/thin-primes/paper.pdf) (6 页) · [源码](../paper/thin-primes/paper.tex) · [Lean](../paper/thin-primes/lean/) · [复核](../paper/thin-primes/checks/) · [版本](../VERSIONS.md#thin-primes)

### [为十亿附近的 25,000 个指定偶数分配互不重复的素数对](../paper/prime-interval/README.zh.md)

Lean 对 33,554,432 个指定偶数逐个验证至少 100,000 个有序分拆。从中选取任意至多 25,000 项，可分配互不重复的素数对，目标允许重复。

[PDF](../paper/prime-interval/paper.pdf) (4 页) · [源码](../paper/prime-interval/paper.tex) · [Lean](../paper/prime-interval/lean/) · [复核](../paper/prime-interval/checks/) · [版本](../VERSIONS.md#prime-interval)

### [多个素数配对图的 Sidon 集删除问题](../paper/sidon-erasures/README.zh.md)

先剔除少量例外偶数，再对多个目标统一给出删除全部素数配对所需的 Sidon 集数下界。正文也处理只删除部分配对的情形。

[PDF](../paper/sidon-erasures/paper.pdf) (8 页) · [源码](../paper/sidon-erasures/paper.tex) · [Lean](../paper/sidon-erasures/lean/) · [复核](../paper/sidon-erasures/checks/) · [版本](../VERSIONS.md#sidon-erasures)

### [用一个固定的 Sidon 素数集寻找小素加数](../paper/sidon-banks/README.zh.md)

固定的 Sidon 小素数集同时控制加数高度与分拆数量，允许例外。解析估计依赖 Dirichlet 广义黎曼猜想。Lean 验证迁移步骤。

[PDF](../paper/sidon-banks/paper.pdf) (8 页) · [源码](../paper/sidon-banks/paper.tex) · [Lean](../paper/sidon-banks/lean/) · [复核](../paper/sidon-banks/checks/) · [版本](../VERSIONS.md#sidon-banks)

[回到分类](../README.md#chinese) · [All topics](../README.md#papers)
