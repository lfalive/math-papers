<a id="english"></a>

# Integer sets and sequences

[All topics](../README.md#papers) · [中文导读](#chinese) · [PDF history](../VERSIONS.md#topic-sets) · [Checks](../README.md#checks)

The [Freiman paper](../paper/freiman-lists/) brings together three studies of one labelling problem. Its Sidon subset bound doubles the constant in [Bailleul and Riblet, Theorem 2.2](https://arxiv.org/pdf/2605.03181v1#page=3). The [A-sequence construction](../paper/a-sequence/) answers the threshold question on page 755 of [Yang’s 2009 paper](http://jmre.ijournals.cn/en/ch/reader/view_abstract.aspx?file_no=20090423&flag=1). See the [comparison and literature notes](../paper/a-sequence/checks/literature.md).

### [Freiman homomorphisms with prescribed lists](../paper/freiman-lists/README.md)

Every $n$-element integer set contains a Sidon subset of size at least $(2/(3\sqrt 3)+o(1))\sqrt n$. A single map covers every residue on each of $k$ overlapping lists of size $k\exp(O(\sqrt{\log k}))$, even with prescribed offsets.

[PDF](../paper/freiman-lists/paper.pdf) (24 pages) · [LaTeX](../paper/freiman-lists/paper.tex) · [Lean](../paper/freiman-lists/lean/) · [Checks](../paper/freiman-lists/checks/) · [Versions](../VERSIONS.md#freiman-lists)

The [Sidon subset paper](../paper/sidon-subsets/) and [cyclic image paper](../paper/cyclic-representatives/) retain their own PDFs, sources and checks. The [numbering guide](../paper/freiman-lists/README.md#crosswalk) links all three separate editions to the combined revision.

### [An A-sequence with reciprocal sum exceeding 2.0661062616](../paper/a-sequence/README.md)

An infinite construction exceeds $2.0661062616$. A shorter witness crosses Yang’s threshold of $2.0660$ at term 326. Lean verifies both bounds. The supremum remains undetermined.

[PDF](../paper/a-sequence/paper.pdf) (4 pages) · [LaTeX](../paper/a-sequence/paper.tex) · [Lean](../paper/a-sequence/lean/) · [Checks](../paper/a-sequence/checks/) · [Versions](../VERSIONS.md#a-sequence)

### [Oscillations in Kimberling’s complementary sequences A299634, A299635 and A299636](../paper/mex-triple/README.md)

We prove Kimberling’s three conjectures that $a_n-11n/3$, $b_n-11n/6$ and $c_n-11n/2$ are unbounded in both directions. Each sufficiently large interval $[M/10,M]$ contains blocks of both signs of length at least $M^{0.999997}$, with all three deviations taking the same sign on each block. The upper and lower exponents for their magnitude differ by less than $0.000003$. The proof uses an integer certificate for a finite Mellin integral. Infinitely many exact zeros remain unproved.

[PDF](../paper/mex-triple/paper.pdf) (9 pages) · [LaTeX](../paper/mex-triple/paper.tex) · [Lean](../paper/mex-triple/lean/) · [Checks](../paper/mex-triple/checks/) · [Versions](../VERSIONS.md#mex-triple)

### [Periodic orbits and optimal reach in the high-altitude game for Recamán’s sequence](../paper/recaman-sky/README.md)

Positive speed in [Chardine’s game](https://arxiv.org/abs/2612.03291v1) is equivalent to a periodic forced walk of positive drift. If it occurs, the maximum reachable height satisfies $R(n+p)=R(n)+h$ for all sufficiently large $n$. The existence of positive speed remains open.

[PDF](../paper/recaman-sky/paper.pdf) (7 pages) · [LaTeX](../paper/recaman-sky/paper.tex) · [Lean](../paper/recaman-sky/lean/) · [Checks](../paper/recaman-sky/checks/) · [Versions](../VERSIONS.md#recaman-sky)

### [Choosing pairs with distinct subset sums in both coordinates](../paper/twin-selections/README.md)

With both coordinates injective within each row of nonnegative pairs, $32s^5 2^s+1$ choices per row suffice. The exponential base is optimal. Disjoint prime-pair lists allow a smaller polynomial factor.

[PDF](../paper/twin-selections/paper.pdf) (11 pages) · [LaTeX](../paper/twin-selections/paper.tex) · [Lean](../paper/twin-selections/lean/) · [Checks](../paper/twin-selections/checks/) · [Versions](../VERSIONS.md#twin-selections)

### [Return times for a walk with jumps given by visit counts](../paper/visit-walk/README.md)

For [OEIS A399658](https://oeis.org/A399658), the $n$th return to zero takes $a(n)\sim n^2$ jumps. A binary digit bound gives $0\le n(n+1)-a(n)\le n\lceil\log_2 n\rceil$. The conjectured linear error remains open.

[PDF](../paper/visit-walk/paper.pdf) (4 pages) · [LaTeX](../paper/visit-walk/paper.tex) · [Lean](../paper/visit-walk/lean/) · [Checks](../paper/visit-walk/checks/) · [Versions](../VERSIONS.md#visit-walk)

### [Prime frequencies in Conway’s subprime Fibonacci sequences](../paper/subprime-runs/README.md)

On a positive orbit without an eventual period, the lower density of primes among odd sums is at least $0.316180751$. Runs with two prime sums give a further correction. The existence of such an orbit remains open.

[PDF](../paper/subprime-runs/paper.pdf) (6 pages) · [LaTeX](../paper/subprime-runs/paper.tex) · [Lean](../paper/subprime-runs/lean/) · [Checks](../paper/subprime-runs/checks/) · [Versions](../VERSIONS.md#subprime-runs)

---

<a id="chinese"></a>

## 整数集与序列

[全部分类](../README.md#chinese) · [English](#english) · [本类版本](../VERSIONS.md#topic-sets) · [复核方法](../README.md#checks)

[Freiman 同态整合稿](../paper/freiman-lists/README.zh.md)统一讨论三种标号要求，其中 Sidon 子集下界将 [Bailleul 和 Riblet 定理 2.2](https://arxiv.org/pdf/2605.03181v1#page=3) 的常数提高一倍。[A 序列构造](../paper/a-sequence/README.zh.md)回答了[杨仕椿 2009 年论文](http://jmre.ijournals.cn/en/ch/reader/view_abstract.aspx?file_no=20090423&flag=1)第 755 页的数值问题，具体对比见[文献核查](../paper/a-sequence/checks/literature.md)。

### [带指定候选集的 Freiman 同态](../paper/freiman-lists/README.zh.md)

任意 $n$ 个不同整数中都有大小至少为 $(2/(3\sqrt 3)+o(1))\sqrt n$ 的 Sidon 子集。每表有 $k\exp(O(\sqrt{\log k}))$ 项时，同一映射可在 $k$ 张重叠表中分别覆盖所有余数，允许预设偏移。

[PDF](../paper/freiman-lists/paper.pdf) (24 页) · [源码](../paper/freiman-lists/paper.tex) · [Lean](../paper/freiman-lists/lean/) · [复核](../paper/freiman-lists/checks/) · [版本](../VERSIONS.md#freiman-lists)

[Sidon 子集](../paper/sidon-subsets/README.zh.md)与[循环群满射](../paper/cyclic-representatives/README.zh.md)仍保留各自的论文、源码和核验文件。三份独立稿与整合修订稿之间的关系见[编号对照](../paper/freiman-lists/README.zh.md#crosswalk)。

### [一个倒数和超过 2.0661062616 的 A 序列](../paper/a-sequence/README.zh.md)

无限构造的倒数和超过 $2.0661062616$，短构造在第 326 项超过杨仕椿提出的 $2.0660$。这两个下界均已用 Lean 验证，精确上确界仍未知。

[PDF](../paper/a-sequence/paper.pdf) (4 页) · [源码](../paper/a-sequence/paper.tex) · [Lean](../paper/a-sequence/lean/) · [复核](../paper/a-sequence/checks/) · [版本](../VERSIONS.md#a-sequence)

### [Kimberling 互补数列 A299634、A299635 与 A299636 的同步振荡](../paper/mex-triple/README.zh.md)

证明 Kimberling 的三条双向无界猜想。偏差 $a_n-11n/3$、$b_n-11n/6$、$c_n-11n/2$ 在每个充分大的区间 $[M/10,M]$ 内都有同正和同负的连续段，两段长度至少 $M^{0.999997}$。振幅增长指数的上下界之差小于 $0.000003$。证明使用有限 Mellin 积分的整数证书。是否有无穷多个精确零点仍未解决。

[PDF](../paper/mex-triple/paper.pdf) (9 页) · [源码](../paper/mex-triple/paper.tex) · [Lean](../paper/mex-triple/lean/) · [复核](../paper/mex-triple/checks/) · [版本](../VERSIONS.md#mex-triple)

### [Recamán 序列高空游戏的周期轨道与最优可达高度](../paper/recaman-sky/README.zh.md)

[Chardine 的高空游戏](https://arxiv.org/abs/2612.03291v1)具有正速度，当且仅当存在正漂移的强制周期游走。此时最优可达高度最终满足 $R(n+p)=R(n)+h$。是否有正速度仍未解决。

[PDF](../paper/recaman-sky/paper.pdf) (7 页) · [源码](../paper/recaman-sky/paper.tex) · [Lean](../paper/recaman-sky/lean/) · [复核](../paper/recaman-sky/checks/) · [版本](../VERSIONS.md#recaman-sky)

### [从每行选一对数，让两列分别具有互异子集和](../paper/twin-selections/README.zh.md)

非负整数对的两个坐标在各行内分别单射时，每行有 $32s^5 2^s+1$ 个选择即足够，指数底数最优。互不相交的素数对表可改进多项式因子。

[PDF](../paper/twin-selections/paper.pdf) (11 页) · [源码](../paper/twin-selections/paper.tex) · [Lean](../paper/twin-selections/lean/) · [复核](../paper/twin-selections/checks/) · [版本](../VERSIONS.md#twin-selections)

### [按访问次数跳跃的整数游走何时回到零](../paper/visit-walk/README.zh.md)

[OEIS A399658](https://oeis.org/A399658) 第 $n$ 次回零时的步数满足 $a(n)\sim n^2$。二进制计数给出 $0\le n(n+1)-a(n)\le n\lceil\log_2 n\rceil$。线性误差猜想仍未解决。

[PDF](../paper/visit-walk/paper.pdf) (4 页) · [源码](../paper/visit-walk/paper.tex) · [Lean](../paper/visit-walk/lean/) · [复核](../paper/visit-walk/checks/) · [版本](../VERSIONS.md#visit-walk)

### [康威次素斐波那契序列中的素数频率](../paper/subprime-runs/README.zh.md)

若正整数轨道不进入周期，奇数和中素数比例的下极限至少为 $0.316180751$。两次奇和均为素数的段还会提高下界。这类轨道是否存在仍未知。

[PDF](../paper/subprime-runs/paper.pdf) (6 页) · [源码](../paper/subprime-runs/paper.tex) · [Lean](../paper/subprime-runs/lean/) · [复核](../paper/subprime-runs/checks/) · [版本](../VERSIONS.md#subprime-runs)

[回到分类](../README.md#chinese) · [All topics](../README.md#papers)
