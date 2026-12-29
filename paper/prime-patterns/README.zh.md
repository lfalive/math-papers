# 同时指定哥德巴赫分拆中全部素数间的勒让德符号

lfalive · [首版 PDF](https://github.com/lfalive/math-papers/blob/6ac9886340bef64d93cdabd07a4f310083e8d1cd/paper/prime-patterns/paper.pdf) · [English](README.md) · [正文源码](paper.tex) · [引用](CITATION.cff) · [版本记录](../../VERSIONS.md#prime-patterns)

初稿、首次公开及首次标为预印本均在 2026 年 12 月 30 日（UTC+08）。本文未经同行评审。

## 一个偶数能实现多少种符号排列？

给定同一偶数的两组分拆 $p+q=y+z$，四个素数两两配对共有六对。每对任选一个方向，指定在该方向上是二次剩余还是二次非剩余。以 $n=240240$ 为例，限制 $5000<p\le10000$ 且 $p\equiv1\bmod4$ 后仅有 127 组分拆，仍能得到[全部 64 种排列](paper.pdf#page=72)。

[定理 1](paper.pdf#page=2)同时处理最多 $s=c\log X$ 组分拆，全部素数互异。预先给至多 $(\log X)^K$ 组偶偏移 $a$ 与尺度 $Y$，满足 $|a|\le X^\beta$、$X^\alpha\le Y\le X^\beta$，其中 $1/15<\alpha\le\beta<1$ 固定。每个位置从相应的表中取一对素数

$$
p+q=n+a,\qquad Y/2<p\le Y,\qquad p\equiv1\bmod4.
$$

对任意固定 $A>0$，在 $[X,2X]$ 中除 $O_A(X/\log^A X)$ 个偶数 $n$ 外，每一组指定符号的有序选法数为

$$
(1+O(X^{-\eta}))\,2^{-\binom{2s}{2}}\prod_{i=1}^s P_i .
$$

$P_i$ 是第 $i$ 张表的分拆数。同一例外集对所有选表顺序、重复次数和符号排列有效。若 $\alpha>1/6$，每张表的基数都有误差节省任意对数幂的显式主项。若只指定部分符号且每组涉及的比较不超过充分小的对数倍数，则同一目标可以[用到几乎全部分拆](paper.pdf#page=33)。

## 等差分拆与几乎素数

* [定理 9 和定理 10](paper.pdf#page=35)从分拆数门槛出发，逐行研究小端模八余一的分拆表。任意固定种数的着色下，除少量起点外，每个起点对两种符号都有许多单色三项等差分拆。若 $n\equiv2\bmod8$，还可独立指定大端符号。记 $\rho=\mathfrak S(n)/\log^2 X$，则[每种符号对应的公差数](paper.pdf#page=49)至少是 $Y\rho^2$ 的正常数倍。若要求几条数列的公差是同一步长的有界倍数，另有较小的计数下界。
* [定理 11](paper.pdf#page=58)允许同时选择固定数量的配置。在任意两组配置间，所有分拆组合都能满足同一套指定的四个比较符号。
* [定理 12](paper.pdf#page=61)对每个充分大的偶数 $N$ 成立。允许 $N=p+q$ 中的 $q$ 是素数或两个不同素数之积。两侧各指定一个相邻项间的雅可比符号，都有 $\asymp N^2(\mathfrak S(N)/\log^2 N)^3$ 个满足条件的单色等差三元组，且六个端点两两互素。[推论 13](paper.pdf#page=66)还可同时指定多项式数量的三元组，控制起点之间对数度数的比较图。[短区间应用](paper.pdf#page=69)另以一篇外部预印本的估计为输入。

最后两项允许合数加数。二元哥德巴赫猜想仍未解决。

## 复核范围

[十个 Lean 模块](checks/)核验局部插入归纳、分块四次迹界、平移差分、附加互素条件的矩阵界、双计数、符号选择与三项数列的六个方向恒等式等有限步骤。空目录编译给出 33 项标准公理报告，十个模块均已逐一重放。解析估计与合并后的定理仍为纸笔证明。[Exact.py](checks/Exact.py)另用整数和分数核对字符乘积、局部平均及上面的有限例子。

从仓库根目录运行以下命令。使用 Python 3.10 或更高版本、Lean 4.36.0 和仓库锁定的 Mathlib。

~~~sh
python -B paper/prime-patterns/checks/Exact.py
lake env python -B paper/prime-patterns/checks/Replay.py --replay --kernel
cd paper/prime-patterns
tectonic paper.tex
~~~

作者使用 OpenAI Codex 辅助数学推导、写作、代码与验证。
