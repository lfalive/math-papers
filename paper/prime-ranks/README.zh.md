# 哥德巴赫分拆中素数加数的名次间隔

lfalive · 研究预印本 · 2027 年 1 月 1 日成稿并首次公开为预印本

[预印本](https://github.com/lfalive/math-papers/blob/d3be34d31b9d4e7d2edf12af68c6e1ef42c34586/paper/prime-ranks/paper.pdf) · [排版源码](paper.tex) · [English](README.md) · [形式化与复核](checks/README.md) · [版本记录](../../VERSIONS.md#prime-ranks)

把小于偶数 $n$ 的奇素数从小到大排成一列。若 $n-p$ 也是素数，就在 $p$ 处作标记。两个标记相差四个名次，指在表上相隔四步。

例如 $n=30$，从 $7$ 到 $23$ 连续六个位置都有标记。对几乎所有充分大的目标，标记的分布很不一样。有 $1-o(1)$ 比例的标记两侧都没有相邻标记。

## 两种例外集

取充分大的偶数 $N$，令 $L=\log N$，$N^{8/33+\varepsilon}\le H\le N/8$。在 $1\le h\le H$ 中考察 $n=N+2h$。先给定所需间隔 $d=d(N)$，再选目标。

* [定理 6](paper.pdf#page=17) 允许 $o(H)$ 个例外。希望保留比例 $1-o(1)$ 的标记，每个在原表中都孤立，任意两个的名次差大于 $d$，并且保留 $p$ 时也保留 $n-p$。**充要条件是 $d=o(L)$**。
* [定理 1](paper.pdf#page=2) 对每个固定 $A>0$ 只允许 $O_A(H/L^A)$ 个例外。只要 $d=o(L/((\log L)^2\log\log L))$，上述结论依旧成立。设整张表长 $M$，$\sigma_n$ 为哥德巴赫奇异级数。对任意固定 $D>0$，每个长度 $b\ge M/L^D$ 的名次区间都保留 $(1+o(1))\sigma_n b/L$ 个标记。
* 在较强的例外集要求下，考虑[含许多小素因子的目标](paper.pdf#page=18)，可得必要上界 $d\le(e^{-\gamma}+o(1))L/\log\log L$。这里 $\gamma$ 是欧拉常数。必要条件与充分条件之间仍有差距。

## 较短的名次块

用宽 $b$ 的区间分块，两端不完整的块不计。[定理 2、3](paper.pdf#page=3) 估计至少含 $\sigma_n b/(4L)$ 个保留标记的完整块数。只要存在完整块，结论对所有宽度和起点偏移同时有效。例外数为 $O_A(H/L^A)$ 时，满足条件的块数至少为

$$
\gg_A \frac{\sigma_n M}{(b+\lceil L\rceil)\log L\log\log L}.
$$

若允许 $\tau H$ 个例外，其中 $0<\tau<1$ 固定，则下界为 $\gg \tau\sigma_n^2 M/(b+\lceil L\rceil)$。这仍允许存在空块。

[定理 4](paper.pdf#page=4) 处理事先指定的任意稀疏图，在任意幂长区间内给出标记诱导子图的匹配上界。针对名次间隔，还可先按小素数固定余类，再对不同边之间的算术因子取平均，分区控制删去的标记数。

## 证明范围

[Lean 核验](checks/)含有理数形式的有限筛上界、匹配计数、名次与反射推论及分块不等式，共 20 模块、84 项公理报告。渐近式为纸笔证明，用到《平移哥德巴赫问题中的共同素数加数》第五版[短窗剖面定理](https://github.com/lfalive/math-papers/blob/4753d0939246799bbc7def433f12b34e48846379/paper/common-summands/Profile.tex)中无条件的素数情形。

逐目标和逐短块的保证仍未解决。预印本尚未经同行评审。
