# 带指定候选集的 Freiman 同态

lfalive · [初版 2026-12-19](https://github.com/lfalive/math-papers/blob/980792e493855a0d0f5aff0fb2a5b0a3710306f8/paper/freiman-lists/paper.pdf) · [整合修订稿 2026-12-20](https://github.com/lfalive/math-papers/blob/bc2045b8911a7d44a4bd115373b2452c06c3df78/paper/freiman-lists/paper.pdf) · [版本记录](../../VERSIONS.md#freiman-lists)

[阅读论文](paper.pdf) · [LaTeX 源码](paper.tex) · [English](README.md) · [引用信息](CITATION.cff) · [原稿和编号对照](#crosswalk)

给整数统一标号，使任意两对整数之和相等时，对应的标号和也相等。这样能用上多少种标号？如果能自由分配标号，又能节省多少候选数？整合稿把 12 月 19 日的三篇独立论文放在同一套投影方法下，[文末](#crosswalk)保留原始版本和日期。

## 部分覆盖与全部覆盖

- **只需部分标号，第 S1–S4 节。** 任意 $n$ 个不同整数中都有大小至少为 $(2/(3\sqrt 3)+o(1))\sqrt n$ 的 Sidon 子集。引理 S2 只统计落在同一选定半区间内的冲突，将 [Bailleul 和 Riblet 定理 2.2](https://arxiv.org/pdf/2605.03181v1#page=3) 的下界常数提高一倍。用于前 $n$ 个素数时，无需素数分布猜想便能达到[他们另一篇论文中条件定理 3.3](https://arxiv.org/pdf/2612.29225v1#page=11) 的常数。
- **一张表覆盖所有标号，第 C1–C7 节。** 设 $F(k)$ 为保证可以从任意一张整数表中选出子集、双射到 $k$ 阶循环群并保持二项和等式的最小表长。下界为 $k(\log k-4\log\log k-O(1))$，当 $k\ge2$ 时，$2k(\log_2 k)^{\log_2 3}$ 项已经足够。定理 C5 另给出 $F(31)\le619$。
- **每张表都覆盖所有标号，第 1–8 节。** 同一映射适用于所有重叠的表，还能预先为每个候选数指定偏移量。

### 同时覆盖

给定 $k$ 个整数集合 $A_1,\ldots,A_k$，可以任意重叠。存在绝对常数 $B$，对所有充分大的 $k$，只要每个集合的大小至少为

$$
k\exp\!\left(B\sqrt{\log k}\right),
$$

就能在这些集合的并集中选出一部分整数，统一标上模 $k$ 的标签，并满足以下两点。

- 每个集合里都能找到全部 $k$ 个标签。
- 若已标记的四个整数满足 $x+y=u+v$，那么 $f(x)+f(y)\equiv f(u)+f(v)\pmod k$。

更一般地，可以事先为每个集合指定任意偏移函数 $b_i(x)$，要求 $f(x)-b_i(x)$ 在各自的集合中取遍全部模 $k$ 余数。

取偏移量为零时，可以从 $A_i$ 中选取标签为 $i$ 的代表元 $x_i$。它们两两不同，任一对和相等都能推出下标和模 $k$ 相等。

### 自由分配标号

允许在投影后自由分配标签时，只需一次投影和 Hall 婚配定理，**当 $k$ 充分大时，每个候选集有 $12.983 k^2$ 个整数便可选出 Sidon 代表元**。此时两对代表元之和相等，连同重复项计算，两对下标必然完全相同，顺序不限。对 $k\ge26$ 和任意满足 $2(p-1)>5k$ 的素数 $p$，以下数量已经足够。

$$
\left\lceil\frac{26kp}{5}\right\rceil
$$

例如 $k=31$ 时，取 $p=79$，每个集合有 12,735 个候选数便足够。通过同时估计总命中数的偏差与同标签内的有序异点对数，在可能出现 Hall 障碍的集合较多时，利用命中数是整数进一步改进上界。对固定的 $h\ge2$，若要求任意 $h$ 项和都唯一确定下标所成的多重集，所需的最小候选集大小为 $\Theta_h(k^h)$。下界来自所有候选集均为同一个整数区间的情形。

### 傅里叶分析在证明中的作用

证明使用多个随机仿射映射，把整数投影到圆周上。舍入误差足够小就能保持加法关系。难点在于保证每个标签在每个集合中都出现。我们展开各标签加权计数的高阶矩，按照傅里叶频率矩阵的有理秩分类，再利用高斯积分和傅里叶正交性，控制频率向量的坐标和集增长，从而给出例外频率的数目上界。另给每个辅助坐标赋予 Sidon 颜色，按颜色逐坐标平移标签。即使不同坐标对应的加数顺序不同，各坐标的平移量仍能分别抵消。命题 6 的傅里叶秩估计与候选集的具体内容无关。

<a id="crosswalk"></a>

## 原稿和编号对照

下面列出 **2026 年 12 月 19 日** 三篇独立稿在整合前的最后版本。各结论的时间以实际载有它的版本为准。**12 月 20 日** 的整合修订统一了论证、符号、文献和验证说明。

| 独立稿 PDF | 原文位置 | 整合稿位置 |
| --- | --- | --- |
| [用随机仿射映射从任意集合选出 Sidon 子集](https://github.com/lfalive/math-papers/blob/d8709e5d10bba61edadebd6b60642535fbdadcab/paper/sidon-subsets/paper.pdf) | 定理 1、引理 2、推论 3 | S1、S2、S3 |
| [把整数集的一个子集映满循环群](https://github.com/lfalive/math-papers/blob/bb29b4734b087d3ce7de4f097b85125ea69e6290/paper/cyclic-representatives/paper.pdf) | 定理 1、引理 2、定理 3、引理 4、定理 5 | C1、C2、C3、C4、C5 |
| [带指定候选集的 Freiman 同态](https://github.com/lfalive/math-papers/blob/4d0bb262cfec872b6d2ddbf4dab7b769f5c7fd28/paper/freiman-lists/paper.pdf) | 第 1–12 节、结论 1–9、公式 (1)–(20) | 保持原编号，包括命题 6 |

前两篇的主要节号和公式分别加 S、C 前缀，循环群原稿的附录改为 C7 节，验证说明集中到第 12 节。[Sidon 子集](../sidon-subsets/README.zh.md)和[循环群](../cyclic-representatives/README.zh.md)目录保留各自的独立论文、源码和核验程序。

[循环群初稿](https://github.com/lfalive/math-papers/blob/ff9bf6afeefe8990c182bd3839452551a085346a/paper/cyclic-representatives/paper.pdf)的下界首项常数是 $2/3$，修订时提高到一并加入 619 项的结论。[候选集初稿](https://github.com/lfalive/math-papers/blob/980792e493855a0d0f5aff0fb2a5b0a3710306f8/paper/freiman-lists/paper.pdf)的指数项为 $O(\log k/\log\log k)$，[第二版](https://github.com/lfalive/math-papers/blob/2fe12cae2de7860945b233055a0457963c2c3b09/paper/freiman-lists/paper.pdf)改进到 $O(\sqrt{\log k\log\log k})$，并给出自由标号常数 16。[第三版](https://github.com/lfalive/math-papers/blob/4d0bb262cfec872b6d2ddbf4dab7b769f5c7fd28/paper/freiman-lists/paper.pdf)已含现行偏移定理和改进的常数。[重叠窗口论文](../window-rulers/README.zh.md)引用的就是第三版命题 6。

## 验证范围

- [SidonSubsets.lean](../sidon-subsets/lean/SidonSubsets.lean) 已验证定理 S1 对每个辅助素数的有限不等式，以及引理 S2 的部分选取估计。
- [CyclicRepresentatives.lean](../cyclic-representatives/lean/CyclicRepresentatives.lean) 已验证引理 C2 和定理 C3 的有限判据。[CyclicFour.lean](../cyclic-representatives/lean/CyclicFour.lean) 已验证定理 C5。S1、C1 的渐近估计，S3 的有界重数推广以及 C4、C5 两节的编码论证见纸笔证明。

- [FreimanLists.lean](lean/FreimanLists.lean) 给出有理子空间内整数点的模剩余数量上界，并验证第 12 节的有限计数。若每个频率对应的偏差向量都落在固定的有限集合 $E$ 内，$0\in E$，且这些向量的有理张成空间至多为 $s$ 维，则可能的频率至多有 $|E|^s k^s$ 个。模数可以是任意正整数。
- 同一模块还证明整数候选集的 Sidon 有限上界，复用[任意集合中的 Sidon 子集](../sidon-subsets/)中的仿射矩恒等式和 Ruzsa 构造。
- [Check.lean](checks/Check.lean) 推出整数盒 $[-B,B]^t$ 情形的上界 $(2B+1)^{ts}k^s$，核对 Sidon 数值例子和所用公理。
- [Bound.lean](checks/Bound.lean) 证明定理 9 中更强的有限 Sidon 上界，并核对 12,735 的例子。
- [exact.py](checks/exact.py) 对 $k=3,4,6$，在 $8k$ 阶离散圆上逐项核对二阶矩和四阶矩的直接枚举与傅里叶展开。程序还检验了颜色傅里叶展开、跨坐标的配对次序、小型 Hall 匹配和 1,219 个单位子集的路径提升。和集增长、连续圆上的分析估计、$h>2$ 的情形及渐近结论见论文证明。

复现命令见[英文说明](README.md)。本文尚未经过同行评审。OpenAI Codex 协助了数学推导、形式化、检验和写作。本文不作历史优先权主张。
