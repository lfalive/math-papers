<a id="english"></a>

# Sidon selections and Golomb rulers

[All topics](../README.md#papers) · [中文导读](#chinese) · [PDF history](../VERSIONS.md#topic-rulers) · [Checks](../README.md#checks)

### Choosing a result for prescribed sums

Row $i$ contributes a pair $(x_i,t_i-x_i)$. A joint Sidon condition tests sums across the two columns as well as within them. For example, the rows $(1,9)$ and $(3,11)$ pass each column test, yet $1+11=3+9$.

| Setting | Where to start |
| --- | --- |
| One batch with arbitrary distinct sums | [Theorem 13, p. G1](../paper/sidon-pairs/paper.pdf#page=90) with no fixed pairs, [Corollary 14](../paper/sidon-pairs/paper.pdf#page=109) for up to $k^{7/11}$ compatible fixed pairs. For further bounds use [Theorem 10, p. 30](../paper/sidon-pairs/paper.pdf#page=30). For more than $k/(\log k)^2$ compatible fixed pairs use [Theorem 6, p. 18](../paper/sidon-pairs/paper.pdf#page=18). |
| One selection shared across overlapping windows | [Windows, Theorem 1, p. 1](../paper/window-rulers/paper.pdf#page=1) assumes distinct centres of diameter $O(k)$ in each window. With compatible fixed rows and strictly increasing centres use [Theorem 7, p. 19](../paper/window-rulers/paper.pdf#page=19). |
| Simultaneous prime decompositions in every 24 consecutive rows | [Windows, Theorem 9, p. 30](../paper/window-rulers/paper.pdf#page=30) gives a Lean certificate for all 229,376 even targets in $[65536,524288)$. |
| One batch with fixed pairs and structured free centres | [Windows, Theorem 8, p. 19](../paper/window-rulers/paper.pdf#page=19) allows arbitrary order when the free centres $U$ satisfy $\lvert U+U-U-U\rvert=O(k)$. |
| Only the two individual columns must remain rulers | For fixed rows in windows see [Windows, Theorem 6, p. 12](../paper/window-rulers/paper.pdf#page=12). For the exact cost of adding one row see [Two rulers, Theorem 1, p. 1](../paper/paired-rulers/paper.pdf#page=1). |

In the joint extension results, the prescribed endpoints must already be Sidon and no sum of two prescribed endpoints, including a double, may occupy a free target in the same test set. Each link uses the numbering of its own paper.

### [Simultaneous Sidon selections on overlapping intervals](../paper/window-rulers/README.md)

For sufficiently large $k$ and row sums $2i$, lists of size $k^2\exp(O(\sqrt{\log k}))$ suffice to make all $2k$ endpoints jointly Sidon on every window of $k$ consecutive rows. The exponent is sharp. The paper also treats more general centres and compatible prescribed rows. For actual prime pairs, [Sections 25–28](../paper/window-rulers/paper.pdf#page=30) give one sequence on 229,376 even targets. Lean verifies every 48-position window and all subsets of 24 consecutive rows. A separate [integer check](../paper/window-rulers/checks/Sliding/Exact.py) verifies 25 complete rows.

[PDF](../paper/window-rulers/paper.pdf) (35 pages) · [LaTeX](../paper/window-rulers/paper.tex) · [Lean](../paper/window-rulers/lean/) · [Checks](../paper/window-rulers/checks/) · [Versions](../VERSIONS.md#window-rulers)

### [Sidon selections of pairs with prescribed sums](../paper/sidon-pairs/README.md)

For one batch of at most $k$ distinct target sums, with up to $k^{7/11}$ compatible pairs fixed, [Supplement G](../paper/sidon-pairs/Grouped.tex) gives a sufficient list size of $k^{31/11+\varepsilon}$ for every fixed $\varepsilon>0$ and large $k$. The proof groups the shifts and limits how many mixed equations are assigned to a row. Lean covers the finite column count, the greedy step and the twelve-shift lemma of [Supplement C](../paper/sidon-pairs/Carry.tex). With up to $k^{2/3}(\log k)^{1/3}$ compatible pairs fixed in advance, $Ck^{17/6}(\log k)^{1/6}$ entries per free list suffice. [Theorem 7](../paper/sidon-pairs/paper.pdf#page=25) gives an explicit cubic bound for every batch size, formalized in Lean. [Supplement S](../paper/sidon-pairs/paper.pdf#page=39) applies moment and rank bounds to finite lists of prime pairs. [Theorem S4](../paper/sidon-pairs/paper.pdf#page=57) covers every batch of nineteen distinct even targets in $[2^{19},2^{20})$ with smaller prime at most $2^{18}$. [Theorem S6](../paper/sidon-pairs/paper.pdf#page=71) gives unrestricted batch sizes 9, 12 and 15 in bands 16–18, and allows any 18 targets among the last 96 even numbers of band 18. [Theorem S7](../paper/sidon-pairs/paper.pdf#page=112) uses residue counts with no restriction on the span. Its eighteen-target conditions cover at least 99.89233653% of the target sets in band 18. [Theorem S8](../paper/sidon-pairs/paper.pdf#page=124) raises the unrestricted size in band 16 to ten. [S9](../paper/sidon-pairs/paper.pdf#page=132) covers at least 88.28705489% of thirteen-target sets there. These results use external row computations and rational certificates. [Theorem S10](../paper/sidon-pairs/paper.pdf#page=136) handles any 6, 7, 9 and 10 targets in bands 16–19, respectively, with a complete Lean proof including primality.

[PDF](../paper/sidon-pairs/paper.pdf) (138 pages) · [LaTeX](../paper/sidon-pairs/paper.tex) · [Lean](../paper/sidon-pairs/lean/) · [Checks](../paper/sidon-pairs/checks/) · [Supplement checks](../paper/sidon-pairs/finite/checks/) · [Versions](../VERSIONS.md#sidon-pairs)

### [Sliding Sidon sequences with independent block translations](../paper/translated-rulers/README.md)

Eight slopes admit independent block translations. Without lists, stability against arbitrary integer perturbations of oscillation $H$ requires and admits a modulus $(2+o(1))H^3$.

[PDF](../paper/translated-rulers/paper.pdf) (18 pages) · [LaTeX](../paper/translated-rulers/paper.tex) · [Lean](../paper/translated-rulers/lean/) · [Checks](../paper/translated-rulers/checks/) · [Versions](../VERSIONS.md#translated-rulers)

### [Extending two Golomb rulers with prescribed row sums](../paper/paired-rulers/README.md)

With distinct nonzero even offsets $R$ from the new row sum, the exact worst-case number of forbidden choices is $d^3+d-C(R)$ for $d$ old rows. Each column must remain a ruler. For $m+1$ rows, simultaneous extension gives an explicit uniform sufficient list size with leading term $7m^3/9$, plus rank bounds on minimal obstructions.

[PDF](../paper/paired-rulers/paper.pdf) (11 pages) · [LaTeX](../paper/paired-rulers/paper.tex) · [Lean](../paper/paired-rulers/lean/) · [Checks](../paper/paired-rulers/checks/) · [Versions](../VERSIONS.md#paired-rulers)

---

<a id="chinese"></a>

## Sidon 选点与哥隆尺

[全部分类](../README.md#chinese) · [English](#english) · [本类版本](../VERSIONS.md#topic-rulers) · [复核方法](../README.md#checks)

### 指定行和时，先看哪篇

第 $i$ 行取 $(x_i,t_i-x_i)$。联合 Sidon 条件还要查跨列的和。例如 $(1,9)$ 和 $(3,11)$ 两行分列检查都合格，合在一起却有 $1+11=3+9$。

| 已知条件 | 对应结果 |
| --- | --- |
| 一批互异行和，间距不限 | 无预设数对见[定理 13，第 G1 页](../paper/sidon-pairs/paper.pdf#page=90)。预设至多 $k^{7/11}$ 对见[推论 14](../paper/sidon-pairs/paper.pdf#page=109)。其他上界见[定理 10，第 30 页](../paper/sidon-pairs/paper.pdf#page=30)。已固定的相容数对超过 $k/(\log k)^2$ 时见[定理 6，第 18 页](../paper/sidon-pairs/paper.pdf#page=18)。 |
| 多个重叠窗口必须共用同一套选择 | 每窗中心互异且直径为 $O(k)$，见[窗口论文定理 1，第 1 页](../paper/window-rulers/paper.pdf#page=1)。已有相容预设行且中心严格递增时，见[定理 7，第 19 页](../paper/window-rulers/paper.pdf#page=19)。 |
| 每个连续 24 行的窗口同时选择素数对 | [窗口论文定理 9，第 30 页](../paper/window-rulers/paper.pdf#page=30) 给出覆盖 $[65536,524288)$ 内全部 229,376 个偶数的 Lean 证书。 |
| 单批已预设部分行，自由行中心有加法结构 | 自由行中心集 $U$ 满足 $\lvert U+U-U-U\rvert=O(k)$ 时，中心顺序不限，见[窗口论文定理 8，第 19 页](../paper/window-rulers/paper.pdf#page=19)。 |
| 只要求两列各自成尺 | 重叠窗口中补齐预设行，见[窗口论文定理 6，第 12 页](../paper/window-rulers/paper.pdf#page=12)。只添一行时的精确排除数，见[双尺论文定理 1，第 1 页](../paper/paired-rulers/paper.pdf#page=1)。 |

联合延拓要求每个受检集合内的预设端点已经共同满足 Sidon 条件，且任意两个预设端点的和都避开该集合内的待填目标，自加也算。表中定理编号各自沿用原文。

### [重叠窗口中的联合 Sidon 选点](../paper/window-rulers/README.zh.md)

行和为 $2i$ 时，对充分大的 $k$，每行有 $k^2\exp(O(\sqrt{\log k}))$ 个候选即可使每个连续 $k$ 行窗口内的 $2k$ 个端点共同满足 Sidon 条件，幂指数最优。正文还处理更一般的中心和预设行。[第 25 至 28 节](../paper/window-rulers/paper.pdf#page=30)为 229,376 个偶数给出同一套素数对。Lean 核验任意连续 48 个端点及连续 24 行的所有子集。另有[外部整数检验](../paper/window-rulers/checks/Sliding/Exact.py)覆盖连续 25 整行。

[PDF](../paper/window-rulers/paper.pdf) (35 页) · [源码](../paper/window-rulers/paper.tex) · [Lean](../paper/window-rulers/lean/) · [复核](../paper/window-rulers/checks/) · [版本](../VERSIONS.md#window-rulers)

### [指定行和的 Sidon 配对选择](../paper/sidon-pairs/README.zh.md)

单批至多 $k$ 个互异行和，间距不限。预设至多 $k^{7/11}$ 个相容数对时，固定任意 $\varepsilon>0$，对充分大的 $k$，[补篇 G](../paper/sidon-pairs/Grouped.tex) 给出每行 $k^{31/11+\varepsilon}$ 项的充分条件。按组平移可限制每行分到的混合进位等式数。列向量集合的计数、贪心步骤和[补篇 C](../paper/sidon-pairs/Carry.tex) 的十二平移引理均有 Lean 证明。预设至多 $k^{2/3}(\log k)^{1/3}$ 个相容数对时，每张自由表有 $Ck^{17/6}(\log k)^{1/6}$ 项即足够。[定理 7](../paper/sidon-pairs/paper.pdf#page=25)给出适用于任意批量的显式三次界，已通过 Lean。[补充材料 S](../paper/sidon-pairs/paper.pdf#page=39)把矩估计与排名界用于有限素数配对表。[定理 S4](../paper/sidon-pairs/paper.pdf#page=57) 证明在 $[2^{19},2^{20})$ 任取 19 个互异偶数都能同时分拆，较小素数不超过 $2^{18}$。[定理 S6](../paper/sidon-pairs/paper.pdf#page=71) 对第 16、17、18 档分别允许任取 9、12、15 项，第 18 档最后 96 个偶数中能任取 18 项。[定理 S7](../paper/sidon-pairs/paper.pdf#page=112)按余数分布处理不限制跨度的较大批量。第 18 档取 18 项可覆盖该档至少 99.89233653% 的目标集合。[定理 S8](../paper/sidon-pairs/paper.pdf#page=124)将第 16 档的任意批量提高到十项，[定理 S9](../paper/sidon-pairs/paper.pdf#page=132)覆盖该档至少 88.28705489% 的十三项集合。这些结果使用逐行计算与有理数半正定证书。[定理 S10](../paper/sidon-pairs/paper.pdf#page=136)对第 16 至 19 档分别保证任取 6、7、9、10 项，连同素性在内均已在 Lean 中证明。

[PDF](../paper/sidon-pairs/paper.pdf) (138 页) · [源码](../paper/sidon-pairs/paper.tex) · [Lean](../paper/sidon-pairs/lean/) · [复核](../paper/sidon-pairs/checks/) · [补充核验](../paper/sidon-pairs/finite/checks/) · [版本](../VERSIONS.md#sidon-pairs)

### [可逐块独立平移的滑动窗口 Sidon 序列](../paper/translated-rulers/README.zh.md)

八个斜率可共用逐块独立的平移。自由选点时，要求任意振幅为 $H$ 的整数扰动下仍保持 Sidon 性质，所需最小模数为 $(2+o(1))H^3$。

[PDF](../paper/translated-rulers/paper.pdf) (18 页) · [源码](../paper/translated-rulers/paper.tex) · [Lean](../paper/translated-rulers/lean/) · [复核](../paper/translated-rulers/checks/) · [版本](../VERSIONS.md#translated-rulers)

### [给定每行总和时，怎样同时延长两把哥隆尺](../paper/paired-rulers/README.zh.md)

已有 $d$ 行，两列各自成尺。旧行和相对新行和的偏移组成集合 $R$，要求偏移互异且为非零偶数。再添一行时，最坏情形恰好排除 $d^3+d-C(R)$ 个选择。文中给出等号构造。对 $m+1$ 行，同时延拓给出首项为 $7m^3/9$ 的显式统一充分界及极小反例的供给次序限制。

[PDF](../paper/paired-rulers/paper.pdf) (11 页) · [源码](../paper/paired-rulers/paper.tex) · [Lean](../paper/paired-rulers/lean/) · [复核](../paper/paired-rulers/checks/) · [版本](../VERSIONS.md#paired-rulers)

[回到分类](../README.md#chinese) · [All topics](../README.md#papers)
