# 指定行和的 Sidon 配对选择

lfalive · 研究预印本 · [初版 2026-12-19](https://github.com/lfalive/math-papers/blob/3131acd53280de642f76a65be00b727701c599fa/paper/sidon-pairs/paper.pdf) · [v2 2026-12-20](https://github.com/lfalive/math-papers/blob/fd854748c82ce4d2495a01a425afc18234b65f6d/paper/sidon-pairs/paper.pdf) · [v3 2026-12-26](https://github.com/lfalive/math-papers/blob/25dc1ff66065e4825174b8f8cdf7b82e1fd06e08/paper/sidon-pairs/paper.pdf) · [v4 2026-12-26](paper.pdf) · [版本记录](../../VERSIONS.md#sidon-pairs)

[英文论文](paper.pdf) · [LaTeX 源码](paper.tex) · [English](README.md) · [引用信息](CITATION.cff)

给定互异整数 $t_1,\ldots,t_k$，第 $i$ 行从候选表 $A_i$ 中选出 $x_i$，同时取 $x_i$ 和 $t_i-x_i$。要求全部 $2k$ 个端点互异，任意两个端点的和都能唯一确定这两个位置。允许一个端点重复相加，也要检查跨列的和。例如选 $(1,10)$ 和 $(3,12)$ 时，两列各自都满足 Sidon 条件，但 $1+12=3+10$，整组不合格。

## 任意指定目标

对充分大的 $k$，定理 5 允许至多 $k$ 个不同目标。每行只须有至少

$$
m_0=\left\lceil C k^{17/6}(\log k)^2\right\rceil
$$

个候选。不限制目标的直径、表的加法能量或非零差的重复次数。各表长度都至少为 $m'\ge m_0$ 时，每次选完后逐行删除本次所用的候选，即可得到至少 $m'-m_0+1$ 套解。常数 $C$ 和适用起点未具体给出。

证明通过仿射投影给每行分配两个标号，用到抛物线与 [Haight–Ruzsa 方法](https://arxiv.org/pdf/1601.04146v1#page=3)给出的常数阶循环群。目标投影和表内命中相关，因此先固定单行投影中心，用二阶矩控制不能采用指定标号的行数。再优先选择这些例外行，逐步控制其余每行的冲突概率总和。

**补齐已选部分。** 设有 $b$ 行已经选好。已选端点须共同满足 Sidon 条件，它们的任意二元和，包括自加，都不得占用未选目标。定理 6 表明，其余各行至少有

$$
\left\lceil C\big(k^{17/6}+k^{5/2}\sqrt b\big)(\log k)^2\right\rceil
$$

个候选就能继续选完。$b\le k^{2/3}$ 时，所需的候选数与 $m_0$ 同阶。证明用两次随机平移控制涉及已选端点的冲突。定理 5 和定理 6 都针对一批有限目标。

## 同时满足图中所有团的条件

下面的判据适用于图上的局部选择。这里改用 $b$ 记非零差出现次数的上界。

固定 $0<\varepsilon<1$。对充分大的 $k$，若每张表都有 $m$ 个元素，并达到下列任一门槛，就至少能选出 $\lceil(1-\varepsilon)m\rceil$ 套解。同一行在各套中不重复使用同一个 $x_i$。每套解分别检查 Sidon 条件，各套之间可以共用端点。各表允许重叠。若一对的两个方向都在同一张表内，就按两个不同的候选计。

| 每行候选表的条件 | 充分表长 |
| --- | --- |
| 任意整数表 | $C_\varepsilon k^3/\log k$ |
| 任一非零有向差在每张表内至多出现 $b$ 次 | $C_\varepsilon\sqrt{b k^3/\log k}$ |

这里的常数与 $b\ge1$ 无关。若每张表只要求不同元素的无序和互异，即弱 Sidon 条件，可取 $b=2$。表长不一致时，可截到最短表长后使用上表。

论文以有限或可数的非空简单无向图统一处理局部约束。每个闭邻域至多有 $k$ 个顶点，相邻两行的目标互异。要求每个团内的端点共同满足 Sidon 条件。对所有长度为 $H$ 的滑动窗口，令相距小于 $H$ 的位置相邻，取 $k=2H-1$ 即可。同一行在重叠窗口内使用相同选项。常数和适用起点依赖外部匹配定理，未给出小规模的具体阈值。

## 加法能量为什么还不够

用 $r_A(d)$ 记表 $A$ 中有向差为 $d$ 的有序对数。固定 $0<\delta\le1/4$，取 $1\le m\le k^3$。定理 1 给出一般判据。只要每行都满足下面两式，就有相同的多套解保证。

$$
\sum_d r_A(d)^2\le c\,m^4\log k/k^3,\qquad
\sum_{\substack{s,t\in U\\s\ne t}}r_A(s-t)\le m^3/k^{2+\delta}\quad (U\subset\mathbb Z,\ |U|\le k).
$$

常数 $c>0$ 仅依赖 $\varepsilon,\delta$。第一式控制四行碰撞的总数，第二式防止少数两行组合可以补成过多四行碰撞。先禁用相应的部分和，再用柯西不等式控制代价。展开平方时，只对实际参与计数的端点对保留对角项。最后使用 [Delcourt 与 Postle 定理 1.16](https://arxiv.org/pdf/2204.08981v4#page=7) 得到多套解。将每张表化为星图的做法也见 [Dai 与 Gan 引理 3.2](https://arxiv.org/pdf/2610.28468#page=7)。

固定 $\eta>0$。当 $m\ge k^{2+\eta}$ 时，取 $0<\delta<\min(\eta,1/4)$，第一式即可推出第二式。命题 4 给出反例。取 $k=4n$，对每个 $1\le m\le k^2/16$，可令各行共用一张能量至多为 $6m^2+128m^4/k^3$ 的表，再指定一批不同的正偶数，使一套解也选不出。这里确定的是单用能量条件的临界幂次。任意表的二次量级下界与定理 5 的充分界之间仍有差距。

## 没有隐含常数的有限上界

[定理 7 及其延拓证明](Insertion.tex)适用于任意一批 $m+1$ 个互异整数目标，允许整数表内出现负数。设 $c=\lfloor 2m/3\rfloor$，$h=m-c$。每行选择数严格大于

$$
F(h,c)=8m^3+4m^2+4m+1-2h(6c^2+7c+h+2)
$$

即可。比如一批 19 行时，每行 36,554 个选择就足够。先选 $c$ 行，再同时补入其余 $h+1$ 行。这里把[双尺问题中的反序系数](../paired-rulers/Blocks.tex)用在两列全部端点共同组成一个 Sidon 集的情形。每次插入都预留所有尚未处理的行和，由此还得到每个极小反例中各名次的表长限制。

[整数表定理](blocks/lean/TwinIntegral.lean)把任意有限整数表平移到自然数表。[统一界](blocks/lean/TwinOptimal.lean)采用[单行精简](blocks/lean/TwinDiscount.lean)和[两行互补](blocks/lean/TwinRebate.lean)后的同时插入证明。[反例名次判据](blocks/lean/TwinImproved.lean)在自然数表上形式化。新增[复核入口](blocks/checks/Replay.py)使用本目录的 25 个源码文件和[双尺论文](../paired-rulers/lean)的 14 个共用文件，共 39 模块、82 项公理核查。

## 补充材料 S · 素数配对的有限候选表

[补充材料 S](paper.pdf#page=31) 初稿写于 12 月 20 日，21 日和 26 日修订，随 12 月 26 日第四版首次公开。[正文](finite/checks/PairBounds.tex)估计二行碰撞的总概率，以条件均值控制三行事件，另给出不具反射对称性的三平移估计。[中文推导和输入说明](finite/checks/README.md)列出使用的组合界、逐行数据及定点误差。

设 $N=2^k$。在 $[N,2N)$ 取互异偶数，每个偶数分拆为两个素数的和，较小的素数不超过 $N/2$。全部端点互异，所有无序两项和互异，包含自加。[有限估计](finite/checks/Whole.md)和[第 19 档的补齐证明](finite/checks/Rank19.md)对 $k=16,17,18,19$ 分别允许任取 8、10、13、17 个目标，用到纸笔论证与外部计算。第 19 档还覆盖在 $[1042432,1048576)$ 任取 19 个目标的情形。

**第 19 档的两种分布。** 同一个模 3 非零余数类取 17 个目标，另取一个 3 的倍数与至多一个相反余数的目标。将前 17 行的 [S8 页整数分数](paper.pdf#page=38)从小到大排序。以下两条满足任意一条即可配对。

* 分数和至多 1,328。
* 分数和至多 1,632，且前七项分别不超过 11、16、21、29、42、59、81。

固定其余目标，叠加安全预留素数 3 的方法后，余数 1 和 2 的**所有无序 17 元子集**中，未覆盖部分分别至多为十亿分之 13 和十亿分之 22。[计数程序](finite/checks/RankedCount.py)可按相反顺序交叉核对。整档中，18 项覆盖 100 种分布中的 98 种，19 项覆盖 110 种中的 105 种。分布内部的部分覆盖单独计算。

### 补充材料的复核

[五个 Lean 模块](finite/lean/)核验矩估计、排名论证中的若干引理和最后一对蓝端点的选择，共 26 项公理检查。数值输入及整套概率论证仍需外部核验。[操作说明](finite/checks/README.md)列出 Python 3.11 以上的复现命令，建议从[核对 16 个归档文件](finite/checks/PairBoundsRanked.py)与两次有理数递推开始。

[CPU 复核](finite/checks/Certified19.py)在 [174,763 行整数表](finite/checks/Scores19.tsv.gz)上用另一模数的整数卷积重算全部端点数，并从所列指标重算四张评分频数表。附加选项 `--moments` 在 8 行独立复核其余四个指标，加权定点分子仍作为输入。复算原始整档数据另需 NumPy、SciPy、支持 CUDA 的 PyTorch 和 NVRTC。

## 核验范围

在仓库根目录使用已固定的 Lean 工具链和 Mathlib 缓存执行

~~~sh
lake build SidonCrowds SidonAxes SidonArc SidonBudget SidonOffsets
lake env lean paper/sidon-pairs/checks/Check.lean
lake env lean paper/sidon-pairs/checks/CheckAssigned.lean
lake env python -B paper/sidon-pairs/blocks/checks/Replay.py --replay
python -B paper/sidon-pairs/blocks/checks/Costs.py
python paper/sidon-pairs/checks/exact.py
python paper/sidon-pairs/checks/assigned.py
~~~

- [SidonCrowds.lean](lean/SidonCrowds.lean) 证明引理 3 的有限计数、频繁部分和的数量及禁用代价、按次数删去选项的界，以及从非零差重复次数推出两个计数界。命题 4 中，`blocked` 证明同簇混合和必为某个目标这一前提下的鸽巢推论。
- [Check.lean](checks/Check.lean) 在非零差次数受限时给出可共用的禁用集合和统一代价界，输出 9 项公理依赖。
- [exact.py](checks/exact.py) 只用 Python 3.10 及以上版本的标准库。它核对 32,768 个计数实例、253,357 个碰撞实例、允许跨窗口重复目标的四行窗口，以及三个小反例中的 66,064 个子集。有限测试用于检查公式和分类。
- 图上的归约、渐近论证、外部匹配定理、命题 4 中的构造和随机抽样估计依靠纸笔证明或所引文献。
- [SidonAxes.lean](lean/SidonAxes.lean) 核验抛物线恒等式及分离条件下的标号恢复。[SidonOffsets.lean](lean/SidonOffsets.lean) 核验第 15 节的平移恒等式。
- [SidonArc.lean](lean/SidonArc.lean) 在高度分层数量界与联合概率上界下核验有限求和及二阶矩。[SidonBudget.lean](lean/SidonBudget.lean) 在给定前提下核验势函数选择和数值形式的局部引理。
- [CheckAssigned.lean](checks/CheckAssigned.lean) 列出 26 项声明的公理依赖。[assigned.py](checks/assigned.py) 检查标号与平移恢复、循环群构造的单坐标、圆弧概率、轴坐标计数与事件规避不等式的有限实例。
- 定理 5、6 中循环群构造、投影概率、冲突计数及渐近估计均为纸笔证明。这两条定理不依赖图上的匹配结果。

OpenAI Codex 协助了数学推导、写作、形式化和检验。这是一篇未经同行评审的预印本。
