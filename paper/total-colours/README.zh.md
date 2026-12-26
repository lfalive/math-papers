# 用同奇偶边子图的割构造局部不规则二色全着色

lfalive · 2026-12-26 预印本 · [版本](../../VERSIONS.md#total-colours) · [English](README.md)

[论文](paper.pdf) · [主文件与割](paper.tex) · [得分比较](Scores.tex) · [合并证明与核验范围](Verification.tex) · [预留边](Tilt.tex) · [Lean 源码](lean) · [复验脚本](verify.py)

在有限简单图 $G$ 中，只保留两端在原图中度数奇偶相同的边，记所得子图为 $H$。**[定理 7](Peeling.tex)** 证明，只要 $\Delta(H)\le4$ 就存在局部不规则二色全着色。原图 $G$ 的度数无上限。若一条同侧边的两端仅有同一个可用位置，就先占用这个位置。把先前的选择记录为一片森林，沿路径同时翻转若干点，再用 Hall 定理分配余下的位置。

若 $\Delta(H)\le4$，且 $H$ 的四度点各自至多与一个四度点相邻，定理 1 给出至多两色的局部不规则全着色。某种颜色在一个顶点的得分为该色关联边数加上顶点是否为该色的指示数。每条边在自身颜色下的两个端点得分须不同。定理涵盖 $\Delta(H)\le3$，并适用于某些原图最小度任意大的图。

定理 2 给出更一般的割条件。同侧子图中，孤立边的比较归为带符号整数线性式的布尔避值问题。对至少关联两条同侧边的点，保留若干跨割边，用来在处理后续邻点时维持当前点的得分。在最大割中再按这类点的个数取极值即可推出定理 1。

**定理 5** 加强了定理 1。在 $\Delta(H)\le4$ 下，只需 $H$ 的四度点诱导子图无三角形。给四度点赋权二，其他点赋权一，在最大割中使一侧的权重和最小。用 Hall 定理给这一侧的每条内部边分配一条不同的跨割边，再用另一侧的顶点颜色补偿跨割边的变色。例如 $G=K_{4,4}$ 满足定理 5 的条件，却不满足定理 1 的条件。

**[定理 6](Fans.tex)** 允许四度点之间出现三角形。在 $H$ 中取度数至少三的点所诱导的子图 $J$，只按 $H$ 的度数取一次。若 $\Delta(H)\le4$，且 $J$ 的每个连通分量至多含 19 个 $H$ 的四度点，则有二色全着色。

更一般地，设 $uvw$ 是 $H$ 中的四度点三角形，$u$ 的另外两个邻点是相邻的四度点，$v$ 也满足同样条件。两对邻点允许重叠。每个分量中只需排除四个两两不交的此类集合 $N_H(u)\cup N_H(v)$。证明按分量分配跨割边，并把三角形上某个非空顶点子集的目标值调到中间值。

[Flaszczyńska 等人的论文](https://arxiv.org/abs/2603.13178v1)已证明仙人掌图、最大度至多三的图和分裂图。第 1 页的例子同时超出这三类。一般的 $\Delta(H)\ge5$ 情形仍未由本稿解决。

## 定理 7 的 Lean 证明

[FourColors.lean](lean/FourColors.lean) 的 `ClackyTLIR.Split.parityFourColors` 适用于满足 $H$ 的度数条件的任意有限简单图。输出是定义在顶点和无序点对上的两个二值函数，结论逐边检查原图。`degreeFourColors` 给出 $\Delta(G)\le4$ 的特例。

[第 12 节](Verification.tex) 解释形式化采用的递推。每步统计邻点中已不接触在场端点的个数，再为待检集合内每个已占用的位置计一。只要求总数至多四的集合满足[翻转损失非负](lean/Load.lean)。[退回一次强制分配](lean/Retro.lean)时至多三个候选被挡住，从第四个候选恢复所需的不等式，由此证明[归纳步骤](lean/Advance.lean)。最后用 [Hall 匹配](lean/Assign.lean)和[逆序恢复](lean/Restore.lean)完成预留。第 9 至 11 节另有用树的纸笔证明。

核验包还证明了[定理 1](lean/FourMatchingColors.lean)、[定理 5 和定理 6](lean/Fans.lean)、[带符号避值引理](lean/AvoidRows.lean)和[两条](lean/CenterGraph.lean)[相关割判据](lean/ParityMatchingSum.lean)。定理 2 合并放宽后的条件有纸笔证明。

## 什么样的指定得分能够实现

[定理 8](FixedTotals.tex)适用于任意有限简单图。先核对每点红蓝得分之和，排除两色同时打平的边，再扣掉因一色打平而强制指定颜色的边。假定红蓝剩余名额 $R,B$ 都非负，自由边组成 $J$。对任意点集 $S$，逐一统计外部每个点在 $J$ 中连向 $S$ 的边数，各点超出红名额的正部之和不超过 $S$ 的蓝名额之和。这项单集合判据既必要又充分。还可以等价地给自由边赋实数权重，使各点权重和落在宽度至多为一的指定区间。

割判据应用了经典的度约束子图理论。论文用匹配和有向圈取整给出直接证明，允许借对角格翻转顶点颜色来处理奇圈。任意图上怎样选出满足条件的得分仍待解决。

[定理 9](paper.pdf#page=16)考虑 $t$ 个不交三角形与 $3t-1$ 个独立点之间所有连边都存在的图，$t\ge2$。要求每个三角形上的三个红得分连续成段，允许各自任取起点和顺序。独立侧最大红得分最小恰好为 **2**。证明给出达到 2 的染色，也排除了部分使用独立集分层后平移得分的方案。

[新增证明](scores/lean)覆盖[剩余名额判据](scores/lean/Residual.lean)、[消去第二个点集](scores/lean/OneCut.lean)、[实数权重版本](scores/lean/Intervals.lean)与[上界及其最优性](scores/lean/JoinSharp.lean)。新增的匹配模块使用 `ScoreAssign.lean`，以区分原证明中的 `lean/Assign.lean`。[第二套复验脚本](scores/checks/Replay.py)覆盖 22 个模块及 33 次公理检查。

## 复验

[源码与日志归档](checks/DegreeFour.zip) · [复验脚本](verify.py) · [引用信息](CITATION.cff)

Lean 4.36.0 已从空目录重编 55 个模块。120 次公理检查只涉及 `propext`、`Classical.choice`、`Quot.sound`。在仓库根目录执行以下命令。第一条核对压缩包和已公开源码，第二条在[仓库锁定的依赖](../../README.md#checks)环境下从空目录重编。

```sh
python -B paper/total-colours/verify.py
lake env python -B paper/total-colours/verify.py --replay
python -B paper/total-colours/scores/checks/Replay.py
lake env python -B paper/total-colours/scores/checks/Replay.py --replay
cd paper/total-colours
tectonic paper.tex
```

初稿、首次公开、首次标为预印本及给定得分修订均为 2026 年 12 月 26 日。OpenAI Codex 协助完成数学推导、写作和核验。预印本尚未经同行评审。
