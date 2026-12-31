# 从每行选一对数，让两列分别具有互异子集和

lfalive · 研究预印本 · [初版 2026-12-19](https://github.com/lfalive/math-papers/blob/95d1968fe03a5b2aac5c91d9090cbb3359562376/paper/twin-selections/paper.pdf) · [版本记录](../../VERSIONS.md#twin-selections)

[第三版 PDF](https://github.com/lfalive/math-papers/blob/f8294efe0f6271a56e44c76db9a6e3ecb0599d9f/paper/twin-selections/paper.pdf) · [第二版](https://github.com/lfalive/math-papers/blob/b0fa7d1f208d5eb1b78e29c13a37766db06ebe1d/paper/twin-selections/paper.pdf) · [排版源码](paper.tex) · [English](README.md) · [Lean](lean/TwinSelections.lean) · [复核](checks/)

初稿、首次公开和首份预印本均为 2026 年 12 月 19 日。第二版于 12 月 30 日新增第 8 至 12 节。第三版第 13 至 19 节于 2027 年 1 月 1 日成稿并首次公开。时间均按东八区。

## 任取十四行，同时保证两种唯一性

在 $[2^{34},2^{43})$ 任选十四个不同偶数，允许跨档。[定理 12](paper.pdf#page=26)能给每个目标选一对素数 $a_i=p_i+q_i$，其中 $p_i<3\cdot2^{26}$。单看任意一列，子集和都能确定该子集。全部二十八个端点互异，并且合在一起是一个 Sidon 集，允许自加的无序两项和也都互异。证明引用对小端限高的素数分拆外部全量计算。

[定理 8、10](Central.tex)处理正奇数数对。各行内两坐标分别单射时，十四行满足下表给出的候选数，就能让两列各自的子集和都互异。

| 假设 | 每行所需候选数 |
| --- | ---: |
| 只要求正奇数和行内单射 | 539,637 |
| 每行第二坐标位于长至多 $H$、中心大于 $7H$ 的区间内 | 410,287 |
| 再要求第一坐标均不是三的倍数 | 321,787 |

后两条先利用区间中心约束第二列可行的正负号分布。末条对第一列的每个数同时取正负号。即使原表只有一种模三余数，对称化后两个非零余数类也恰好等大，因而能再缩小计数。

[命题 11](paper.pdf#page=25)另要求行和为大于 $15H/2$ 的互异偶数，$p_i<H$。每行有 **341,473** 对正奇数且 $3\nmid p_i$ 时，可同时保证两列单独解码和所有端点合起来为 Sidon 集。这里的门槛都是对应充分判据所需的数值。

[复核说明](checks/Central/README.md)列出有限 Lean 证明、额外的 Sidon 方程和外部素数计数各自的范围。

## 每个重叠窗口都能解码

[定理 6](paper.pdf#page=12)考虑无穷多行。第 $i$ 行从整数表中选取 $p_i$，令 $q_i=2i-p_i$，并记 $k=\lfloor\log_2 i\rfloor$。每行有 $2^{46}k^6 2^{R_k}H_k$ 个候选时，可分别保留至少 $H_k$ 项。只要 $1\le R_k\le k$ 且相邻长度增加零或一，任意选取都能在每个充分靠后的 $[i,i+R_k)$ 窗口中由任一列的子集和恢复行号集合。窗口可跨二次幂边界。表也可以依赖 $i-100k$ 以前的选择。

[命题 7](paper.pdf#page=17)结合[同余位数一文](../prime-digits/README.zh.md)得到长度 $\log_2 i-O(\log\log i)$ 的窗口。第一列均为素数，第二列在少量例外行允许取两个不同素数之积。另可在较短窗口内保持两列端点合并后的 Sidon 性质。[第 12 节](paper.pdf#page=19)同时保留两种进制的同余。

[新增的五个 Lean 模块](checks/Sliding/)核验相位转移、末位判别、有限方差和相邻两块计数，16 项公理查询和逐模块内核重放通过。无限构造、估计和素数应用为纸笔证明，未得到每行均为双素数的保证。

## 有限行的结论

每行有若干有序数对，同一行内的第一坐标互不相同，第二坐标也互不相同。从 $s$ 行各选一对后，仅凭任意一列的子集和，就能恢复所选的行集合。下表给出每行需要的候选数上界。

| 适用范围 | 每行有多少种选择就足够 | 证明范围 |
| --- | --- | --- |
| 非负整数，允许不同行重复使用数对 | $32s^5 2^s+1$ | 定理 1，Lean |
| 正整数，每行指定一个和值，和值可以重复 | $\min(3^{s-1},32s^5 2^s+1)$ | 第 2 至 4 节，Lean |
| 正整数，不同行不共用有序数对 | $Cs^3\log\log s\,2^s$ | 第 6 节，充分大的 $s$ |
| 两项均为素数，不同行不共用有序数对 | $(3/8+\varepsilon)s^2 2^s$ | 第 5 节，任意固定的 $\varepsilon>0$ 和充分大的 $s$ |

各行指定的和值互异时，自动满足最后两行的附加条件。即使是这种素数对，每行有 $\gg 2^s/s^{5/2}$ 个候选仍可能无解。因而指数底数 2 已经最优，多项式因子尚有差距。对于给定的偶数，还需另行证明候选充足。

有限证明对两列分别作随机仿射投影。第一列使用宽度依次翻倍的区间，第二列按相反顺序分配，保证每个目标矩形的面积相同。渐近证明把行与矩形的配对留到投影后再做。素数情形可以利用互素性直接计算网格误差。一般整数情形只给最窄的若干区间加平移，再用最大公因数和控制剩余相关性。

## 复核

在仓库根目录使用锁定的 Lean 版本和 Python 3.10 或以上版本运行以下命令。

~~~sh
lake build TwinSelections
lake env lean paper/twin-selections/checks/Check.lean
python paper/twin-selections/checks/exact.py
lake env python -B paper/twin-selections/checks/Sliding/Replay.py --replay --kernel
python -B paper/twin-selections/checks/Central/Bounds.py
python -B paper/twin-selections/checks/Central/Samples.py paper/twin-selections/checks/Central/Triple42.json.gz
lake env python -B paper/twin-selections/checks/Central/Replay.py --replay --kernel
~~~

证明直接引用 [SidonSubsets](../sidon-subsets/lean/SidonSubsets.lean)。检查文件复述两条有限结论，输出公理依赖。独立脚本检验若干参数的差集计数、投影恢复、匹配判据和有理区间相交。渐近上下界属于书面推导。

OpenAI Codex 协助研究、写作及核验。本文尚未经过同行评议。
