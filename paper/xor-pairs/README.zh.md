# 二进制部分平移与哥德巴赫表示的相关估计

lfalive · [首版 PDF](https://github.com/lfalive/math-papers/blob/b501c2213eec81af25cdea48b1ce06a3efc2a2ee/paper/xor-pairs/paper.pdf) · [English](README.md) · [源码](paper.tex) · [数字筛](Digital.tex) · [引用](CITATION.cff) · [版本](../../VERSIONS.md#xor-pairs)

组合部分初稿完成于 2026 年 12 月 29 日。数字筛、首次公开与首次标为预印本的日期均为 12 月 30 日，按北京时间计。本文未经同行评审。

## 同时移动两个点

设 $A$ 是 $b$ 位二进制串的集合，至少有两个元素。给定掩码 $r$，若 $x\oplus r$ 仍在 $A$ 中，就将 $x$ 移到那里，否则留在原地。一次操作对两个不同的点使用同一个掩码，点对有先后次序。设 $a$ 是 $A$ 的大小，$m_r$ 表示满足 $x\oplus r\in A$ 的点 $x\in A$ 的个数，记 $\lambda_r=a-m_r$。

[定理 1](paper.pdf#page=2) 给出以下判据。约定不连通图的直径为无穷大。

| 问题 | 充要条件 |
| --- | --- |
| 一个有序对能否到达另一个 | 两对的异或差相同，或两个差各自对应的 $\lambda$ 都为正。能到达时至多用四步。 |
| 全体有序对能否在两步内互达 | 不存在四个互异点的异或和为零。 |
| 全体有序对能否在三步内互达 | 不同非零掩码 $r,s$ 只要满足 $m_{r\oplus s}>0$，就必有 $\lambda_{r\oplus s}<\lambda_r+\lambda_s$。 |

三步不足的[几何障碍](paper.pdf#page=4)可直接在平面上查看。以 $r,s$ 为轴的四点平面中，至少有一个全满，其余只能全空、全满或恰好占一条轴向边。[八点例](paper.pdf#page=8)达到四步。该节还给出一族直径恰为三的例子，它有非平凡的割，每个方向穿割的边数却都是偶数。

从 $N=2^b$ 个点的所有子集中等概率抽取一个，条件是至少有两点。[定理 5](paper.pdf#page=9)给出

$$
\Pr(\operatorname{diam}\ne 3)\sim\Pr(\operatorname{diam}=4)
   \sim\binom{N-1}{2}(3/8)^{N/4}.
$$

## 指定非零方向的重叠数

把二进制串视作整数。取 $A_n$ 为所有满足 $0\le x<N$ 且 $2x+1,n-2x-1$ 都是素数的 $x$。固定 $K>1$，[定理 6](paper.pdf#page=10) 对每个偶数 $4N\le n\le N^K$ 和每个掩码 $0<r<N$ 给出无条件一致上界

$$
m_r\ll_K N(\log b)^{12}/b^4.
$$

[较早的二进制立方体估计](https://github.com/lfalive/math-papers/blob/e3dc7bd13eee72001a58b0927b22a0870efa37f2/paper/xor-cubes/paper.pdf)研究对方向的总和。本文按给定掩码将数位分成两种颜色。[定理 8](paper.pdf#page=11)说明任意二染色都可以选出一个颜色类，只在该类上随机取位。对固定项数 $t$ 的非常值整系数一次式，只要根两两不同且系数绝对值不超过 $N^K$，同时取素数值的概率即为 $O_{t,K}(((\log b)^3/b)^t)$。

若 $A_n$ 的点数不少于上述重叠上界的足够大常数倍，充分大的 $b$ 时直径恰为三。逐个目标的点数下界仍未解决。固定 $C>4,B>0$，在 $[4N,CN]$ 中除去 $O_{B,C}(N/b^B)$ 个例外偶数即可保证直径为三。[推论 7 的证明](paper.pdf#page=16)采用 [Akeno 定理 1.1](https://arxiv.org/pdf/2606.29559v2#page=3) 模数取一时的带权估计。

## 核验

[Lean](lean/) 覆盖有序对分类、奇穿越充分条件、最优例子及数字筛的离散步骤。[重放脚本](checks/Replay.py)覆盖 23 个模块和 74 项公理检查。数字部分证明了[同一色兼顾全部尺度](lean/DigitSelect.lean)、[窗口内矩估计](lean/DigitMass.lean)及[全局离散上界](lean/DigitGlobal.lean)，后者以二进制前缀单射、三位惩罚不等式和第 17 节列出的数值条件为前提。随机子集渐近式、解析估计及对素数的应用是纸笔证明。

[Finite.py](checks/Finite.py) 对四维空间中 4,334 个平移等价类作广度优先搜索，按平移复原后覆盖 65,519 个至少有两个点的集合。[Sieve.py](checks/Sieve.py) 在四个素数生成的全部 167 个非空且对因子封闭的集合族上，核对一至四维的 Selberg 平方权和对角化公式。对一至六位的每种字长各取三个偶数，还检查两种固定数位方式给出的四个一次式。小规模算例与渐近证明相互独立。

在仓库根目录使用指定版本的 Lean、Mathlib 缓存和 Python 3.10 或更新版本运行

```sh
lake env python -B paper/xor-pairs/checks/Replay.py --replay
python -B paper/xor-pairs/checks/Finite.py
python -B paper/xor-pairs/checks/Sieve.py
cd paper/xor-pairs
tectonic paper.tex
```

OpenAI Codex 协助数学推导、形式化、核验及写作。
