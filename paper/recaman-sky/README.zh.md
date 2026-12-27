# Recamán 序列高空游戏的周期轨道与最优可达高度

[论文](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/) · [English](README.md) · [版本记录](../../VERSIONS.md#recaman-sky)

## 正速度会带来什么

[Clément Chardine 的高空游戏](https://arxiv.org/pdf/2612.03291v1#page=4)从非正整数高度出发，每步上升或下降一格。在高度 2 或以上，若过去某刻的高度恰好低一格，且从该刻到当前的平均高度等于该刻的高度，就必须上升，否则必须下降。低处可以自由选择方向。记 $R(n)$ 为 $n$ 步内可达的最大高度。

本文证明速度 $\rho=\lim R(n)/n$ 为正，当且仅当存在一条双向整数轨道，在**所有高度**均服从强制规则，并有正整数 $p,h$ 使 $u_{t+p}=u_t+h$ 对全部整数 $t$ 成立。此时可以选取这样的轨道，使得

$$
R(n+p)=R(n)+h\quad(n\ \text{充分大}),\qquad \rho=h/p.
$$

Chardine 的[定理 6.2](https://arxiv.org/pdf/2612.03291v1#page=8)把正速度归结为存在正漂移的平稳过程。本文把[问题 9.3](https://arxiv.org/pdf/2612.03291v1#page=11)归结为周期情形，还给出了最终精确递推。证明从有限最优游戏中选出两个高度的末访时刻，使其最近一段的相对高度完全相同。任何正增量周期轨道还必须出现至少三格的回撤。

**正速度是否可能仍未解决。** 若不存在这样的周期轨道，则由 Chardine 第 2 至 4 节的归约，Recamán 原序列满足 $a_n=o(n^2)$，减步频率趋于 $1/2$。即使构造出周期轨道，也不能仅凭这一点否定上述极限。

## 速度的已有上界

**2026 年 12 月 27 日补记。** [Sarvesh Kapre 的预印本定理 2](https://sarveshkapre.com/papers/recaman-nineteen/recaman-nineteen.pdf#page=2)给出 $19R(n)\le n+194$，因而 $\rho\le1/19$。若把此界与本稿的周期化结果合用，正速度情形的周期和增量须满足 $p\ge19h$。这里核对了定理表述，未重放其有限证书。

## 复核

- [SkyCount](lean/SkyCount.lean) 和 [SkyGuard](lean/SkyGuard.lean) 证明局部历史的重复及双向延拓。[SkyRate](lean/SkyRate.lean) 证明最终递推，[SkyLimits](lean/SkyLimits.lean) 证明速度二择一及两个条件极限。[SkyArithmetic](lean/SkyArithmetic.lean) 和 [SkyTransfer](lean/SkyTransfer.lean) 从原序列递推直接形式化窗口归约。
- [SkyCertificate](lean/SkyCertificate.lean) 给出固定周期的有限判据。[SkyLast](lean/SkyLast.lean) 在每个整数高度都有末访的双侧游走上证明末访限制，进而证明每条周期轨道的回撤下界。单侧游走的变体、平稳过程的解释和速度逼近算法采用纸笔论证。
- [Intervals.py](checks/Intervals.py) 穷举短游戏与周期词。运行到 14 得 $R(13)=3$、$R(14)=4$，速度区间为 $[0,3/13]$。这仅用于演示算法，Chardine 的定理 5.2 已给出更小的上界 $1/7$。算法能给出任意指定精度的速度区间，仍不能判定速度是否为零。

从仓库根目录运行，使用 Python 3.10 或更新版本及[固定依赖](../../README.md#checks)。脚本在临时空目录重新编译 11 个模块，核查 39 项公理报告。省略重编参数时只统计源码和报告数。

~~~
lake env python -B paper/recaman-sky/checks/Replay.py --replay
python -B paper/recaman-sky/checks/Intervals.py 14
cd paper/recaman-sky
tectonic paper.tex
~~~

初稿与首次公开预印本均为 2026 年 12 月 27 日（东八区）。OpenAI Codex 协助数学推导、写作及核验。本文尚未经同行评审。
