# 对数多个素数平移的遗漏下界

**lfalive** · 2026 年 12 月 27 日[首发](https://github.com/lfalive/math-papers/blob/1d8539c28cd4909c3728ff99d7cacea1de5e00e6/paper/prime-translates/paper.pdf) · 12 月 28 日第二版 · [English](README.md) · [PDF](paper.pdf) · [版本](../../VERSIONS.md#prime-translates) · [引用](CITATION.cff)

从不超过 $X$ 的奇素数里选出至多 $K\log X$ 个，规定一个加数必须在这份名单中。区间 $(2X,3X]$ 有多少偶数不能按此要求写成两个素数之和？文中用 $X$ 作分母，所以遗漏比例最大趋近 $1/2$。对任意名单的单指数下界仍然未知。遗漏的偶数仍可有其他哥德巴赫表示。

## 结论

- **任意选取。** [定理 1 与推论 1](paper.pdf#page=1) 给出遗漏个数下界 $X\exp(-D(1+K)\exp(4 C_2 K))$，其中 $C_2$ 为孪生素数常数，适用于每个固定 $K\ge1$ 和充分大的 $X$。对直径为多项式量级的至多 $C\log H$ 个任意整数平移，在长为 $H$ 的区间中，双指数内层改为 $2C$。计入下界的每个位置还可要求所有平移值都有小素因子。
- **筛法。** 在平方权下引入两个额外的除数变量来控制傅里叶积分，使每份筛权的支集上限能逼近二分之一。[第 7 节](paper.pdf#page=13) 将相应变分不等式所需的阶数确定到常数倍。
- **随机选取。** 候选池中有 $N$ 个不超过 $X$ 的奇素数，$N/\log X\to\infty$。从中等概率、不放回地选取约 $K\log X$ 个。[定理 4](paper.pdf#page=15) 给出平均遗漏比例的最优渐近下界和集中估计。以全部奇素数为候选池能达到下界。对占素数正比例的池，取等当且仅当池在每个固定无平方因子模数的既约剩余类上渐近均匀。
- **稀疏池与常数。** 即使满足上述均匀条件，稀疏池仍能实现最优值到 $1/2$ 之间的[每一个极限](paper.pdf#page=21)。[推论 2](paper.pdf#page=20) 表明，若 $X\exp(-AK)$ 对每个固定 $K\ge1$ 都是普适下界，必有 $A>2.46$。
- **第二版新增下尾估计的独立证明。** [定理 5](paper.pdf#page=23) 迭代有限集合的覆盖估计。对 $k\sim K\log X$ 和严格小于最优极限的固定 $r$，遗漏至多 $rX$ 个偶数的 $k$ 元子集占比至多 $X^{-c}$，其中 $c>0$，$X$ 充分大。候选池可含 2。另有 $k\le K\log X$ 时适用的固定模数版本和[数值例子](paper.pdf#page=25)。

确定性下界细化了 [Aquila 的区间定理](https://hexagonmath.org/pdf/2612.00379v2)，用到该文的除数矩估计。随机模型中的奇异级数变换也见于 [Aquila 关于小素数初段的另一篇论文](https://hexagonmath.org/pdf/2612.01859v1)。这里对正密度候选池的充分性证明，使用 [Green 与 Tao 的推论 1.7](https://arxiv.org/pdf/math/0606088#page=10) 计算含六个线性型的均方。其余输入见[参考文献](paper.pdf#page=27)。

## 核验范围

[Lean 源码](lean/) 验证了定理 2、3 的连续变分不等式及相应构造。末两个模块验证有限剩余类模型中各轨道的不等式，以及所有奇素数坐标都非零时的取等判据。逐项清单见[首组脚本](lean/verify.py)。

第二版的[独立模块](sample/)验证定理 5。入口 [Pool.sampling](sample/MBenchmark.lean) 将基准写成有限欧拉平均的极限，证明包括无放回抽样、固定算术级数中的素数估计和平均值的收敛性。极限与独立伯努利变量期望之间的等式、数值例子、第 8 节的双侧集中与渐近取等、确定性筛法仍为纸笔证明，见[核验范围](paper.pdf#page=26)。

在匹配 Lean 4.36.0 的 Mathlib 项目里，将 PAPER 换成本目录的实际路径后运行

~~~text
lake env python -B PAPER/lean/verify.py --replay
lake env python -B PAPER/sample/verify.py --replay
python -B PAPER/FiniteBound.py
~~~

前两条命令各自在空目录编译并逐模块重放。第一条核对 17 个模块中 102 项声明的公理依赖。[第二条](sample/verify.py)编译 7 个依赖模块和 14 个抽样模块，核对 59 项抽样结果的公理依赖。第三条用 Python 标准库有理数[复核推论 2 的常数](FiniteBound.py)。将 [paper.tex](paper.tex)、[Typical.tex](Typical.tex) 与 [Sampling.tex](Sampling.tex) 置于同一目录，用 Tectonic 编译主文件。

本稿未经同行评审。作者使用 OpenAI Codex 辅助研究、核验与写作。
