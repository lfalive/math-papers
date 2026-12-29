# 稠密素数子集中的哥德巴赫表示数与对数尺度的例外集

lfalive · [首版 PDF](https://github.com/lfalive/math-papers/blob/e21886e87e81cf871f1b11fc6620b838386f048d/paper/rough-subsets/paper.pdf) · [English](README.md) · [源码](paper.tex) · [引用](CITATION.cff) · [版本](../../VERSIONS.md#rough-subsets)

初稿、首次公开及首份预印本均为 2026 年 12 月 30 日，东八区。本文尚未经同行评审。

## 一组素数最多能漏掉多少个偶数？

取 $L=\log X$、$z=\log L$、$w=z^\alpha$，其中 $0<\alpha<1$ 固定。令 $W$ 为所有不超过 $w$ 的素数之积。任取一组素数，要求在模 $W$ 的每个既约剩余类中，对每个 $X\le y\le2X$，这组素数至少占该类不超过 $y$ 的素数的 $\eta$ 比例。每个尺度都可另选一组素数。

对任意固定 $a>0$ 及充分大的 $X$，考虑 $[X,2X]$ 中不能写成组内两个素数之和的偶数。

* 若 $\eta>1-\alpha/2$，遗漏数少于 $X/L^a$。
* 若 $\eta<1-\alpha/2$，可以构造一组素数，遗漏至少 $X/L^a$ 个偶数。
* 若 $\eta=1-\alpha/2$，则 $a<1$ 时仍能保证第一种上界，$a>1$ 时已有第二种构造。$a=1$ 时有同一个固定集合在无穷多个尺度上遗漏至少这么多目标。

[定理 1](paper.pdf#page=2)允许两个加数分别取自密度为 $\eta_1,\eta_2$ 的两组素数。把有序表示数除以 $n/L^2$ 与截至 $w$ 的二元素数奇异级数的乘积，按从小到大排序。设 $b=\log z$，第 $\lceil X/L^a\rceil$ 项的最小可能值为

$$
\max\left(0,1-\frac{2-\eta_1-\eta_2}{\alpha}\left(1+\frac{\log a}{b}\right)\right)
+O\left(\frac{(\log b)^2}{b^2}\right).
$$

证明用[目标余类的相对熵](paper.pdf#page=17)控制偏差，再[删除互补余类](paper.pdf#page=25)达到同一精度。这里的模数随 $X$ 增大，密度只检查当前尺度。[第 7 页](paper.pdf#page=7)对照了要求每个固定模数都满足密度条件的已有结果。

## 同一对固定集合的临界构造

[第 7.1、7.2 节](paper.pdf#page=28)用到 [Diamond 和 Pintz 的振荡定理](https://www.numdam.org/article/JTNB_2009__21_3_523_0.pdf#page=3)。在 $\eta_1+\eta_2=2-\alpha$ 处，有同一对素数集合在所有充分大尺度满足密度下界，且在每个固定既约剩余类内的相对密度收敛至指定值。对每个固定 $K>0$，有无穷多个 2 的幂 $X$ 使遗漏数至少为

$
\frac X L\exp\left(\sum_{p\le w}\log p+Kz^{1-\alpha/2}\right).
$

密度相同时两个集合可以相同。还可以一侧取**全体素数**，另一侧取相对密度 $1-\alpha$。此时用[方差估计](paper.pdf#page=35)控制短前缀，再给最小的一批素数逐个指定额外模数。是否在每个充分大的尺度上都能构造遗漏 $X/L$ 个偶数的例子仍未解决。

## 单个余类和成段换位

[定理 2](paper.pdf#page=4)改取 $w=c z$，在单个余类中任意保留固定正比例的素数。互补素数计数的两个极端分位数都有两项渐近展开。保留全部时第二项消失。

[定理 3](paper.pdf#page=5)考察多条同时没有小素因子的一次式。满足指定规模条件的任意参数子集都适用。短区间用[平移相关估计](../power-shifts/paper.pdf#page=8)，大公差用[单模数傅里叶估计](../prime-grids/paper.pdf#page=19)。前两个定理只需经典素数估计。

[定理 4](paper.pdf#page=6)再结合 [Maynard 的证明](https://compositio.nl/Content/prize2018_maynard.pdf#page=9)。除 $O_a(X/L^a)$ 个偶数外，在任意固定进制中，略去两端有界个切位，只用两对素数就能分段覆盖全部切位。切开并交换低位后仍得两个素数，各自与目标的差也都是素数。定理还适用于素因子来自固定有限集的整除链。[第 10 节](paper.pdf#page=52)给出逐个宽度另选一对时的更强计数。

上述结论无条件成立，仍允许例外目标。二元哥德巴赫猜想尚未解决。

## 复核范围

[三个 Lean 模块](checks/)核验了抽象振荡判据、整除链上换位不变的恒等式与有限数组含矩形的充分条件。六项公理报告只涉及标准公理，三个模块均逐一重放。[Exact.py](checks/Exact.py)另用整数和分数执行 70,568 项小规模测试。解析估计与最优性证明属于纸笔推导。

从仓库根目录运行以下命令。使用 Lean 4.36.0、仓库锁定的 Mathlib 和 Python 3.10 或更高版本。

~~~sh
python -B paper/rough-subsets/checks/Exact.py
lake env python -B paper/rough-subsets/checks/Replay.py --replay --kernel
cd paper/rough-subsets
tectonic paper.tex
~~~

作者使用 OpenAI Codex 辅助数学推导、写作、代码与验证。
