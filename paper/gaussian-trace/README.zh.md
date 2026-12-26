# 高斯整数上行列式为素元的零迹分解

[PDF](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [English](README.md) · [版本](../../VERSIONS.md#gaussian-trace)

## 两个加数都要零迹时会发生什么？

记 $Q=-\det$、$\rho=1+i$。对二阶高斯整数矩阵，要求 $T=W+Y$，三个矩阵的迹均为零，且 $Q(W),Q(Y)$ 均为素元。[W. Hu 的矩阵分解定理](https://www.wemath.cn/huwei/paper/Hu-0511.pdf) 在不限制加数的迹时，允许对任意非零目标指定两个相同的行列式。这里若 $T$ 模 $\rho$ 为单位矩阵，则两个行列式恰有一个与 $\rho$ 相伴。

- **已知能分解的情形。** 纸笔证明覆盖其余七个剩余类，也覆盖 $Q(T)$ 为平方的全部情形。第 2 节说明为何需要修改[艾森斯坦整数上的构造](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/489e07855e437a55eb5760ed3e3204f866c2d5dd/lean/Conjectures/Goldbach/AntoMatSltwoEisensteinPrimeDetUniversalConjecture.lean)。这里模 2 的平方映射失去双射性。
- **局部可解、整体无解。** 第 16、16A 节构造多组互不等价的目标，对每个非零理想都能模该理想实现 $(Q(W),Q(Y))=(\rho,3)$，在高斯整数环中却无法实现这一指定对。换一对素元可以分解。文中对 $Q(T)=23+10i$ 给出两个整体答案相反的显式共轭类。
- **尚未解决的部分。** 对单位矩阵剩余类中的任意非平方目标，仍缺逐点素元存在性。第 11、11A 节中的定理 8、9 给出例外集的幂次节省以及高度和不同取值数的估计。逐点结果包括第二个值的范数至多有两个素因子，以及允许七个素因子时更大的计数。第 15 节的素元筛仍可能留下两处惰性素理想障碍。第 17A 节说明固定第一个值为 $\rho$ 时，第二个值无法用一个有理参数线性取遍。

## 核验范围

| 依据 | 范围 |
| --- | --- |
| [Lean 声明](lean/GaussianAudit.lean) | 代数归约、单位矩阵剩余类中 $\lvert\det T\rvert\le16$ 全部情形、显式例子的局部与整体判别，以及保留假设的条件推论。 |
| [另四个模块](checks/Replay.py) | 互素剩余类、一个排除类、多项式次数偶性与指定线性值的有理函数障碍。总计 15 个模块、72 项公理检查。 |
| [C 程序](Representatives.c) 和[预期报告](Representatives4096.txt) | 单位矩阵剩余类中 $\lvert\det T\rvert\le4096$，原矩阵元素无大小限制。6,017,624,537 个归一化三元组全部通过。还原归一化时第一个值可能改变符号。 |
| [二因子](TwoFactorBounds.py)与[七因子](RoughValues.py) | 外向取整核对筛法常数。分布估计和无穷族的存在性均为纸笔论证。 |

[论文第 18 节](paper.pdf#page=72) 逐项说明 Lean 中保留的假设。一般有理映射的次数偶性和二元二次参数障碍也只给出纸笔证明。

## 如何复核

使用[仓库固定的依赖](../../README.md#checks)、未启用 `-O` 的 Python 3.10 或更高版本，以及采用 32 位 `int`、64 位 `long long` 的 C 编译器。从仓库根目录执行下列命令。C 枚举可能耗时数分钟。单独运行 `Replay.py` 不加 `--replay` 只核对源码目录和计数，无需 Lean。

```sh
lake exe cache get
lake env python -B paper/gaussian-trace/checks/Replay.py --replay
cd paper/gaussian-trace
python -B FixedPair.py --test
python -B Solve.py --test
python -B TwoFactorBounds.py
python -B RoughValues.py
cc -O3 -DRADIUS=4096 Representatives.c -o representatives
./representatives
tectonic paper.tex
```

2026 年 12 月 20 日初稿，12 月 26 日加入第 17A 节并首次公开为预印本。OpenAI Codex 协助推导、写作和核验，未经同行评审。
