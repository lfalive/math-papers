# 平面点集的多层堆叠与奇数标量投影

lfalive · 2026-12-26 修订预印本 · [版本](../../VERSIONS.md#odd-projections) · [引用](CITATION.cff) · [English](README.md)

[论文](paper.pdf) · [主文件](paper.tex) · [剪切](Shear.tex) · [平面刻画](Diamond.tex) · [例子](Examples.tex) · [水平差空间](Field.tex) · [共轭间距](Embedded.tex) · [连续点对](Consecutive.tex) · [核验范围与文献](Verification.tex) · [Lean](lean/)

设 $P\subset\mathbb R^2$ 与 $K\subset\mathbb R$ 为非空有限集。奇数投影指某一非零线性泛函在 $P\times K$ 上的**不同取值数**为奇数，每个值对应一个被占用的平行平面。[Kalmanovich 与 Nivasch 的构造](https://arxiv.org/abs/2612.11566v1)按高度缩放底面，统计占用的平行直线。本稿研究底面不变的堆叠，包括他们给出的八点底面。

记 $M$ 为 $P$ 中能由三个不同高度作仿射映射得到的共线三元组方向集，$A$ 为 $P$ 中非常数三项等差数列方向集。定理 1 证明 $|M|\le1$ 或 $|M\cup A|\le2$ 时必有奇数投影。若高度中已有三项等差数列，后一条件可写成 $|M|\le2$。

定理 3 给出平面刻画。对有限非共线的 $P$，先按有序点对统计每一个非零位移向量的重数，再将重数为奇数的向量所对应的方向组成 $D$。则 $|D\cup A|\le2$ 当且仅当 $P$ 中心对称且全在经过对称中心的两条直线上。若堆叠没有奇数投影，剪切论证迫使 $D\subseteq M$。按上述刻画，定理 1 的第二种情形随即给出矛盾。

**任意平面底面。** 取非零平面线性泛函 $L$，令 $X$ 为所有 $L(P)$ 的差在子域 $F$ 上张成的空间。设 $k$ 与 $k+st$ 是两个不同高度，除 $k+st$ 这一层外各高度都在 $k+sF$ 中。若没有奇数投影，则 $X\ne0$，且 $t$ 在 $F$ 上代数，次数整除 $\dim_F X$。[定理 5 与推论 6](Field.tex)还给出不同层底面不相同时的判据。纸笔部分刻画归一化高度差生成的域，并得到直接作用在平面差空间上的包含关系。

[定理 7](Embedded.tex)按归一化高度差在指定复嵌入下的绝对值给无序高度对排序。若并列，再按原来的绝对差排序。最小值由奇数个无序对取得时就有奇数投影。特别地，任意底面都可用等差数列作高度。[高度 Lean 包](checks/Heights.zip)含 12 个模块、38 项公理审计。[精确例算](FieldExamples.py)在 $\mathbb Q(\sqrt2,\sqrt3)$ 中核验第 5 至 7 节的例子。

**相邻间距。** [定理 8](Consecutive.tex) 允许任意非空有限底面。若各相邻间距都不小于 $s>0$，只需某种不超过 $2s$ 的相邻间距出现奇数次，或每种超过 $2s$ 的相邻间距分别出现偶数次。特别地，所有相邻间距都在 $[s,2s]$ 中即可。[恒等式](lean/Multiplicity.lean)对每条投影纤维的连续点对计数。[引理 9](lean/PulseSpace.lean)旋转方向使投影取到指定内点值，另可处理高度 $0,1,2,3,6,7$。对第 4 节的十二点底面，这些高度匹配了全部三种共线方向，而 $x+11y+6k$ 恰有 45 个取值。另见 [Lean 推论](lean/DenseStack.lean)。

[Lean 两方向证明](lean/TwoDirections.lean)覆盖**全部**共线三元组至多两种方向的底面及任意非空有限高度。[差比判据](lean/StackRatio.lean)另证至少两个高度时 $|M|\le1$ 的情形。完整的平面刻画、$|M\cup A|\le2$ 的放宽与高维乘积推论均为纸笔证明。任意三维点集仍未解决。

在仓库根目录使用 Python 3.10 或更新版本。第一条命令复算第 4 节例子，并在四乘四网格的 65,345 个非共线子集上核对定理 3。两条件各有 211 个满足者，逐集相符。第三条核对第 9 节例子和恒等式的 80,325 个小输入。第四条核对[平面](checks/Planar.zip)、[高度](checks/Heights.zip)、[连续点对](checks/Consecutive.zip)三个包中的 55 个模块与 128 项公理检查。最后一条使用仓库锁定的 Lean 和 Mathlib，从空目录复编。

~~~sh
python -B paper/odd-projections/examples.py --grid
python -B paper/odd-projections/FieldExamples.py
python -B paper/odd-projections/Consecutive.py
python -B paper/odd-projections/verify.py
lake build OddProjection
lake env python -B paper/odd-projections/verify.py --replay
~~~

2026-12-26 初稿含前四节。同日修订加入第 5 至 7 节的高度条件，并首次作为预印本公开。同日公开修订版加入第 8 至 9 节的相邻间距判据和 Lean 证明。OpenAI Codex 协助数学研究、写作与核验。本稿未经同行评审。
