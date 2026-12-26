# 平面点集的多层堆叠与奇数标量投影

lfalive · 2026-12-26 修订预印本 · [版本](../../VERSIONS.md#odd-projections) · [引用](CITATION.cff) · [English](README.md)

[论文](paper.pdf) · [主文件](paper.tex) · [剪切](Shear.tex) · [平面刻画](Diamond.tex) · [例子](Examples.tex) · [水平差空间](Field.tex) · [共轭间距](Embedded.tex) · [连续点对](Consecutive.tex) · [不同层](FourHeights.tex) · [小点集](TenPoints.tex) · [任意端层](Exceptions.tex) · [核验范围与文献](Verification.tex) · [Lean](lean/)

**任意端层。** 设三维空间中非空有限点集的最低高度为 $h$。若存在固定平面向量 $p,q$，使每个高度 $z>h$ 的水平截面都关于 $p+zq$ 中心对称，则有非零线性泛函取得奇数个不同的值。高度 $h$ 处的点集可以任取。若底层投影失去对称性，[定理 17](Exceptions.tex)比较互为相反数的两个竖直系数，其中一个恰好产生一次接触，另一个不产生接触。[Lean 证明](extreme/lean/AffineCentres.lean)涵盖整个定理。

**平面外至多四点。** [定理 19](Exceptions.tex)给出另一个充分条件，只需某个平面包含除至多四点之外的全部点。排除两平面情形后，假想反例只剩层大小依次为 $2,1,n-4,1$ 的情况，允许反向排列。引理 18 迫使两点层的线段与两个单点层的连线相交，于是仍可用两个平面覆盖。这是纸笔证明，[Lean](extreme/lean/OppositeTilts.lean)核验其中的标量接触论证。

**定理 16 适用于任意至多十一点的非空三维点集。** 这样的点集一定有奇数标量投影。若存在所有标量投影的取值数都为偶数的空间点集，它至少有十二点。

[第 19 至 22 节](TenPoints.tex)先用 [Kalmanovich 和 Nivasch 的六直线定理](https://arxiv.org/abs/2610.38864v1)得到已知的十点下界。若恰有十点，沿每个割线方向都恰占八条平行线。由于点对共 45 个，必有三点共线。沿该直线投影后得到八点，其中一点代表原来的三点。按过该点的直线分类，只剩两种情形，均归约到四个平行层。第一种可找出奇数标量投影，第二种导致闵可夫斯基和的顶点数既至多为五又至少为六。证明使用平行**平面**的占用数为偶数这一条件，未解决[仅要求平行直线占用数为偶数的问题](https://arxiv.org/abs/2612.11566v1)。

定理 16 是纸笔证明。[三个 Lean 模块](ten/lean/)共有四项公理检查，分别核验层大小限制、标量接触计数和给定支撑资料后的五顶点上界。如何从空间配置推出这些前提仍用纸笔证明。

设 $P\subset\mathbb R^2$ 与 $K\subset\mathbb R$ 为非空有限集。奇数投影指某一非零线性泛函在 $P\times K$ 上的**不同取值数**为奇数，每个值对应一个被占用的平行平面。[Kalmanovich 与 Nivasch 的构造](https://arxiv.org/abs/2612.11566v1)按高度缩放底面，统计占用的平行直线。本稿研究底面不变的堆叠，包括他们给出的八点底面。

记 $M$ 为 $P$ 中能由三个不同高度作仿射映射得到的共线三元组方向集，$A$ 为 $P$ 中非常数三项等差数列方向集。定理 1 证明 $|M|\le1$ 或 $|M\cup A|\le2$ 时必有奇数投影。若高度中已有三项等差数列，后一条件可写成 $|M|\le2$。

定理 3 给出平面刻画。对有限非共线的 $P$，先按有序点对统计每一个非零位移向量的重数，再将重数为奇数的向量所对应的方向组成 $D$。则 $|D\cup A|\le2$ 当且仅当 $P$ 中心对称且全在经过对称中心的两条直线上。若堆叠没有奇数投影，剪切论证迫使 $D\subseteq M$。按上述刻画，定理 1 的第二种情形随即给出矛盾。

**任意平面底面。** 取非零平面线性泛函 $L$，令 $X$ 为所有 $L(P)$ 的差在子域 $F$ 上张成的空间。设 $k$ 与 $k+st$ 是两个不同高度，除 $k+st$ 这一层外各高度都在 $k+sF$ 中。若没有奇数投影，则 $X\ne0$，且 $t$ 在 $F$ 上代数，次数整除 $\dim_F X$。[定理 5 与推论 6](Field.tex)还给出不同层底面不相同时的判据。纸笔部分刻画归一化高度差生成的域，并得到直接作用在平面差空间上的包含关系。

[定理 7](Embedded.tex)按归一化高度差在指定复嵌入下的绝对值给无序高度对排序。若并列，再按原来的绝对差排序。最小值由奇数个无序对取得时就有奇数投影。特别地，任意底面都可用等差数列作高度。[高度 Lean 包](checks/Heights.zip)含 12 个模块、38 项公理审计。[精确例算](FieldExamples.py)在 $\mathbb Q(\sqrt2,\sqrt3)$ 中核验第 5 至 7 节的例子。

**相邻间距。** [定理 8](Consecutive.tex) 允许任意非空有限底面。若各相邻间距都不小于 $s>0$，只需某种不超过 $2s$ 的相邻间距出现奇数次，或每种超过 $2s$ 的相邻间距分别出现偶数次。特别地，所有相邻间距都在 $[s,2s]$ 中即可。[恒等式](lean/Multiplicity.lean)对每条投影纤维的连续点对计数。[引理 9](lean/PulseSpace.lean)旋转方向使投影取到指定内点值，另可处理高度 $0,1,2,3,6,7$。对第 4 节的十二点底面，这些高度匹配了全部三种共线方向，而 $x+11y+6k$ 恰有 45 个取值。另见 [Lean 推论](lean/DenseStack.lean)。

[Lean 两方向证明](lean/TwoDirections.lean)覆盖**全部**共线三元组至多两种方向的底面及任意非空有限高度。[差比判据](lean/StackRatio.lean)另证至少两个高度时 $|M|\le1$ 的情形。完整的平面刻画、$|M\cup A|\le2$ 的放宽与高维乘积推论均为纸笔证明。任意三维点集仍未解决。

[第 10 至 18 节](FourHeights.tex)允许各层不同，给出三个结论。

* 两个平面能覆盖的任意非空有限点集都有奇数投影，允许两平面相交。特别地，只要除至多三点外都在一个平面上就成立。文中的 36 点例子共有 630 个点对，确定 109 个方向，没有只出现一次的方向。
* 四个平行层的两个端层各只有一点时，反例至少要有一种排列方向，使三个相邻间距 $a,b,c$ 满足 $a<b<a+c$。取第一个内层凸包的任意一条边，以这条边上该层点的差向量在有理数域上的秩为 $d$，则 $(b/a)^{2d}$ 必为整数。例如间距为 $3,4,3$ 时，无论内层如何选点都有奇数投影。
* 若两端仍各只有一点，且每个内层都只含自身凸包的顶点，则任意间距都成立。首次接触把间距比缩小至 $2$ 与 $\sqrt2$。对后者，第二次接触迫使归一化坐标下一条支撑边所在的直线通过原点，与首次接触的严格比较矛盾。

[两平面](swing/lean/ThreeAway.lean)、[中央长间距](swing/lean/LongMiddle.lean) $b\ge a+c$ 和[宽度限制](swing/lean/Wide.lean)已有 Lean 证明。算术条件和凸位置定理是纸笔结论。Lean 另验了[排除分母](contact/lean/Iterate.lean)及[第二次接触](contact/lean/SecondContact.lean)的条件推导，后者假设对顶关系对称、各斜率计数为偶数、投影高度公式成立，并给定两个方向的极值资料。几何上如何得到这些资料仍用纸笔证明。

在仓库根目录使用 Python 3.10 或更新版本。第一条命令复算第 4 节例子，并在四乘四网格的 65,345 个非共线子集上核对定理 3。两条件各有 211 个满足者，逐集相符。第三条核对第 9 节例子和恒等式的 80,325 个小输入。第四条核对[平面](checks/Planar.zip)、[高度](checks/Heights.zip)、[连续点对](checks/Consecutive.zip)三个包中的 55 个模块与 128 项公理检查。新增的[不同层](swing/checks/Swing.zip)和[接触](contact/checks/Contact.zip)两包分别有 21 个模块、38 项检查与 5 个模块、15 项检查。为避开同名模块，第一包公开源码把 `Turn` 改名为 `FirstTurn`。核验脚本逐项比对改名和一处导入。计入[小点集](ten/checks/)和[端层](extreme/checks/Extreme.zip)证明，共 89 个模块、193 项公理检查。各条 `--replay` 命令分别从源码重编一组。

~~~sh
python -B paper/odd-projections/examples.py --grid
python -B paper/odd-projections/FieldExamples.py
python -B paper/odd-projections/Consecutive.py
python -B paper/odd-projections/verify.py
python -B paper/odd-projections/FourHeights.py
python -B paper/odd-projections/swing/verify.py
python -B paper/odd-projections/contact/verify.py
python -B paper/odd-projections/ten/verify.py
python -B paper/odd-projections/extreme/verify.py
lake build OddProjection LayersSweep Contacts SmallSpatial ReflectedLayers
lake env python -B paper/odd-projections/verify.py --replay
lake env python -B paper/odd-projections/swing/verify.py --replay
lake env python -B paper/odd-projections/contact/verify.py --replay
lake env python -B paper/odd-projections/ten/verify.py --replay
lake env python -B paper/odd-projections/extreme/verify.py --replay
~~~

2026-12-26 初稿含前四节。同日修订加入第 5 至 7 节的高度条件，并首次作为预印本公开。同日首次修订加入第 8 至 9 节的相邻间距判据和 Lean 证明，第二次修订加入第 10 至 18 节的两平面和四层结论。第三次修订同日加入第 19 至 22 节的一般规模下界。第四次修订同日新增第 23 至 25 节的任意端层与平面外四点结果。OpenAI Codex 协助数学研究、写作与核验。本稿未经同行评审。
