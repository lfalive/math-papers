# 指定行和的 Sidon 配对选择

lfalive · 研究预印本 · [初版 2026-12-19](https://github.com/lfalive/math-papers/blob/3131acd53280de642f76a65be00b727701c599fa/paper/sidon-pairs/paper.pdf) · [v2 2026-12-20](https://github.com/lfalive/math-papers/blob/fd854748c82ce4d2495a01a425afc18234b65f6d/paper/sidon-pairs/paper.pdf) · [v3 2026-12-26](https://github.com/lfalive/math-papers/blob/25dc1ff66065e4825174b8f8cdf7b82e1fd06e08/paper/sidon-pairs/paper.pdf) · [v4 2026-12-26](https://github.com/lfalive/math-papers/blob/ca278fa05a8e5707a0d1e3a035c9009766c30730/paper/sidon-pairs/paper.pdf) · [v5 2026-12-27](https://github.com/lfalive/math-papers/blob/1019d4091fcd4c063d781c2580c737f76f81e0bb/paper/sidon-pairs/paper.pdf) · [v6 2026-12-27](https://github.com/lfalive/math-papers/blob/4ca7c227ec45bfae76ff2ff481f8bb5ca062fb26/paper/sidon-pairs/paper.pdf) · [v7 2026-12-27](https://github.com/lfalive/math-papers/blob/48107ab74ea60d807ac40e38b72338c2893b83b1/paper/sidon-pairs/paper.pdf) · [v8 2026-12-30](https://github.com/lfalive/math-papers/blob/b138e6143125d24b3af417a927526a116e382d57/paper/sidon-pairs/paper.pdf) · [v9 2026-12-30](https://github.com/lfalive/math-papers/blob/87d01fe7bb65c8c3123802079aa6eb4c7954c9f6/paper/sidon-pairs/paper.pdf) · [v10 2026-12-30](https://github.com/lfalive/math-papers/blob/a9ce0ab090b0b9dff98ecd994714ef2a9803bc7d/paper/sidon-pairs/paper.pdf) · [v11 PDF](https://github.com/lfalive/math-papers/blob/8cd3612d18fd1e31612d11a36ca79e2558e2fc5a/paper/sidon-pairs/paper.pdf) · [版本记录](../../VERSIONS.md#sidon-pairs)

可核实的首稿与首份公开预印本均为 2026 年 12 月 19 日。更早初稿日期未核实。

[英文论文](paper.pdf) · [LaTeX 源码](paper.tex) · [English](README.md) · [引用信息](CITATION.cff)

给定互异整数 $t_1,\ldots,t_k$，第 $i$ 行从候选表 $A_i$ 中选出 $x_i$，同时取 $x_i$ 和 $t_i-x_i$。要求全部 $2k$ 个端点互异，任意两个端点的和都能唯一确定这两个位置。允许一个端点重复相加，也要检查跨列的和。例如选 $(1,10)$ 和 $(3,12)$ 时，两列各自都满足 Sidon 条件，但 $1+12=3+10$，整组不合格。

## 任意指定目标

**第九版新增，2026 年 12 月 30 日。** [定理 13](paper.pdf#page=90) 处理至多 $k$ 个互异整数目标，允许不同表任意重叠，不预先固定数对。固定任意 $\varepsilon>0$，当 $k$ 足够大时，每张表有

$$
 k^{31/11+\varepsilon}
$$

个不同整数即可。幂指数的极限值较定理 11 降低 $1/187$。这是充分条件，未给出有效起点，也未证明每个实际目标都有足够多的素数对。

[推论 14](paper.pdf#page=109) 允许预先固定至多 $k^{7/11}$ 行。固定端点须共同满足 Sidon 条件，任意两个固定端点之和（含自加）不能等于未固定目标。只要求未固定行满足上述表长。第 G20–G22 页新增的概率估计为纸笔证明。

[补篇 G](Grouped.tex) 于 2026 年 12 月 30 日成稿并首次公开。用两个辅助投影分组，各组的平移由组号的数位线性确定。[同时统计多条等式](paper.pdf#page=101)后，把混合进位等式逐条分给参与行，确保每行只分到常数条。保护例外目标后给每个普通行保留一张小表，[逆序贪心选择](paper.pdf#page=108)避开剩余等式。

新加入的三个 Lean 模块核验[升维数字向量不共线](lean/CarryLift.lean)、[用列向量集合限制等式数](lean/CarryProfile.lean)与[最后的贪心选取](lean/CarryGreedy.lean)，各有明确前提。[复核脚本](checks/ReplayGrouped.py) 核查十项公理依赖。定理 13 的联合矩估计、秩三多项式计数、随机选取和势函数推导为纸笔证明。

**第八版新增，2026 年 12 月 30 日。** [定理 11](paper.pdf#page=82) 处理至多 $k$ 个互异目标，不预先固定数对。对充分大的 $k$，每张表有

$$
k^{48/17}\exp(C\sqrt{\log k})
$$

个互异整数即足够。与定理 10 相比，幂指数降低 $1/102$。两者都没有给出显式起点。把这一结论用于素数配对，仍需逐行证明有足够多的合法素数对。

[补充材料 C](Carry.tex) 初稿写于 12 月 29 日。它对不同的行设定不同舍入误差。两个同型和的标签出现非零进位时，四个位置都必须来自放宽误差的行。[引理 12](paper.pdf#page=83) 给出两项明确的排除条件，满足条件时，同一混合进位至多对应十二个平移。再用[部分 Freiman 映射的矩估计](https://github.com/lfalive/math-papers/blob/bc2045b8911a7d44a4bd115373b2452c06c3df78/paper/freiman-lists/paper.pdf#page=17)，分别在两列独立检验余下的可能性。

### 十二平移引理的核验

[消元](lean/CarryElim.lean)、[Frobenius 坐标](lean/CarrySplit.lean)、[迹](lean/CarryTrace.lean)、[射影类](lean/CarryClasses.lean) 和[循环群构造](lean/CarryCyclic.lean) 在 Lean 中对任意素数证明引理 12，最终定理是 `SingerCarry.singer_carry`。[复核脚本](checks/ReplayCarry.py) 检查 20 项公理依赖。第 C4–C8 页的两个随机映射、例外行计数及定理 11 的收尾为纸笔证明。

~~~sh
lake env python -B paper/sidon-pairs/checks/ReplayGrouped.py --replay
lake env python -B paper/sidon-pairs/checks/ReplayCarry.py --replay
~~~

### 允许预先固定数对的情形

**2026 年 12 月 27 日第五版新增。** [定理 10](paper.pdf#page=30)处理充分大的 $k$ 和一批至多 $k$ 个互异目标。令 $L=\log k$。没有固定行时，每表只需 $m_0=\lceil C k^{17/6}L^{1/6}\rceil$ 个不同整数。无需直径、能量或差重数限制，常数 $C$ 和起点尚未具体给出。

已固定 $b\le k/L^2$ 对时，固定端点须互异且共同满足 Sidon 条件，任意两个固定端点的和（含自加）都不能等于未选目标。其余每行只需至少

$$
m=\left\lceil C\max\{k^{17/6}L^{1/6},k^{5/2}\sqrt b\}\right\rceil
$$

个不同整数。$b\le k^{2/3}L^{1/3}$ 时 $m=m_0$。若表长 $m'\ge m$，每次删去各自由行的已用项，至少可得到 $m'-m+1$ 套逐行不重用选项的选择。

[第 21 至 28 节](Singer.tex)用一个圆周容纳 [Singer 差集](https://doi.org/10.1090/S0002-9947-1938-1501951-4)和第 10 节的常数阶循环群。固定单行中心与离散解码后，向相反方向平移两个标签，使该行任意两项的命中事件独立。选择例外行时，两组指数势函数分别控制每个保留行的累计费用及未来每个提议的单步费用。

[定理 5](paper.pdf#page=9) 和 [定理 6](paper.pdf#page=18) 随[第二版](https://github.com/lfalive/math-papers/blob/fd854748c82ce4d2495a01a425afc18234b65f6d/paper/sidon-pairs/paper.pdf#page=9)首次公开，采用抛物线和 [Haight–Ruzsa 标号](https://arxiv.org/pdf/1601.04146v1#page=3)。$b>k/L^2$ 时，定理 6 仍给出 $\lceil C(k^{17/6}+k^{5/2}\sqrt b)L^2\rceil$ 的充分表长。

### 定理 10 的核验

- [SingerProjection](lean/SingerProjection.lean)核验给定中心和解码后的双误差均匀分布、不同圆弧检验的独立性、方差和下尾界。
- [SingerLabels](lean/SingerLabels.lean)在给定差集与类型条件下核验解码、离散平移的反向恢复、整数格估计、禁余数检验、差分离及误差小于 $1/4$ 时的稳定性。
- [SingerBudget](lean/SingerBudget.lean)在给定局部增量与转移条件下核验双势函数递推及未来费用的数值界。
- 有限域构造、参数选择、禁用等式计数、局部假设在本题中的验证和局部引理应用均为纸笔证明。[Hulak、Ramos 与 de Queiroz](https://arxiv.org/abs/2605.03274v2)另有 Singer 差集的形式化。本稿三份源码只依赖 Mathlib。

[复核脚本](checks/ReplaySinger.py)按锁定工具链重编三个模块，检查 16 项公理报告。

~~~sh
lake env python -B paper/sidon-pairs/checks/ReplaySinger.py --replay
~~~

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

固定 $\eta>0$。当 $m\ge k^{2+\eta}$ 时，取 $0<\delta<\min(\eta,1/4)$，第一式即可推出第二式。命题 4 给出反例。取 $k=4n$，对每个 $1\le m\le k^2/16$，可令各行共用一张能量至多为 $6m^2+128m^4/k^3$ 的表，再指定一批不同的正偶数，使一套解也选不出。这里确定的是单用能量条件的临界幂次。任意表的二次量级下界与定理 10 的充分界之间仍有差距。

## 没有隐含常数的有限上界

[定理 7 及其延拓证明](Insertion.tex)适用于任意一批 $m+1$ 个互异整数目标，允许整数表内出现负数。设 $c=\lfloor 2m/3\rfloor$，$h=m-c$。每行选择数严格大于

$$
F(h,c)=8m^3+4m^2+4m+1-2h(6c^2+7c+h+2)
$$

即可。比如一批 19 行时，每行 36,554 个选择就足够。先选 $c$ 行，再同时补入其余 $h+1$ 行。这里把[双尺问题中的反序系数](../paired-rulers/Blocks.tex)用在两列全部端点共同组成一个 Sidon 集的情形。每次插入都预留所有尚未处理的行和，由此还得到每个极小反例中各名次的表长限制。

[整数表定理](blocks/lean/TwinIntegral.lean)把任意有限整数表平移到自然数表。[统一界](blocks/lean/TwinOptimal.lean)采用[单行精简](blocks/lean/TwinDiscount.lean)和[两行互补](blocks/lean/TwinRebate.lean)后的同时插入证明。[反例名次判据](blocks/lean/TwinImproved.lean)在自然数表上形式化。新增[复核入口](blocks/checks/Replay.py)使用本目录的 25 个源码文件和[双尺论文](../paired-rulers/lean)的 14 个共用文件，共 39 模块、82 项公理核查。

## 补充材料 S · 素数配对的有限候选表

[补充材料 S](paper.pdf#page=39) 初稿写于 12 月 20 日，21 日和 26 日修订，随 12 月 26 日第四版首次公开。[正文](finite/checks/PairBounds.tex)估计二行碰撞的总概率，以条件均值控制三行事件，另给出不具反射对称性的三平移估计。[中文推导和输入说明](finite/checks/README.md)列出使用的组合界、逐行数据及定点误差。

设 $N=2^k$。在 $[N,2N)$ 取互异偶数，每个偶数分拆为两个素数的和，较小的素数不超过 $N/2$。全部端点互异，所有无序两项和互异，包含自加。[有限估计](finite/checks/Whole.md)对 $k=16,17,18$ 分别允许任取 8、10、13 个目标。第六版[定理 S5](paper.pdf#page=69) 将三者提高到 **9、11、14 项**。使用[修剪后的完整端点表](finite/checks/Flag/Lower.md)独立抽取，三档的成功概率均至少为 $1/1000$。证明依赖已有逐行估计和三份新的有理数证书。

**2027 年 1 月 1 日第十一版新增。** [定理 S8](paper.pdf#page=124) 将第 16 档的任意批量保证从九项提高到**十项**。在 $[65536,131072)$ 内取十个互异偶数，逐行去掉含 3 的分拆及端点自加等于其他目标的分拆后，独立均匀抽取的合格概率至少为 0.002441578。十个目标都在同一非零模 3 类时，证明用到两行排名、两种卷积的大系数尾部矩以及有理数证书。

[定理 S9](paper.pdf#page=132) 进一步处理同档更大批量。下表按每种分布实际含有的无序目标集合数计覆盖率。对每一批满足条件的目标，独立抽取的合格概率下界为 $10^{-4}$，其中 $(10,2,0)$ 单独用完全匹配论证，采用较小的下界 $10^{-6}$。这些结果需要[外部计算](finite/checks/Ten/README.md)。八个 Lean 模块已核验部分计数与矩不等式，共 37 项公理报告。

| 目标数 | 已覆盖的分布 | 已覆盖的目标集合比例 |
| --- | --- | --- |
| 11 | 40/42 | ≥ 99.98648771% |
| 12 | 40/49 | ≥ 99.15150938% |
| 13 | 32/56 | ≥ 88.28705489% |

[定理 S10](paper.pdf#page=136) 另给完整 Lean 证明。第 16 至 19 档可分别任取 **6、7、9、10 项**，先按模 5 余数安排选取顺序，再选实际的素数对。[十六个 Lean 模块](finite/checks/Fifth/README.md)核验了全部 2,256 种分布及相应的素数表，共 51 项公理报告。新增 S56 至 S70 于 2027 年 1 月 1 日成稿并随第十一版首次公开。第 16 至 18 档仍缺任意取满档号项的证明。

在仓库根目录执行以下命令。除 Lean 外只用 Python 标准库。两项直接计数复核全部行长和部分见证行对，重算所有行对另须运行[说明](finite/checks/Ten/README.md)中的五个 GPU 程序。

~~~sh
python -B paper/sidon-pairs/finite/checks/SmallIncidence/Verify.py
python -B paper/sidon-pairs/finite/checks/Ten/CheckTen.py
python -B paper/sidon-pairs/finite/checks/Ten/CheckProfiles.py
python -B paper/sidon-pairs/finite/checks/Ten/CheckCross.py
python -B paper/sidon-pairs/finite/checks/Ten/Coverage.py
python -B paper/sidon-pairs/finite/checks/Ten/Direct.py
python -B paper/sidon-pairs/finite/checks/Ten/DirectCross.py
lake env python -B paper/sidon-pairs/finite/checks/Ten/Replay.py --replay --kernel
lake env python -B paper/sidon-pairs/finite/checks/Fifth/Replay.py --replay --kernel
~~~

**2026 年 12 月 30 日第十版新增。** [定理 S7](paper.pdf#page=112) 根据目标模 3 的余数分布处理第 16、17、18 档的较大批量，不要求目标集中在同一个短区间。例如第 18 档取 18 项时，两个非零余数类各不超过 11 项即可。若较多的一类有 12 项，另一类至少有 1 项也可。[完整表格](finite/checks/SmallIncidence/README.md)还列出这一批量的两种其他情形和另八组结果。

| 档位 | 目标个数 | 取表内最大批量时覆盖的分布 | 该批量已覆盖的目标集合占比 |
| --- | --- | --- | --- |
| 16 | 10–12 | 34/49 | ≥ 95.39535893% |
| 17 | 13–15 | 50/72 | ≥ 97.97364716% |
| 18 | 16–18 | 82/100 | ≥ 99.89233653% |

把两个非零类按数量从大到小排列，按每种分布中实际包含的目标集合数计算占比。对覆盖范围内的任一固定集合，逐行从修剪后的表中独立均匀取一对，成功概率至少为万分之一。[S44–S55](finite/checks/SmallIncidence/Residues.tex) 对最后三层按余数分布计算条件均值。该部分于 12 月 30 日成稿并首次公开。余数不受限制时仍用定理 S6 的全档批量。

[有理数复核](finite/checks/SmallIncidence/Verify.py) 仅用 Python 标准库，将 41 份证书用于 506 种分布，另有 1 种从已有保证插入一行得出。复核程序以逐行估计为输入，[说明](finite/checks/SmallIncidence/README.md)单列新增六个输入检查与旧版依赖。自仓库根目录运行下列命令，须启用断言。

~~~sh
python -B paper/sidon-pairs/finite/checks/SmallIncidence/Verify.py
lake env python -B paper/sidon-pairs/finite/checks/Replay.py --replay --checker
~~~

**2026 年 12 月 27 日第七版新增。** [定理 S6](paper.pdf#page=71) 通过计算失败时删去哪几行能恢复成功，证明下表所列批量均可同时分拆。[S33–S43](finite/checks/Flag/Repairs.tex) 给出推导。分离条件指非空目标集 $S$ 满足 $2\min S-\max S\ge3N/2$。均要求目标为互异偶数，不限制模 3 余数。

| 档 | 整档任取 | 满足分离条件 | 末段区间 | 末段任取 |
| ---: | ---: | ---: | --- | ---: |
| 16 | 9 | 10 | $[130048,131072)$ | 11 |
| 17 | 12 | 13 | $[260096,262144)$ | 14 |
| 18 | 15 | 16 | $[522240,524288)$ | 17 |

第 18 档最后 96 个偶数所在的 $[524096,524288)$ 中，**任取 18 项**均可同时分拆。18 项结论仅覆盖此区间。证明用到[素数支集与相位估计](finite/checks/Flag/Deletion.md)、[端点分离与小端表](finite/checks/Flag/Separated.md)及[直接两行计数](finite/checks/Flag/Window18.md)。旧版的逐行界和变换误差仍作输入。九份新增有理证书对相应规模的抽样给出至少万分之一的合格概率。

**2026 年 12 月 27 日第六版新增。** [定理 S4](paper.pdf#page=57) 证明在 $[524288,1048576)$ 中**任取 19 个互异偶数**均可同时分拆。每对素数的较小者不超过 $262144$。全部 38 个端点组成 Sidon 集。较小批量可先补到 19 项，再去掉多余的数对。

按项数从多到少记两个非零模 3 目标类的大小为 $A,B$，3 的倍数有 $C$ 个。第五版覆盖 19 项的 110 种分布中的 106 种。第六版补齐剩余四种。

- $(19,0,0)$ 的[证明](finite/checks/Flag/Selection.tex)把逐行加入前后的合格事件联系起来，先在端点变量上正交分解，再按行标集合上的调和次数分解。一份[有理数证书](finite/checks/Flag/slice.txt)证明按 S20 的规则修剪和独立均匀抽取，成功概率至少为 $1/10000$。
- $(18,0,1)$ 和 $(17,0,2)$ 用[不同的矩估计](finite/checks/Flag/Mixed.md)代入同一证书，得到同样下界。
- $(18,1,0)$ 中先把 18 个同余目标补到 19 个同余目标，选好后删一对，再加一对另一种颜色的端点。上述概率下界只用于前三种分布。

另有[独立的 18 行计算](finite/checks/Flag/README.md)。对同一非零余数类的 18 个目标，只按这 18 项进行修剪，独立抽取成功概率至少为 $1/1000$。

**2026 年 12 月 27 日第五版新增。** [定理 S3](paper.pdf#page=50) 在第 19 档全区间有效。同一非零模 3 余数类取 17 个目标，再取一个 3 的倍数，还可加入一个相反非零余数的目标。所有这样的批量都能同时分拆。[正文](finite/checks/Phase19.tex)和[中文推导](finite/checks/Phase19.md)用加权余弦系数控制三行等式的所有方向平均，再估计卷积受限时损失的立方和。

[第五版 S12](https://github.com/lfalive/math-papers/blob/1019d4091fcd4c063d781c2580c737f76f81e0bb/paper/sidon-pairs/paper.pdf#page=50) 中，18 项覆盖 100 种分布中的 99 种，19 项覆盖 110 种中的 106 种。第六版均已完整覆盖。各分布含有的批量数不同。

[S8–S11](paper.pdf#page=46) 保留第四版的分数与排名判据。固定其余目标，叠加安全预留素数 3 的方法后，余数 1 和 2 的所有无序 17 元子集中，未覆盖部分分别至多为十亿分之 13 和十亿分之 22。定理 S3 对这两种分布去掉了附加条件。

### 补充材料的复核

第七版下列三个命令核对九份有理证书。逐行输入单独计算，新增的两项显卡核验、两项 NumPy 检验与已有前提见[操作说明](finite/checks/README.md)。从仓库根目录运行

~~~sh
python -B paper/sidon-pairs/finite/checks/Flag/Deletion.py
python -B paper/sidon-pairs/finite/checks/Flag/Separated.py
python -B paper/sidon-pairs/finite/checks/Flag/Window18.py
~~~

第六版的四个检验程序只用 Python 标准库。在仓库根目录运行以下命令。

~~~sh
python -B paper/sidon-pairs/finite/checks/Flag/Check.py
python -B paper/sidon-pairs/finite/checks/Flag/Slice.py
python -B paper/sidon-pairs/finite/checks/Flag/Mixed.py
python -B paper/sidon-pairs/finite/checks/Flag/Lower.py
~~~

[Slice.py](finite/checks/Flag/Slice.py) 和 [Mixed.py](finite/checks/Flag/Mixed.py) 凭 330 个半正定矩阵块核查末步不等式，依赖前版逐行参数和 S18 的误差界。[Lower.py](finite/checks/Flag/Lower.py) 用[逐行参数](finite/checks/Small.md)和[整表估计](finite/checks/Whole.md)核查前三档。[RankFromScores.py](finite/checks/RankFromScores.py) 在两个非零余数类重算所有高分行对排名。它需要[操作说明](finite/checks/README.md)列出的显卡环境，直接采用已公开评分表的矩数据。

[十二个 Lean 模块](finite/lean/)核验矩估计、排名论证的若干引理和最后一对蓝端点的选择，共 62 项公理检查。第十版新增的 [Incidence](finite/lean/Incidence.lean) 核验 S53–S54 的两端计数和条件不等式。第七版新增的 [SliceExchange](finite/lean/SliceExchange.lean)、[DeletionCount](finite/lean/DeletionCount.lean) 和 [MomentExtension](finite/lean/MomentExtension.lean) 分别证明标量交换公式、成功删除的不等式和第一、第二矩的扩张因子。第六版新增的 [SliceHarmonic](finite/lean/SliceHarmonic.lean) 验证标量调和分解、正交性、Parseval 公式、嵌套与加入新标签的内积。端点投影、向量情形的合并、半正定约束与证书计算仍在 Lean 之外。[FourierPhase](finite/lean/FourierPhase.lean) 证明加权不等式及三个加倍位置的合并，[CubeLoss](finite/lean/CubeLoss.lean) 证明窗口、立方损失及交叉界。实际碰撞的对应、格点和与积分的比较、数值输入、变换误差和概率递推仍需纸笔推导或外部核验。

[操作说明](finite/checks/README.md)列出 Python 3.11 以上的复现命令。[PhaseRecursion](finite/checks/PhaseRecursion.py) 核查有理数折损、18 种红表组成与 684 个闭矩形。[PhaseAudit](finite/checks/PhaseAudit.py) 用[压缩列](finite/checks/PhaseInputs19.npz)、[权重](finite/checks/PhaseWeights19.npy)和原评分记录核查全部逐行不等式。它的可选实变换核查和[自相关复算](finite/checks/PhaseMomentsCPU.py)均用于浮点交叉检查，不能代替舍入分析。

[CPU 复核](finite/checks/Certified19.py)在 [174,763 行整数表](finite/checks/Scores19.tsv.gz)上用另一模数的整数卷积重算全部端点数，并从所列指标重算四张评分频数表。附加选项 `--moments` 在 8 行独立复核其余四个指标，加权定点分子仍作为输入。复算原始整档数据另需 NumPy、SciPy、支持 CUDA 的 PyTorch、NVRTC 和 64 位 Go。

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
