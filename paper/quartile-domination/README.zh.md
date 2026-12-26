# 用度数的最大重数估计二重支配数

lfalive · 2026-12-26 第五次修订 · [首次公开预印本 2026-12-20](https://github.com/lfalive/math-papers/blob/269a381e90c3f27cdc4302474dbe628e3a67ccf9/paper/quartile-domination/paper.pdf) · [版本记录](../../VERSIONS.md#quartile-domination)

[英文论文](paper.pdf) · [LaTeX 源码](paper.tex) · [English](README.md) · [引用信息](CITATION.cff)

给定 $n>2$ 个顶点的有限连通简单图。选取尽可能少的顶点，使每个未选点至少有两个邻点入选。最小的入选点数记为 $\gamma_2$。令 $a$ 为度数至多为二的顶点数，$m$ 为同一种度数出现的最多次数。

## $n\le56m$ 时的改进界

[定理 28](Narrow.tex)加强第 19 节与附录 C 的估计。对最小度至少三的任意有限简单图，

$$
n\le56m \quad\Longrightarrow\quad 10^6\gamma_2\le15997117m.
$$

第一四分位度数为 15 的反例必须满足最小度至少三、$50.338m<n\le52m$，并有超过 $0.796m$ 个三度点。当 $m$ 为 2、3、4 时，从三度到 15、14、7 度的每个度数都须各出现 $m$ 次。[Lean 证明](lean/Narrow389.lean)将三度邻点和四度邻点分开计费。低度行费用按一计，用[一根抽样](lean/QuotaMix389.lean)排除最后一个含低度点的情形。

$q=13$、$m\ge13$ 时，反例不能有低度点。这是附录 E.1 第一行费用界的算术推论。

[附录 E.4 的表格](lean/Through389.lean)给出图的阶数、低度点数及最大度数重数之间的关系。[两题归约](lean/Tightened389.lean)仍需证明 $5\le q\le15$ 的剩余情形。第 39 节中对小重数更强的限制是纸笔结论。

[ReplayRange.py](checks/ReplayRange.py)覆盖 242 个模块与 312 项公理检查，含此前计入的依赖。添加 `--only-range` 可只核验至 `Narrow389` 的 150 个模块、193 项检查。[RebuildQuotas.py](checks/RebuildQuotas.py)重新生成五张抽样表。[QuotaAudit.py](checks/QuotaAudit.py)另行核验 37 种插值情形、度数价格和阶数表常数。

## 结论

定理 1 给出

$$
\gamma_2 < a + 0.17541144\,n + 6.46792824\,m.
$$

将度数从小到大排列为 $d_1\le\cdots\le d_n$，令 $q=d_{\lceil n/4\rceil}$。若 $q\ge17$，利用 $n\le4((q-2)m+a)$ 和 $m\ge2$，可得

$$
\gamma_2 + 1\le m(q+a).
$$

这证明了 [Graffiti.pc 猜想 389a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) 中第一四分位度数至少为 17 的情形。当 4 整除 $n$ 时取原定义中的第 $n/4$ 项，其余情形采用[上取整约定](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture389a/)。该推论不覆盖一般的下取整版本。

## 低分位的结论

本次修订覆盖两版的 $q\le4$ 与 $q\ge16$。一般情形尚余 $5\le q\le15$。[定理 5](Cuts.tex)证明 $q\le3$，并用分组抽样核验 $q=4$ 的小重数。$m\ge3$ 时，最大割把第 4 档反例归约到 $a=0$、$n=8m$、$\gamma_2=4m$。

[定理 18、19 与推论 20](Anchor.tex)排除这种可能。对任意最小度至少为三的非空有限简单图，都有
$$
 n\le8m\quad\Longrightarrow\quad\gamma_2<3.997695m.
$$
有完美匹配时上界加强到 $\gamma_2<3.9974m$。先在每条匹配边的两端公平地选一点。若替换操作给被删点添了一个已选邻点，该点就只需另外一个邻点。采用最大匹配时，每个未匹配点独立抽签，额外费用至多 $0.07003$。对有低度点的图，取若干份高点诱导子图并在副本间恢复度数，得到逐度数的上界。第 5、6 档反例必须分别满足 $(n-a)/m>10.442$ 和 $(n-a)/m>12.9187$。

[第 11 节](Reserve.tex)、[引理 8](Extension.tex)和[定理 13](Marked.tex)讨论最小度至少三且 $2\gamma_2=n$ 的等号情形。任一最大割都有跨边完美匹配。记恰有两个跨边邻点的点数为 $w$，使图成为二分图所需最少删边数为 $\tau$，则 $812w\ge350n-2573m$ 且 $576\tau\ge303n-1942m$。

[定理 16 与推论 17](Secondary.tex)在最小度至少三、$n\le8m$ 且有完美匹配时给出独立的短环估计。无四边形时得到 $\gamma_2<3.9916m$。论证对完美匹配的边再做一次匹配。

## 第 16 档的证明

[定理 10 和推论 11](Pairs.tex)证明了两种四分位约定下的 $q=16$。更一般地，对任意最小度至少为三的非空有限简单图，即使图不连通，也有

$$
n\le56m \quad\Longrightarrow\quad \gamma_2<15.999m.
$$

在初选集上可以用 $h-1$ 个外部点换掉树分支上的 $h$ 个点。[定理 9](Trees.tex)与[费用估计](TreeCosts.tex)把 $q=17$ 的界加强到 $\gamma_2<16.893m+1.513a$，给出 $9\le q\le15$ 的阶数限制，并处理第 16 档的 $a>0$ 情形。

当 $a=0$ 时，先最小化势函数确定必选顶点，再给一个二分子图的边分配分数权重并随机取整，对每条边的两端使用互补随机标签。[第 18 节](PairCosts.tex)控制邻点之间的相关性，[第 19 节](PairTotal.tex)合并费用期望。[附录](TreeRoots.tex)另用固定大小的样本和两个指定根复验 $m=2,3$ 的情形。

[推论 12](LowCosts.tex)把每个低度点的费用改为一。$q=15$ 的反例必须有 $a=0$ 且 $50.33m<n\le52m$。$q=14$ 时须 $(n-a)/m>44.67$，若 $m\ge4$ 还须 $a=0$。$q=17$ 时进一步得到 $\gamma_2<16.702m+1.528a$。

## 第 15 档对短环的限制

把至少含一个度数不超过 17 的顶点的三角形，以及有一对对角顶点度数都不超过 17 的四边形的总数记作 $c_*$。[定理 14 与推论 15](ShortCycles.tex)说明，若最小度至少三且 $n\le52m$，则 $\gamma_2<14.9438m+0.0262c_*$。第 15 档反例因此须有 $c_*>281m/131$。特别地，围长至少五的图都已排除。带权版本还允许很多环共用一条被删的有向边。

[定理 21](Triangle.tex)允许任意数量的三角形。只计上述四边形，记数目为 $c_4$，则 $\gamma_2<14.969m+0.023232c_4$，故须有 $c_4>4m/3$。若一条边位于两个指定短环中且其中至少一个是四边形，则标记两端。记不同标记点数为 $b'$。[定理 22](Sparse.tex)给出 $\gamma_2<14.99295m+0.352b'$。反例须有 $b'>m/50$ 和 $\sum_e(t_e-1)_+>97m/1000$，其中 $t_e$ 为经过边 $e$ 的指定短环数。

[定理 23](Few.tex)列出第 5 至 15 档的低度点数上界。[推论 24](Three.tex)进一步将第 15 档重数二时限制到 104 阶，重数三时限制到 153 至 156 阶。原版要求 $4\mid n$，所以这两种重数各余一阶，分别为 104 与 156。第 14 档 $m\ge3$、第 13 档 $m\ge14$ 时还须 $a=0$。一般情形仍未解决。

可核实的首份 PDF 与首次公开预印本均为 2026-12-20。更早的初稿日期未核实。[2026-12-26 第一次修订](https://github.com/lfalive/math-papers/blob/cf48cf0ee1c695b173a2e766fdf6f0c55a7e749d/paper/quartile-domination/paper.pdf)首次加入定理 5、9、10、13、14、16、18、19、21、22、23、引理 8 和推论 11、12、15、17、20、24。定理 1、推论 2 和引理 3、4 编号保留。同日[第二次修订](https://github.com/lfalive/math-papers/blob/e3df0d0272cf402e58650ec958ff1487766eb857/paper/quartile-domination/paper.pdf)加入定理 25 和推论 2 的完整 Lean 证明。[第三次修订](https://github.com/lfalive/math-papers/blob/e7a40a39cffe6ce8b7181ac4af2374ac447d9b84/paper/quartile-domination/paper.pdf)加入定理 26，并给出定理 10 和推论 11 的完整 Lean 证明。[第四次修订](https://github.com/lfalive/math-papers/blob/ecdaf256e2b3617e54c60ab8803434a3d5c4a92c/paper/quartile-domination/paper.pdf)加入定理 27 和第四档的完整 Lean 证明。第五次修订加入定理 28 的度数缺额估计及附录 E.4 的阶数表。

## 第四档的完整 Lean 证明

[附录 D 定理 27](Grid4.tex)同时覆盖两种分位约定的 $q=4$。[入口定理](lean/Fourth389.lean)是 `WoW389.four`，适用于顶点数大于二且第一四分位度数为四的任意有限连通简单图，对 $m$ 和 $a$ 无额外限制。

* 最小度至少三且有完美匹配时，[逐度数价格](lean/Anchor389.lean)给出 $n\le8m$ 时的 $10^{10}\gamma_2\le39973777303m$。优先级核算采用 160 个区间、371 种行型及 16,481 项有序端点比较。系数 $3.9973777303$ 略大于定理 18 的系数。结合[最大割](lean/Tight389.lean)和[跨割匹配](lean/Match389.lean)即可覆盖 $a=0$ 或 $m\ge3$。
* 对 $m=2$ 且 $a>0$ 的情况，[预先选入至多两个低度点](lean/Approach389.lean)，其中包括所有叶。另取零个、两个或三个根，将其余点按与各根的邻接关系分类。[数据表](checks/four/Profiles4.jsonl)由 395 项扩充为 578 个有序型。[内核检验](lean/Lookup389.lean)覆盖参数范围和整数不等式。[独立核算](checks/four/Audit4.py)复查全部 578 项与 507,615 个类内邻点数向量，不使用浮点余量。
* [Combined389.lean](lean/Combined389.lean)把两道题都归约到 $5\le q\le15$。`WoW389.upper_of_middle` 和 `WoW389.original_of_middle` 仍以这一范围的结论为前提。

[复编脚本](checks/Replay4.py)覆盖 226 个模块、276 项公理检查。添加 `--only-four` 可只复编至 `Fourth389` 的 141 模块、169 项检查。两个最大的端点检验各可能占用超过 5 GB，建议串行运行。[Rebuild4.py](checks/four/Rebuild4.py)在临时目录重新生成并比对 44 个模块。生成器需要 Python 3.11 或更新版本。[Examples4.py](checks/four/Examples4.py)复核 D.2 中的六行例算和 D.1 中的端点检验次数。

## 第十六档及以上的完整 Lean 证明

[附录 C 定理 26](Grid16.tex)对最小度至少三、$n\le56m$ 的任意有限简单图证明 $10^6\gamma_2\le15998486m$。结合[反例须有 $a=0$](lean/Exact389.lean)的结论，排除第十六档的所有重数。[Sixteen389.lean](lean/Sixteen389.lean) 给出 `WoW389.Lottery.fiftySix`、`WoW389.sixteen` 和 `WoW389.large16`。

[离散优先级](lean/Depth389.lean)得到与第 14 节相同的[树交换费用](lean/Tree389.lean)。[取整](lean/Birk389.lean)为每个顶点分配两个位置，每条边使用同一套[联合抽样规则](lean/PairLaw389.lean)。[整数递推](lean/DP389.lean)及其[正确性证明](lean/WitnessDP389.lean)用 7,479 个状态核验 728 个初始配置。[可选生成器](checks/trees/Rebuild16.py)需要 Python 3.11 或更高版本，生成结果由 Lean 内核验证，无须假定脚本本身正确。[空目录重编](checks/Replay16.py)计入[独立抽样门槛](lean/Iid389.lean)、附录 B 和[剩余情形归约](lean/Reduced389.lean)，共 149 个模块、175 项公理检查。第四档由附录 D 另行覆盖。

### 第十七档及以上

[附录 B 定理 25](Grid17.tex) 适用于最小度至少三、$n\le60m$ 的任意非空有限简单图，无须连通。结论为 $100000\gamma_2<1699782m$。若 $q=17$ 有反例，由[定量抽样](lean/LastFixed389.lean)知 $a=0$，再由度数计数得 $n\le60m$。[Lean 定理](lean/Seventeen389.lean)因此排除所有重数。较强的纸笔系数并非这条证明的前提。

证明用 700 个标签、57 个门槛，每点指定一个可能例外的邻点。[整数幂比较](lean/Tangent389.lean)使各项可按度数合并。[Steps389.lean](lean/Steps389.lean) 给出各行证书，[Window389.lean](lean/Window389.lean) 汇总结论。定理所需的数值比较均由内核核验。[可选生成器](checks/Rebuild17.py)能重现全部 57 张表。[空目录复编](checks/Replay17.py)覆盖该证明及其全部本地依赖，共 67 个模块、75 项公理检查，均只涉及标准公理。

## 删点时如何允许一个例外

独立抽样后，有些未选点恰好只有一个邻点入选。把各自可以补选的点组成集合，用超图横截集界估计能共用多少个补点。按随机标签从大到小尝试删除初选点时，允许一个指定邻点失去唯一的入选邻点，并从删除得分中预扣补回它的代价。即使得分不具有单调性，引理 4 仍给出条件相关性估计。第 5 节再把每次只允许一个例外所带来的收益转成可以按度数求和的界。

## 核验范围

在仓库根目录使用 Python 3.10 或更高版本并开启断言。Lean 使用仓库固定的工具链与 Mathlib 缓存。

~~~sh
python paper/quartile-domination/checks/bound.py
python -B paper/quartile-domination/checks/cuts/replay.py
python -B paper/quartile-domination/checks/trees/Verify16.py
python -B paper/quartile-domination/checks/trees/VerifyPairs16.py
python -B paper/quartile-domination/checks/trees/Neighbourhoods.py
python -B paper/quartile-domination/checks/trees/Verify15.py
python -B paper/quartile-domination/checks/trees/VerifyGirth15.py
python -B paper/quartile-domination/checks/trees/ShortAudit.py
python -B paper/quartile-domination/checks/trees/VerifySecondary4.py
python -B paper/quartile-domination/checks/trees/VerifyRows4.py
python -B paper/quartile-domination/checks/trees/CycleAudit.py
python -B paper/quartile-domination/checks/trees/VerifyAnchor4.py
python -B paper/quartile-domination/checks/trees/AnchorAudit.py
python -B paper/quartile-domination/checks/trees/Unmatched.py
python -B paper/quartile-domination/checks/trees/VerifyTriangle15.py
python -B paper/quartile-domination/checks/trees/TriangleAudit.py
python -B paper/quartile-domination/checks/trees/TrianglePrices.py
python -B paper/quartile-domination/checks/trees/VerifySparse15.py
python -B paper/quartile-domination/checks/trees/SparseAudit.py
python -B paper/quartile-domination/checks/trees/VerifyFewRoots.py
python -B paper/quartile-domination/checks/trees/FewTable.py
python -B paper/quartile-domination/checks/trees/VerifyThreeRoots.py
python -B paper/quartile-domination/checks/Rebuild17.py
python -B paper/quartile-domination/checks/trees/Rebuild16.py
python -B paper/quartile-domination/checks/four/Rebuild4.py
python -B paper/quartile-domination/checks/four/Audit4.py
python -B paper/quartile-domination/checks/four/Examples4.py
python -B paper/quartile-domination/checks/RebuildQuotas.py
python -B paper/quartile-domination/checks/QuotaAudit.py
lake env python -B paper/quartile-domination/checks/ReplayRange.py --replay
lake build QuartileDomination
lake env lean paper/quartile-domination/checks/Check.lean
~~~

- [完美匹配](checks/trees/VerifyAnchor4.py)按[参数表](checks/trees/Anchor4.json)检查 371 种行型和 14,911 个边配置。[独立复算](checks/trees/AnchorAudit.py)展开 15,461 种带类型的行。[未匹配点](checks/trees/Unmatched.py)另验 13,357 个混合边配置和两档阶数限制。第 28 至 31 节为纸笔证明加精确算术。
- [四边形定价](checks/trees/TrianglePrices.py)和[二元多项式](checks/trees/TriangleAudit.py)检查 7,808 个活跃行、578 个协方差式与 88,046 个其他行。[重叠费用](checks/trees/SparseAudit.py)检查 1,026 个活跃行、19,828 个标记行和 691,186 个普通行。[表格归约](checks/trees/FewTable.py)与[指定根抽样](checks/trees/VerifyFewRoots.py)按[81 类剖面](checks/trees/FewRoots.json)核验低度点数上界。[三根抽样](checks/trees/VerifyThreeRoots.py)另验[527 类剖面](checks/trees/ThreeRoots.json)。定理 21 至 23 与推论 24 为纸笔证明加精确算术。
- [Large389](lean/Large389.lean) 以另一套估计证明 $q\ge18$ 的情形，使用 50 种标号，最后按 $n=62m$ 和 $n=63m$ 分段。[Exact389](lean/Exact389.lean) 证明 $q=17,m=2$，并给出 $q=15,16,17$ 时反例的必要条件，特别是后两档均须 $a=0$。这两份证明均不依赖外部数值表。
- [Small389](lean/Small389.lean) 证明 $q\le3$。[Tight389](lean/Tight389.lean) 证明 $q=4,m\ge3$ 的等号条件和等号情形下的跨边度严格界。两个文件及三个依赖共审计 9 项声明。
- [第二次匹配](checks/trees/VerifySecondary4.py)、[局部条件](checks/trees/VerifyRows4.py)、[逐一枚举硬币结果](checks/trees/CycleAudit.py)以[树分支新权重](checks/trees/Weights4.txt)核验第 25 至 27 节的数值。匹配和抽样论证是纸笔证明。
- [条件抽样](checks/trees/VerifyGirth15.py)和[独立复算](checks/trees/ShortAudit.py)逐一核对 985 个活跃点配置与 89,445 个其余点配置。后者按度数分别保留额外费用。图论和条件独立性使用纸笔论证。
- [Match389](lean/Match389.lean) 核验点覆盖、匹配和完美匹配的四项声明。[标记行核验](checks/cuts/VerifyMarked4.py)对两组参数各检查 2307 条局部不等式。标记行计数采用纸笔论证。
- [Extend389](lean/Extend389.lean) 另核对引理 8、三度邻点限制和 $3n/8$ 界三项声明。
- [树分支核验](checks/trees/Verify16.py) 检查 1,885 个局部行型、[积分权重](checks/trees/Weights16.txt)、证明所用的固定样本大小及[九种两根方案](checks/trees/Root16.json)。换点、概率不等式和归约至有限行型使用纸笔证明。
- [相关抽样核验](checks/trees/VerifyPairs16.py) 检查费用差分、取整收益与最终系数。[独立子集展开](checks/trees/Neighbourhoods.py) 对 1,447 个带标记图直接复算两个概率多项式。第 16 至 19 节以纸笔与精确算术得到比附录 C 更小的系数。附录 C 已在 Lean 中证明定理 10 和推论 11。附录 E 的系数进一步优于上述两者。
- [低度点费用](checks/trees/Verify15.py) 检查推论 12 的系数及 108 阶图的一根抽样。
- [割与分组核验](checks/cuts/replay.py) 依次检查 $m=2,3,4,5$ 的全部配置覆盖、分组抽样及 2611 条有理价格不等式，无需求解器。换点引理、名额再分配和概率估计使用纸笔证明，定理 5 尚未整体形式化。
- [bound.py](checks/bound.py) 检查 211 个网格点和 83,767 组度数情形，包括网格最右端的单独检验。程序用浮点对数提出整数候选，再用整数不等式独立复验。全部接受条件使用整数或分数，无需参数表或求解器。
- [QuartileDomination.lean](lean/QuartileDomination.lean) 核验有限加权协方差、分层和中心条件平均、指数估计以及最后的整数推论。
- [Check.lean](checks/Check.lean) 合并条件平均不等式，并在给定小数系数上界与度数计数的前提下推出四分位结论。共输出七项声明的公理依赖。
- 图上的选点构造、删除过程中保留的条件、概率输入、超图横截集引理和级数尾界均有纸笔证明。图上的线性界尚未完整形式化。

OpenAI Codex 协助了数学推导、写作和核验。本稿未经同行评审。
