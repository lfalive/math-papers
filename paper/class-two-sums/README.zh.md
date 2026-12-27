# 类数为二的虚二次整数环中两个不可约元之和

[PDF](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [English](README.md) · [版本](../../VERSIONS.md#class-two-sums)

## 为什么要区分素元和不可约元

在 $\mathbb Z[\sqrt{-5}]$ 内，两个素元之和的范数一定是偶数。不可约元生成的主理想则可能是两个非主素理想的乘积。允许这类加数后，奇范数的目标也有可能分解。

**类数为二的虚二次整数环。** 若目标被每个范数为二的素理想整除，则可用无穷多对不可约元表示。论文在 $0<|z|\le\sqrt{X}/(\log X)^3$ 的范围内给出环带中的一致计数下界。证明复用判别式 $-35$ 情形的有限积分不等式，并给出适用于其他域的分布论证。

**回到 $\mathbb Z[\sqrt{-5}]$。** 上述定理覆盖全部偶范数常数项，对任意高阶系数都能把幂级数分成两个不可约级数之和。奇范数的逐点存在性仍待证明。在 $|z|\le Y$ 的圆盘内，至多有 $O(Y^{14/25}(\log Y)^{12})$ 个常数项可能对应无法分拆的级数。论文还估计多项式像中的例外数，并确定覆盖正比例目标时较小常数范数上限的最佳量级。对指定奇范数目标的筛法仍可能留下两个主素理想的乘积。

## 12 月 27 日修订

[第 10A 节](paper.pdf#page=47)对奇范数目标的筛法作了两项改进。这里 $X/2<Na,Nb\le X$。

* 在 $|z|\le\sqrt X/(\log X)^3$ 内，例外数为 $O(X^{7/25}(\log X)^{10})$。换回半径 $Y$ 后，指数由 $83/125$ 降至 $14/25$。新估计中 $(b)$ 的各素理想因子范数须大于 $X^{1/16}$。第 10 节保留门槛较高的 $X^{7/50}$ 版本。
* 对一个固定奇范数目标，若正向分布估计式 (15) 在无界尺度子列上达到 $2/3$ 级，就能得到所需表示。原来的充分条件为 $7/10$ 级。这项分布假设仍待证明。

## 核验范围

- **Lean。** [Blocks](lean/Blocks.lean) 给出理想判据。[Jet](lean/Jet.lean) 和 [SeriesCost](lean/SeriesCost.lean) 证明，给定较小常数范数上限后，可分拆性只取决于常数项和一次项。偶范数只需测试一次项 $5,\sqrt{-5}$。[Probes](lean/Probes.lean) 排除了奇范数、零代价下的通用有限表。第 7B 节中有限范围的精确表长和每个固定代价下的渐近公式为纸笔论证。
- **两个有限方框。** [SeriesArithmetic](lean/SeriesArithmetic.lean) 覆盖[第 11C 节两组基](Grid.tex)下常数项的两坐标绝对值均至 112 的情形。[LinePrime.c](LinePrime.c) 另核验至 8192，每个环检查 268,468,225 个常数项，详见[预期输出](LinePrime8.txt)。两次搜索中首次成功位移最大的点另有 Lean 证明。
- **解析输入。** [上游固定模型](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/489e07855e437a55eb5760ed3e3204f866c2d5dd/lean/Conjectures/Goldbach/AntoPseriesQnegThirtyfiveUniversalBinaryConjecture/VerifiedBounds.lean)给出积分界。[SieveBounds.py](SieveBounds.py) 使用给定端点复核两组各 967 个线性筛界和 363 个带符号项，未重编上游积分包。不同数域之间的转移、渐近估计与例外集上界为纸笔证明。
- **两组权重。** [CellBounds.py](CellBounds.py) 用整数运算和定向舍入核验两张表，分别有 610 和 850 行。每张表均检查 4,097 种分箱列表和 76,274 个带标签的型，所得余量下界分别超过 0.00328 和 0.0235。筛法估计见 [Cells.tex](Cells.tex)。

- **[Lean 补充材料](cells/README.md)。** 第二组重编覆盖有限词的计数不等式、两张权表的支撑与符号条件、多项式逼近、条带和截面的积分展开、以数值界为假设的最后相减。整数循环和解析分布估计另验。

## 如何复核

使用[固定依赖](../../README.md#checks)、开启断言的 Python 3.10 或更高版本和 32 位 `int` 的 C 编译器。从仓库根目录执行。两组 Lean 重编分别覆盖 7 个模块、72 项公理检查及 8 个模块、79 项公理检查。第二组包括按权表生成的临时模块。省略 `--replay` 只核对源码和计数。

`SieveBounds.py` 从上游固定公开版本读取 `Prices.lean` 和 `Certificate.lean` 并验证 SHA-256 摘要。离线运行可将包含两份文件的目录作为参数传入。

```sh
lake exe cache get
lake env python -B paper/class-two-sums/checks/Replay.py --replay
lake env python -B paper/class-two-sums/cells/Replay.py --replay
cd paper/class-two-sums
python -B Blocks.py --test
python -B ZeroCost.py --test
python -B SlopeTests.py --test
python -B OddBounds.py
python -B PrincipalBounds.py
python -B SieveBounds.py
python -B CellBounds.py
cc -O3 -DSIDE=8192 LinePrime.c -o lineprime
./lineprime
tectonic paper.tex
```

2026 年 12 月 20 日初稿。12 月 26 日加入第 11C 节并首次公开为预印本。12 月 27 日修订，加入第 10A 节。OpenAI Codex 协助推导、写作和核验，未经同行评审。
