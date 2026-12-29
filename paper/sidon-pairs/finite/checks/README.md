# 逐行计数、模卷积与定点误差

[Supplement S](../../paper.pdf#page=39) · [中文说明](../../README.zh.md) · [English guide](../../README.md) · [数值核验](PairBoundsRanked.py) · [十二个形式化模块](../lean/)

设 $N=2^k$，$S$ 是 $[N,2N)$ 中至多 $k$ 个不同偶数。对每个 $i\in S$ 选素数对 $i=p_i+q_i$，要求 $2p_i\le N$，所有 $2|S|$ 个端点不同，且其无序二元和（允许自加）互不相同。具体的有限结果会限制 $k$、目标个数或目标的同余类。这里的数值应用依赖逐行数据，所列纸笔证明和外部运算不构成完整形式化。

| 页码 | 论证与输入 |
| --- | --- |
| S1–S3 | [排序上界](Rank19.md)、[两行内积](Gram19.md)、[余数分组](Palette.md)、[补齐后删行](Pad19.md)。相关输入用到[35 倍数子类](Family19.md)、[高分行](Line19.md)、[混合分数判据](Bridge19.md)及[16、2、1 分布](Tail19.md)。 |
| S4 | [第 16 至 19 档的逐行估计](Small.md)和[完整端点表](Whole.md)。[第 20 档](Batch20.md)另述矩界和概率递推的由来。 |
| S5 | [按奇偶分表](Parity19.md)、[安全预留 3](Reserve19.md)及[余弦修正](Cosine19.md)。 |
| S6–S7 | [平移均方](Orient19.md)、[四行平均](ShiftFour19.md)、[固定一个分拆](PrimeCover19.md)、[联合二阶矩](Joint.md)及[三个较小区间](Upper.md)。 |
| S8–S11 | [17 个同余目标加一个混合目标](Mixed17.md)及[排名与三移位估计](RankedMixed.md)。 |
| S12–S18 | [三行余弦系数、立方损失与整类覆盖](Phase19.md)及[逐行输入](PhaseAudit.py)、[有理数检验](PhaseRecursion.py)。 |
| S19–S30 | [整档 19 项证明](Flag/Selection.tex)、[18 行辅助证书](Flag/README.md)、[19 行调和分解](Flag/Slice.md)与[混合行矩估计](Flag/Mixed.md)。 |
| S31–S32 | [第 16 至 18 档分别任取 9、11、14 项](Flag/Lower.md)及[有理证书核验](Flag/Lower.py)。 |
| S33–S38 | [新证明正文](Flag/Repairs.tex)与[第 17、18 档任意 12、15 行](Flag/Deletion.md)，按成功删除次数和邻接层内积计数。 |
| S39–S43 | [分离区间与三个末段](Flag/Separated.md)及[第 18 档末 96 个偶数任选 18 项](Flag/Window18.md)。 |
| S44–S55 | [模 3 分类及最后三层的条件均值](SmallIncidence/Residues.tex)与[逐行参数、表格及复核说明](SmallIncidence/README.md)。 |

## 第十版补充材料的复核

[定理 S7](../../paper.pdf#page=112) 使用 S31–S38 的一般估计和下列新输入。先按旧版复核相关行界，再按[说明第 6 节](SmallIncidence/README.md#6-row-checks-and-replay)用独立脚本核验新增行界。各批使用相同的 CUDA 运行环境，[Cases.py](SmallIncidence/Cases.py) 另行核对 117 种有序类型和九项覆盖率，和 [Verify.py](SmallIncidence/Verify.py) 一样只需 Python 标准库。全部命令须启用断言。

~~~sh
python -B SmallIncidence/PairClasses.py
python -B SmallIncidence/Support16.py
python -B SmallIncidence/MixedRows.py
python -B SmallIncidence/PureMoments.py
python -B SmallIncidence/OffDiagonal.py
python -B SmallIncidence/PhaseCaps.py
python -B SmallIncidence/Cases.py
python -B SmallIncidence/Verify.py
~~~

[Incidence](../lean/Incidence.lean) 核验带有颜色计数条件的相邻两层之间的插入次数、两端均值、条件平方与乘积不等式。该模块随本目录的 [Replay.py](Replay.py) 重放，新增五项公理核查。逐行界、半正定证书和定理 S7 的总体结论仍用纸笔推导及外部运算。

## 第七版补充材料的复核

[定理 S6](../../paper.pdf#page=71) 沿用前版的 [Small](Small.md)、[Whole](Whole.md)、[Upper](Upper.md)、[Joint](Joint.md) 逐行界和 [Phase19 第 5 节](Phase19.md) 的变换误差分析。下列命令均在本目录运行，须启用断言。

首组复核新增的行数据。前两个脚本依赖 NumPy、NVIDIA 驱动和 NVRTC，第二个另需 SciPy。使用 [GoldEnergy.py](GoldEnergy.py) 的显卡环境。Windows 上用 CUDA 13.0，必要时用环境变量 `CUDA_DLL_DIR` 指向运行库所在目录。后两个脚本只需 NumPy 和 Python 标准库。

~~~sh
python -B Flag/DeletionSupport.py
python -B Flag/DeletionPhase.py
python -B Flag/Terminal17.py
python -B Flag/Terminal18.py
~~~

- [素数支集](Flag/DeletionSupport.py) 对第 17、18 档分别筛出 2,707,924 和 10,943,134 个候选行与正差的组合，其中 107 和 34 个需要逐项计入超额。
- [第 17 档整表](Flag/DeletionPhase.py)、[末 1024 行](Flag/Terminal17.py)和[第 18 档末 96 行](Flag/Terminal18.py)的相位检验各给出整数上界，另加舍入余量。末 96 行另逐对核查第一、第二矩。

第二组只核对最后的有理不等式，依赖 Python 3.11 以上的标准库。每条命令将对应的逐行界当作输入，依次核验两份、六份和一份半正定证书。各下界见 [S43](../../paper.pdf#page=81)。

~~~sh
python -B Flag/Deletion.py
python -B Flag/Separated.py
python -B Flag/Window18.py
~~~

在 Lean 4.36.0 的匹配 Mathlib 环境中运行 `lake env python -B Replay.py --replay --checker`，可重编译 12 个模块、检查 62 项声明的公理依赖并用 leanchecker 重放各模块。[SliceExchange](../lean/SliceExchange.lean) 证明标量的交换与缺两个标签时的内积公式，[DeletionCount](../lean/DeletionCount.lean) 证明删除计数及加权不等式，[MomentExtension](../lean/MomentExtension.lean) 证明第一、第二矩扩张因子。它们不涵盖数值运算或定理 S6 的全部论证。

以下各历史小节保留当时使用的判据和范围。第 19 档取整档结论以 S19 为准，第 16 至 18 档以 S33 为准。

## 第六版补充材料的复核

[定理 S4](../../paper.pdf#page=57) 覆盖第 19 档内任取的至多 19 个目标。S12 的表为第五版结果。含 18 或 19 项时分别覆盖全部 100 或 110 种分布。以下检验在本目录运行，只需 Python 3.11 或更高版本的标准库，保留断言。

~~~sh
python -B Flag/Check.py
python -B Flag/Slice.py
python -B Flag/Mixed.py
python -B Flag/Lower.py
~~~

[18 行](Flag/Check.py)使用 [dual.txt](Flag/dual.txt)，核对全部 19 种高低分行组成，给出修剪后合格率至少千分之一。[19 行](Flag/Slice.py) 和[混合行](Flag/Mixed.py)共用 [slice.txt](Flag/slice.txt)。[第 16 至 18 档](Flag/Lower.py)分别核查 lower16.txt、lower17.txt 和 lower18.txt。

| 检验 | 变量 | 矩阵块 | 乘子项 | 最小下界 ×10⁹ 取整 |
| --- | ---: | ---: | ---: | ---: |
| 18 行同余 | 620 | 300 | 2936 | 1554967 |
| 19 行同余 | 1141 | 330 | 3272 | 593972 |
| 19 行含一或两行混合 | 1141 | 330 | 3272 | 634851 |
| 第 16 档 9 行 | 461 | 110 | 1232 | 12008843 |
| 第 17 档 11 行 | 597 | 154 | 1640 | 43622183 |
| 第 18 档 14 行 | 801 | 220 | 2252 | 27732443 |

核查只用整数与分数，包含半正定性、系数舍入及残差扣除。三个新增 19 行情形在 S20 的抽取下成功率至少万分之一。$(18,1,0)$ 由删行再补入另一余数类得到存在性。[定理 S5](../../paper.pdf#page=69) 的三档均用修剪后的整表，成功率均至少千分之一。旧表的逐行矩、交集、频谱界及浮点误差仍是输入。求证书用的 [Generate.py](Flag/Generate.py) 、[FindSlice.py](Flag/FindSlice.py) 和 [FindLower.py](Flag/FindLower.py) 另需 NumPy、SciPy 与 Clarabel，复核不需该求解器。

另有一次性显卡复算，可从本目录运行

~~~sh
python -B RankFromScores.py .
~~~

[RankFromScores.py](RankFromScores.py) 需要与 [RankLists19.py](RankLists19.py) 相同的 PyTorch 及 NVRTC 环境，在工作目录创建可自动清理的临时目录。它从 [Scores19.tsv.gz](Scores19.tsv.gz) 恢复评分用的总量，按得分至少 $17/64$ 选取两类中的 8,251 和 8,479 行。两类分别重算所有高分行对在 16 至 19 行的排名。临时奇偶数组只提供评分所需的总数，不能复原两组各自数据。此复算接受原表中的矩，无需预存排名数组。

此次重算的 18 行上界与 S25 的表逐项相同。19 行下两个余数类逐项取大，千分位上界依次为

~~~
2863 2840 2825 2813 2800 2792 2786 2783 2778
2775 2772 2769 2766 2764 2761 2759 2757 2754
~~~

[SliceHarmonic.lean](../lean/SliceHarmonic.lean) 证明 S22–S23 中的标量调和分解、正交性、Parseval 公式与嵌套及新标签内积。端点选择、向量合并、半正定矩阵及有理数证书的应用仍靠纸笔和外部计算。

本稿证书沿用 S25 从 18 行乘 $17/16$ 得到的充分界。较小的实测值只作交叉核对。

## 复核

在本目录用 Python 3.11 或更高版本运行，保留断言。第一组用标准库，最后一行需要 NumPy。

~~~powershell
python -B PairBoundsRanked.py
python -B Mixed17.py
python -B RankedMixed.py
python -B Certified19.py --moments
~~~

[第一项](PairBoundsRanked.py)读取[记录与频数表](PairBounds-transcripts.zip)，复核 16 个文件的校验值，再与补充材料中的门槛、概率及子集计数比较。可选参数 `--arrays tables` 还读取三个原始数组，检查输入摘要和四张评分频数表。中间两项从明列的上界出发，重做两次有理数递推，分别核验 295 和 1,703 个矩形。

[第四项](Certified19.py)不需要显卡。压缩表 [Scores19.tsv.gz](Scores19.tsv.gz) 只列第 19 档模 3 非零的 174,763 行。逐列为偶数目标、端点数 $m$、和表示数的平方和 $e$、去中心峰值 $g$、立方和 $k$、加权定点分子 $w$、两张奇偶子表各自的差表示数立方和之和 $z$。详见[六个评分指标](Mixed17.md)。每个指标均取自生成原始数组时的整数输出。

程序用素数筛和模 998244353 的整数变换重算全部端点数。把小端表与全素数表卷积，奇数压缩后第 $i/2-1$ 项乘二即为 $m_i$。用分数重算所有评分，核对四张频数表。`--moments` 另取首尾、中间和每个指标的最小与最大行，去重后共 8 行，逐一重算 $e,g,k,z$。端点表关于目标中心对称，所以自卷积等于平移后的差表示数。奇偶子表分别压缩一次，再直接做自相关。卷积系数均小于模数，各行三次矩不超过 $m^4<2^{63}$。这部分没有独立重算定点分子 $w$，其余行的矩也仍使用外部输入。

从头生成各表需 NumPy、SciPy、带 CUDA 的 PyTorch、NVIDIA 驱动和 NVRTC。在 Windows 使用 CUDA 13.0，必要时用环境变量 `CUDA_DLL_DIR` 指向含运行库的目录。先建 `tables` 子目录，再按各节给出的命令运行。建议从 [Small.md](Small.md) 与 [Parity19.md](Parity19.md) 开始。包含原始逐行数组和排序矩阵的工作目录可能占用数 GB。`SmallRows.py` 用浮点运算提议整数权重，随后核对这些权重和定点误差。不同环境的提议值可能略有差异，复现原始摘要还需要相同的整数权重。

## 第五版补充材料的复核

不启用 Python 优化，运行以下命令。第一项只用标准库，后两项另需 NumPy。

~~~powershell
python -B PhaseRecursion.py
python -B PhaseAudit.py --cpu 24
python -B PhaseMomentsCPU.py --step 2081
~~~

- [PhaseRecursion.py](PhaseRecursion.py) 用分数核查折损、17 个红行的 18 种组成、两类混合半表和 684 个闭矩形。最小红行成功率下界为 $8399498/10^9$，加入混合行且保留可选的蓝行目标后联合成功率大于 $18/10^6$。该概率只对应修剪后的红行和未修剪的混合半表。
- [PhaseAudit.py](PhaseAudit.py) 核对[固定权重](PhaseWeights19.npy)的摘要，把 [Scores19.tsv.gz](Scores19.tsv.gz) 和[新增压缩列](PhaseInputs19.npz)交给 [PhaseBounds.py](PhaseBounds.py) 逐项核对。压缩表按目标递增存储，前者只含非零余数的行。新增表中，var 给出每个纯色行按奇偶分组后的数目、相对半目标的偏差和和平方和，phase 给出四个向上取整的变换值，red0 保存偶数组的大小和自相关立方和。奇数组由原压缩表的合计减去偶数组。mixed 保存每个混合行的半表长度、能量、峰值、差立方和乘以 2、6、2、8 后的数值。parity 保存混合半表两种奇偶组的大小和自相关立方和。未使用的字段在临时文件中填零。
- 加上 `--cpu 24` 后第二项还用另一套素数筛与 NumPy 实变换抽查 24 行。第三项独立构造端点表并在步长 6 的格上重算能量、峰值、差立方和、奇偶矩和纯色行的偏差矩。两项均为浮点交叉检查。完整重算命令如下，通常耗时较长。

~~~powershell
python -B PhaseAudit.py --cpu 174763
python -B PhaseMomentsCPU.py
~~~

第五版发布前，用 NumPy 实变换复算了 174,763 行的全部四项相位输入。原始未压缩表与复算值之间最大的绝对差小于 $1.001\times10^{-12}$。另逐列检查压缩表与未压缩表相符。这个偏差只衡量两次计算的一致性。

从原始表生成的六份输入可用 `python -B PhaseAudit.py --source tables` 对照保存列，另加 `--pack 新文件名.npz` 可重建压缩表。对照时须有相同的整数权重和数值输出。浮点变换在不同设备上最后一位可能不同。原始计算的舍入预算和重算顺序见 [Phase19.md](Phase19.md)。两项 CPU 检查均不重算旧表中的加权定点分子、各对行的交集和排名。

## 从少数行的碰撞推到全批量

记 $V_i$ 为所有上述分拆的端点集，$m_i=|V_i|$。小端严格小于 $N/2$，大端严格大于 $N/2$，故 $m_i$ 是分拆数的两倍。每行的对合 $x\mapsto i-x$ 保持均匀分布。独立等概率地选各行一个端点，同时使用它及其对合端点。检查下列事件时，各变量可取其所在行选中的任一端点。每个事件的支撑只含实际用到的行，集合 $S$ 始终固定。

| 支撑 | 排除的等式 |
| --- | --- |
| 一行 $i$ | $2x\in S\setminus\{i\}$ |
| 两行 $i,j$ | $x=y$，$3x=i+y$，$3y=j+x$，$2(x+y)=i+j$ 或 $x+y\in S\setminus\{i,j\}$ |
| 三行 $i,j,h$ | $2x=y+z$ 或 $2x+y=i+z$，以及循环换位 |
| 四行 | 四个端点两两分组，两个和相等，含三种分组 |

这已穷尽坏情形。先排除端点重复。某个和若刚好用同一行的一对不同端点，其值是该行的目标。另一个和的两项相同或来自两行时，分别由一行和两行事件处理。其余碰撞按所用行数分类，三行时重复的一行贡献相同端点或互补端点。

对 $A\subseteq S$，只排除支撑完全落在 $A$ 的事件，令 $g(A)$ 为合格概率。设每个含 $t+1$ 行的固定支撑，其坏事件概率至多 $p_t$。增添 $i\notin A$ 时，若 $T\cup\{i\}$ 造成失败，$A\setminus T$ 仍须合格，且两者独立。于是

$$
g(A\cup\{i\})\ge g(A)-\sum_{T\subseteq A}p_{|T|}\,g(A\setminus T).
$$

取 $w_0=10^9$。只要 $w_d>0$ 且
$$
w_{d+1}+\sum_{t=0}^{\min(3,d)}{d\choose t}p_t w_{d-t}\le w_d,
$$
就可按集合大小归纳得到 $g(A)/g(B)\ge w_{|A|}/w_{|B|}$ 对一切 $B\subseteq A$ 成立。具体地，用归纳假设把 $g(A\setminus T)$ 的上界取为 $g(A)w_{d-|T|}/w_d$，代入得相邻两项的比值界，再逐项相乘。

## 每个偶数只做一次的模卷积

写 $i=2j$，端点必为奇素数。压缩端点 $x=2s+1$，对合为 $s\mapsto j-1-s$。枚举 $0\le s<N/4$ 且 $2s+1,2(j-1-s)+1$ 均为素数的 $s$，两端都加入。取 $M=N/2$，压缩下标按模 $M$ 折叠为重数向量 $v$。记其循环自卷积为 $C$。

- $m_i=\sum v$，$v$ 每项至多 2，$\sum C=m_i^2$，$0\le C\le 2m_i$。整数等式蕴涵模等式，故 $E(V_i)\le \sum C^2/m_i^4$。
- 对偶数差 $d\ne0$，$r_{V_i}(d)\le C[(j-1+d/2)\bmod M]$，由互补端点的对合直接得到。对两目标之差有 $0<|d|<N$，故排除下标 $j-1\bmod M$ 后取最大值就够。奇数差表示数为 0。

[GoldEnergy.py](GoldEnergy.py) 用筛法制表，[GoldEnergy.cu](GoldEnergy.cu) 在模 $P=167772161=5\cdot2^{25}+1$ 下计算。程序试除核验 $P$ 为素数，检查 $3^{(P-1)/M}$ 的 $M/2$ 次方为 $-1$。三层变换基数为 $128,128,M/16384$，每层拆成 16 或 8 点变换和 8 点变换，最后一层平方后逆序做逆变换。乘根时以 $\lfloor 2^{32}w/P\rfloor$ 的高位积估商，余数在 $[0,2P)$ 内。中间平方用蒙哥马利约减，多出的 $2^{-32}$ 在最后连同 $M^{-1}$ 校正。每个卷积系数小于 $P$，因此直接恢复整数。由小端素数个数核验 $m_i\le400000$，每行平方和至多 $2m_i^3<2^{64}$。每行还检查 $\sum C=m_i^2$。判断最大比值和所需不等式均交叉相乘用整数完成。

上述压缩用的 $M$ 可按目标范围换成更长的二次幂。第 16 至 19 档补零到 $2^{20}$，此处不发生折叠。表长和误差预算按各分档证明代入。

## 三次矩与中间误差

对未折叠的压缩端点集 $D_i=\{(x-1)/2:x\in V_i\}$，令
$$
F_i(h)=m_i^{-1}\sum_{s\in D_i}\exp(2\pi\mathrm{i}hs/N).
$$
所需的两个三行方程，压缩后分别为 $2s=t+u$ 和 $2s+t=i/2-1+u$。只计对应的模 $N$ 等式给出上界。展开有限几何级数的正交关系，再对三个因子用 Hölder 不等式，得到
$$
\Pr(\text{方程})\le
\left(\mathbb E_h|F_i(2h)|^3\ \mathbb E_h|F_j(h)|^3\ \mathbb E_h|F_\ell(h)|^3\right)^{1/3}.
$$
平移只产生绝对值为 1 的因子，负频率不改绝对值。计算要同时覆盖全频和偶频（各自取平均）。

[GoldCubic.py](GoldCubic.py) 和 [GoldCubic.cu](GoldCubic.cu) 用定点变换计算。下面用 $N=2^{21}, M=2^{20}$ 说明误差递推。其余档位在 [Batch20.md](Batch20.md) 和 [Small.md](Small.md) 中另取长度、上界与定点位数。示例取 $13882\le m_i\le110000$，并假设折叠归一化能量不超过 $2430/10^9$。

1. **旋转因子。** 以 $Q=2^{100}$ 定点表示第一象限的根。从 $(0,Q)$ 起按半角公式向下取整，$a'=\lfloor\sqrt{(Q+a)Q/2}\rfloor$，$b'=\lfloor bQ/(2a')\rfloor$。因为 $a'/Q>0.7$，每步余弦的整数误差增加至多 1，正弦的整数误差至多为旧正弦误差加新余弦误差再加 1。19 步后复误差小于 $1024/Q$。逐次乘根并截断两分量，一步误差递推至多 $(1+1024/Q)E+1026/Q$。共做少于 $2^{21}$ 次，误差小于 $2^{-65}$。最后两分量各就近舍入至 30 个二进制小数位，复误差小于 $\delta=2^{-29}$。
2. **中间值。** 数据保留 14 个二进制小数位，每次复乘后的舍入误差至多 $\eta=2^{-14}$。三层基数 128，均拆为 16 和 8。每级二点蝶形的精确算子二范数为 $\sqrt2$，另在第 4、7、11、14、18 级后施加一组旋转。任一精确中间值的模不超过 $m_i$，因其只含一个子集，每个输入项带单位相位。由独立的整数计数 $m_i\le110000$，逐级最大误差从零开始，蝶形级按 $2(1+\delta)E+110000\delta+\eta$ 更新，纯旋转级去掉系数 2。最终小于 600。因此加减的分量乘 $2^{14}$ 后在有符号 32 位范围内，复乘两项之和在有符号 64 位范围内。
3. **均方根误差。** 设已过 $s$ 级蝶形。除去放大倍数 $2^{s/2}$ 后，精确向量的二范数为 $\sqrt{m_i}$。每次使用近似根带来至多 $\delta$ 的相对二范数误差及至多 $\eta\sqrt N/2^{s/2}$ 的绝对舍入项。终值处 $2^{s/2}=\sqrt N$，所得正是全频未归一化变换的均方根误差。上界为
$$
 ((1+\delta)^{26}-1)\sqrt{110000}
 +(1+\delta)^{26}\eta\sqrt N
 \left(\sum_{s=1}^{21}2^{-s/2}+\sum_{s\in\{4,7,11,14,18\}}2^{-s/2}\right)<1/4.
$$
  括号小于 2.82。对偶频单独取平均最多损失 $\sqrt2$ 倍。除以 $m_i$ 后两种平均下，误差二范数均小于 $2.55\cdot10^{-5}$，四范数均小于 $N^{1/4}$ 乘此值，故小于 0.001。
4. **从二范数到三次矩。** 离散正交给出全频和偶频的真实四次矩，分别为模 $N$ 和模 $M$ 的归一化能量。前者不超过后者，后者至多 $2430/10^9$。真实四范数小于 0.04，定点近似的四范数小于 0.041。分解立方差后分别用柯西不等式，平均绝对误差小于 $3(0.041)^2\cdot2.55\cdot10^{-5}<1.3\cdot10^{-7}$。
5. **定点结果的立方。** 对整数分量的模平方 $z$，用平方根估计起步，以整数核验 $t^2\ge z$ 且 $t<2^{31}$。对 $zt$ 保留高低两个 64 位字，取 $\lfloor zt/2^{42}\rfloor+1$。这一步给的是上界。求和不会溢出，因每项不超过 $2^{17}$ 乘该频率未归一化近似值的模平方再加 1，平方和由第 3 步及 Parseval 至多为 $N(\sqrt{110000}+1/4)^2$。偶频按第一层频率下标的奇偶性选取。
