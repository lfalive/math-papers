# 平移哥德巴赫表示中的共同素数加数

**lfalive** · 2027 年 1 月 1 日第五版 · [English](README.md) · [v5 PDF](https://github.com/lfalive/math-papers/blob/4753d0939246799bbc7def433f12b34e48846379/paper/common-summands/paper.pdf) · [版本](../../VERSIONS.md#common-summands) · [引用](CITATION.cff)

## 固定平移数时的最小代价

初稿与首份公开预印本均为 2026 年 12 月 28 日。2027 年 1 月 1 日第五版新增的[第 14–16 节](paper.pdf#page=46)为无条件结果。与[第四版](https://github.com/lfalive/math-papers/blob/6b13dfa4d4d69d74814cad5c021cc6a7dc971346/paper/common-summands/paper.pdf#page=20)相同，设 $n$ 为充分大偶数，$n^{8/33+\varepsilon}\le H\le n/8$，$m=n+2h$。对于固定的 $\varepsilon,A>0$，在 $1\le h\le H$ 中舍去 $O_{\varepsilon,A}(H/\log^A n)$ 项后，以下结论同时成立。

$B$ 收集满足 $m-x$ 为素数、最小素因子至少为 $m^{50/309}$ 的合数 $x$。记哥德巴赫主项为 $Y=Y(m)$。固定 $0<\rho\le1$，在 $\{0,\ldots,\lfloor\rho m\rfloor\}$ 中选定恰好 $k$ 个互异平移，记作 $D$。[定理 10](paper.pdf#page=47)求以下归一化交叠代价的最小值

$$
 K_m(D)=\frac{m}{(kY)^2}\sum_{\substack{a,b\in D\\a\ne b}} \left|(B+a)\cap(B+b)\right|.
$$

设 $d=\rho k/(\lfloor\rho m\rfloor+1)$，$\ell=\log m$，$\beta=(309/50)\omega_B(309/50)-1$。当 $kY/m\to\infty$ 时，最小代价为 $\beta^2(1-\rho/2+d/6)+o(1)$。

- 若 $kY/(m\ell^2)\to\infty$，[式 (33)](paper.pdf#page=47)还给出接下来两项修正，余项为 $o(\ell^{-2})$。主项对应两端各填满一段等长区间。[一阶变分](paper.pdf#page=50)确定分布函数在 $1/\ell$ 尺度上的偏移。接近二阶最优的选择在 $L^2$ 中趋向该形状，[平移重数的均方误差](paper.pdf#page=53)为 $o(\ell^{-2})$。
- 在上述增长条件下，若另有 $k^3\ell^4=o(m)$，要求 $D$ 的正差全部互异仍可达到同一二阶最小值。
- 若 $k=\lceil10m/Y\rceil$ 且 $\rho=1/100$，对角项不能略去。[推论 7](paper.pdf#page=56)给出的最小代价下极限和上极限均严格位于 $5.82465$ 与 $6.06952$ 之间。这个尺度上的精确值仍待求。

以上结论针对平移目标。原始偶数 $n$ 仍可能例外。

## 第四版的短窗计数与相关代价

第四版于 2026 年 12 月 30 日首次公开。新增的[第 9–13 节](paper.pdf#page=20)均为无条件结论。设 $n$ 是充分大的偶数，$L=\log n$，$n^{8/33+\varepsilon}\le H\le n/8$，$1\le h\le H$，$m=n+2h$。固定 $\varepsilon,A>0$，可舍去 $O(H/L^A)$ 个平移量。

固定 $0<\alpha<1/2$，计数满足 $x\le tm$、各素因子均至少为 $m^\alpha$ 且 $m-x$ 为素数的合数 $x$。记 $Y(m)$ 为哥德巴赫奇异级数乘以 $m/\log^2m$。对剩余平移，[定理 5](paper.pdf#page=20) 证明计数除以 $Y(m)$ 后为

$$
\left(\omega_B(1/\alpha)/\alpha-1\right)t+O_\alpha(\log L/L),
$$

其中 $\omega_B$ 是 Buchstab 函数，估计同时适用于所有 $0\le t\le1$。若使用定理中的有限加权计数作中心，误差可达 $L^{-A}$。还可以按含重数的素因子个数分层。证明使用 [Matomäki、Radziwiłł 和 Tao 的定理 1.3(i)](https://arxiv.org/pdf/1707.01315v3#page=8) 控制素数差分相关。

- 取 $\alpha=50/309$，记 $\beta=\omega_B(1/\alpha)/\alpha-1$。[定理 6](paper.pdf#page=28) 无条件给出平移目标上[定义 1](paper.pdf#page=3)的两项要求。取从 $0$ 到 $\lfloor m/100\rfloor$ 的全部整数作平移集，代价常数可从 $6.352452$ 降到 $6.25$。
- [第 29 页的代价估计](paper.pdf#page=29) 允许在 $[0,\rho m]$ 中选平移量，$0<\rho\le1$ 固定。取整段时归一化代价为 $\beta^2(1-\rho/3)+o(1)$。若平移集至少含 $r=o(m)$ 个整数且 $rY(m)/m\to\infty$，最小值是 $\beta^2(1-\rho/2)+o(1)$。仅用定义 1 的大小下限不足以忽略对角项。
- [推论 4](paper.pdf#page=30) 给出固定容忍量下的双向稳定门槛。[定理 7](paper.pdf#page=31) 控制例外平移在各余类中的个数。对 $\sqrt H$ 以内几乎所有模数可同时处理全部余类。若各模数共用一个指定偏移，则范围可达 $H^{1-\gamma}$，其中 $0<\gamma<1$ 任意固定。
- [推论 5](paper.pdf#page=32) 将这些界用于共同加数。例如 $H=\lfloor n^{2/5}\rfloor$ 时，正比例的平移对同时满足定义 1，且共用的素数加数 $x$ 可取到定理 3 的量级，使 $n-x$ 为粗合数。

[定理 8、9](paper.pdf#page=34) 同时适用于所有筛限 $0\le z\le m$、区间与余类。在给定区间和余类中，取满足 $P^-(x)>z$ 且 $m-x$ 为素数的整数 $x$，求 $\mu(x)$ 的和。将其与素数对中 $x>z$ 部分的 Dickman 权 $\rho(\log x/\log z-1)$ 之和相加，绝对值至多 $m/L^A$。筛限低于 $2$ 时权取零。无符号计数在小筛限用有限局部乘积，超过 $\exp\sqrt{\log m}$ 时用 Buchstab 函数。这是绝对误差，对短区间或稀疏余类可能大于主项。

[推论 6](paper.pdf#page=43) 进一步算出筛指数 $50/309$ 下粗合数计数的两个修正项。记 $b(n)$ 为原目标的归一化计数，$\tau\ge0$ 为容忍量。若 $b(n)\le\beta+\tau+c_1/L+0.4/L^2$，除 $O(H/L^A)$ 个平移外都有 $b(n)\le b(n+2h)+\tau$。显式系数满足 $1.4695<c_1<1.4702$。

原目标仍可能例外。定理 1、2 和推论 1、2 的原量词范围仍保留两项假设。

## 第三版新增的无条件结论

初稿和首版公开预印本日期均为 2026 年 12 月 28 日。同日的第二版更正了定理 1、2 和推论 1、2 的假设。以下结论首次载于 12 月 29 日的第三版，均为纸笔证明。

设 $n$ 是充分大的偶数，$L=\log n$。均匀选取 $k$ 个不同正整数平移量，组成无序集合 $T$。记 $W_T$ 为所有平移目标共用的素数加数集合。其中的每个 $x$ 都在每个 $n+2h$ 的中间三分之一区间，所有 $n+2h-x$ 都是素数，而 $n-x$ 是合数。

- [定理 3](paper.pdf#page=11) 从 $1$ 至 $H$ 选取平移量，其中 $n^{1/15+\varepsilon}\le H\le n/8$。固定 $k\ge1$ 和 $0<\alpha<1/6$，只计 $(5n/12,7n/12]$ 内满足 $n-x$ 的每个素因子都至少为 $n^\alpha$ 的共同加数。正比例的 $T$ 有 $S_n n/L^{k+2}$ 量级的此类加数，其中 $S_n$ 是所有整除 $n$ 的奇素数对应的 $(p-1)/(p-2)$ 之积。特别可以取 $\alpha=50/309$。
- 也可以限定平移量都是 $q$ 的倍数。若 $Q^2 n^{1/15+\varepsilon}\le H$，则在 $q\le Q$ 中至多有 $O_D(Q/L^D)$ 个例外模数，其余模数下的量级另乘 $(2q/\varphi(2q))^k$。这里 $D>0$ 和其他参数分别固定。因此对数的任意固定次幂以内，在相应的区间条件下都没有例外模数。原目标上满足上述粗糙条件的候选素数还可以任取正比例的子集。若 $Q^2 n^{1/6+\varepsilon}\le H$，则共同加数的平均个数渐近于该子集大小乘 $(2q/(\varphi(2q)L))^k$。[推论 3](paper.pdf#page=12) 还允许选取的项数随 $n$ 增长。
- [定理 4](paper.pdf#page=18) 计入整个 $W_T$。在 $n^{1/6+\varepsilon}\le H\le n^{1-\varepsilon}$ 时，从 $1$ 到 $H$ 选取的平均个数渐近于 $2^k n/(3L^{k+1})$。相应模数范围内，几乎所有模数的每个余类也有带局部因子的显式主项。

证明标记合数的一个素因子，对商使用线性筛，用 Bombieri–Vinogradov 定理控制总误差，再按补数统计素数平移，所需短等差数列估计见 [Koukoulopoulos 定理 1.2、1.3](https://arxiv.org/pdf/1405.6592v2#page=3)。这里可以选择平移量。仍未获得原目标 $n$ 的相关代价上界或素数分拆。[第三版同时要求代价界的扩展](paper.pdf#page=17)使用两条例外集估计。第四版推论 5 在上述窗口范围内给出了无条件版本。

## 在两项假设下的结论

**首版更正。** 定理 1、2 与推论 1、2 均假设第 2 节的两条例外集估计成立。粗合数相关估计的上游证明使用狄利克雷 $L$ 函数的广义黎曼猜想（GRH），见[调用处](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughShiftExceptionalSet/Part038.lean#L19)和[假设的具体含义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughShiftExceptionalSet/Character1.lean#L17)。首版引用了两项输入，遗漏了这一依赖。给定满足中央素数计数条件的集合后，上界筛与子集选取计数本身不依赖 GRH。本地 Lean 证明未变。

- [定理 1](paper.pdf#page=2) 适用于固定 $\varepsilon>0$ 和一切充分大的偶数 $n$。从 $[1,n/8]$ 的正整数中任取至少 $n^{1/3+\varepsilon}$ 个作集合 $S$。其中满足[定义 1](paper.pdf#page=3)的合格平移量构成 $J$，占比趋于 1。设 $\delta=C_2/(64\log n)$，其中 $C_2$ 是孪生素数常数。对 $1\le k\le\delta\#J$，$J$ 的 $k$ 元子集中至少有 $\delta^k$ 的比例具有不少于 $C_2 n\delta^{k-1}/(32\log^2 n)$ 个共同素数加数。
- [推论 1](paper.pdf#page=2) 允许指定平移量所在的模 $q$ 余类，只需 $q^{30}\le n$。当 $1\le k\le n^{1/4}$ 时，平移量可限制在 $n^{2/5}$ 以内。取两项时下界为 $n/\log^3 n$ 量级。[上游两项定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/JointshiftPairedCliffWitness.lean#L740) 以 $n$ 没有哥德巴赫表示为前提，取 $q$ 的倍数，给出 $n/\log^4 n$ 量级的下界。我们的计数去掉了这一前提。在该前提下仍保留其额外的密度下降结论。
- [定理 2](paper.pdf#page=7) 固定 $k$，取 $[1,H]$ 内一个模 $q$ 的等差数列，$H\le n/8$ 且 $H/q\ge n^{1/3+\varepsilon}$。正比例的 $k$ 元子集具有与平均值同阶的共同素数个数，比例和比较常数只依赖 $k$。定理给出各个模数素因子的贡献。[推论 2](paper.pdf#page=10) 令平移量都是指定素数连乘积的倍数，可使合数 $n-x$ 的最小素因子超过 $c\log n$，其中 $0<c<1/15$ 任意固定。

## 核验范围

[第五版的核验](paper.pdf#page=59)覆盖离散核不等式、累积质量的投影、配方、给定偏差界时实际平移计数与模型的比较、分块平均和两段整数界。[Replay.py](optimal/Replay.py) 重编 13 个文件，核对 67 项公理输出，可逐模块独立内核重放。[Finite.py](optimal/Finite.py) 另核验 4,007 组二次型、10,794 组平移计数与上述数值区间。解析估计、连续优化、渐近结论和 Sidon 选取为纸笔论证。在仓库根目录执行

~~~sh
lake env python -B paper/common-summands/optimal/Replay.py --replay --kernel
python -B paper/common-summands/optimal/Finite.py
~~~

[第四版 Lean 文件](profile/) 核验 Gram 矩阵与误差转移的有限不等式、二进矩形最大值界、一阶修正系数、[较粗的 Buchstab 区间](paper.pdf#page=27)、由计数推出两项要求及任意余类下的例外模数界。完整解析与渐近论证、代价优化均属纸笔证明。[Replay.py](profile/Replay.py) 重编 21 个新模块和 12 个旧依赖，核对 41 项新公理输出及 5 项旧输出。[整数复核](profile/Exact.py) 还检查较精细的数值区间与小规模恒等式。在匹配的 Mathlib 环境下从仓库根目录执行

~~~sh
lake env python -B paper/common-summands/profile/Replay.py --replay
python -B paper/common-summands/profile/Exact.py
~~~

定理 1 和定理 2 引用 Goldbach-Proofs 贡献者关于[粗合数相关](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughShiftExceptionalSet.lean#L7)与[中央素数分拆数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughFifthJointExceptions.lean#L542)的例外集估计。全部上游引用见[第 2 节](paper.pdf#page=3)，已固定版本与声明行。

[本地 Lean 证明](lean/) 覆盖三个素数的上界筛，以及给定满足中央素数计数条件的任意集合后的比例估计。[JArbitrary.lean](lean/JArbitrary.lean) 从两条例外集命题导出舍弃数量上界、至少保留一半和选取结论。[JTransfer.lean](lean/JTransfer.lean) 从另三条外部命题导出短区间选择和密度下降。接口检查核对公开文件哈希，并用 Lean 证明命题相等。脚本没有重新编译上游证明。从舍弃界到比例趋于一、定理 2 与推论 2 为纸笔证明。参见[核验说明](paper.pdf#page=57)。

在匹配 Lean 4.36.0 的 Mathlib 环境里，将 PAPER 换成本目录的实际路径后运行

~~~text
lake env python -B PAPER/lean/verify.py --replay --interfaces fetch
~~~

[脚本](lean/verify.py) 在空目录中编译 1 个依赖和 12 个模块，核对 57 项声明的公理依赖并重放本地证明。最后一个选项读取指定版本的五个公开文件。离线时将 *fetch* 换成包含[原始文件](README.md#verification)的目录。不加接口选项只会跳过五处比对。将 [paper.tex](paper.tex)、[Sieve.tex](Sieve.tex)、[Fixed.tex](Fixed.tex)、[Rough.tex](Rough.tex)、[Mean.tex](Mean.tex)、[Profile.tex](Profile.tex)、[Weights.tex](Weights.tex) 与 [Optimal.tex](Optimal.tex) 放在同一目录，用 Tectonic 编译主文件。

本稿未经同行评审。作者使用 OpenAI Codex 辅助研究、核验与写作。
