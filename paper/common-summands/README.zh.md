# 平移哥德巴赫表示中的共同素数加数

**lfalive** · 2026 年 12 月 29 日第三版 · [English](README.md) · [PDF](paper.pdf) · [版本](../../VERSIONS.md#common-summands) · [引用](CITATION.cff)

## 第三版新增的无条件结论

初稿和首版公开预印本日期均为 2026 年 12 月 28 日。同日的第二版更正了定理 1、2 和推论 1、2 的假设。以下结论首次载于 12 月 29 日的第三版，均为纸笔证明。

设 $n$ 是充分大的偶数，$L=\log n$。均匀选取 $k$ 个不同正整数平移量，组成无序集合 $T$。记 $W_T$ 为所有平移目标共用的素数加数集合。其中的每个 $x$ 都在每个 $n+2h$ 的中间三分之一区间，所有 $n+2h-x$ 都是素数，而 $n-x$ 是合数。

- [定理 3](paper.pdf#page=11) 从 $1$ 至 $H$ 选取平移量，其中 $n^{1/15+\varepsilon}\le H\le n/8$。固定 $k\ge1$ 和 $0<\alpha<1/6$，只计 $(5n/12,7n/12]$ 内满足 $n-x$ 的每个素因子都至少为 $n^\alpha$ 的共同加数。正比例的 $T$ 有 $S_n n/L^{k+2}$ 量级的此类加数，其中 $S_n$ 是所有整除 $n$ 的奇素数对应的 $(p-1)/(p-2)$ 之积。特别可以取 $\alpha=50/309$。
- 也可以限定平移量都是 $q$ 的倍数。若 $Q^2 n^{1/15+\varepsilon}\le H$，则在 $q\le Q$ 中至多有 $O_D(Q/L^D)$ 个例外模数，其余模数下的量级另乘 $(2q/\varphi(2q))^k$。这里 $D>0$ 和其他参数分别固定。因此对数的任意固定次幂以内，在相应的区间条件下都没有例外模数。原目标上满足上述粗糙条件的候选素数还可以任取正比例的子集。若 $Q^2 n^{1/6+\varepsilon}\le H$，则共同加数的平均个数渐近于该子集大小乘 $(2q/(\varphi(2q)L))^k$。[推论 3](paper.pdf#page=12) 还允许选取的项数随 $n$ 增长。
- [定理 4](paper.pdf#page=18) 计入整个 $W_T$。在 $n^{1/6+\varepsilon}\le H\le n^{1-\varepsilon}$ 时，从 $1$ 到 $H$ 选取的平均个数渐近于 $2^k n/(3L^{k+1})$。相应模数范围内，几乎所有模数的每个余类也有带局部因子的显式主项。

证明标记合数的一个素因子，对商使用线性筛，用 Bombieri–Vinogradov 定理控制总误差，再按补数统计素数平移，所需短等差数列估计见 [Koukoulopoulos 定理 1.2、1.3](https://arxiv.org/pdf/1405.6592v2#page=3)。这里可以选择平移量。仍未获得原目标 $n$ 的相关代价上界或素数分拆。若要求平移后的目标也同时满足代价界，[另需两条例外集估计](paper.pdf#page=17)。

## 在两项假设下的结论

**首版更正。** 定理 1、2 与推论 1、2 均假设第 2 节的两条例外集估计成立。粗合数相关估计的上游证明使用狄利克雷 $L$ 函数的广义黎曼猜想（GRH），见[调用处](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughShiftExceptionalSet/Part038.lean#L19)和[假设的具体含义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughShiftExceptionalSet/Character1.lean#L17)。首版引用了两项输入，遗漏了这一依赖。给定满足中央素数计数条件的集合后，上界筛与子集选取计数本身不依赖 GRH。本地 Lean 证明未变。

- [定理 1](paper.pdf#page=2) 适用于固定 $\varepsilon>0$ 和一切充分大的偶数 $n$。从 $[1,n/8]$ 的正整数中任取至少 $n^{1/3+\varepsilon}$ 个作集合 $S$。其中满足[定义 1](paper.pdf#page=3)的合格平移量构成 $J$，占比趋于 1。设 $\delta=C_2/(64\log n)$，其中 $C_2$ 是孪生素数常数。对 $1\le k\le\delta\#J$，$J$ 的 $k$ 元子集中至少有 $\delta^k$ 的比例具有不少于 $C_2 n\delta^{k-1}/(32\log^2 n)$ 个共同素数加数。
- [推论 1](paper.pdf#page=2) 允许指定平移量所在的模 $q$ 余类，只需 $q^{30}\le n$。当 $1\le k\le n^{1/4}$ 时，平移量可限制在 $n^{2/5}$ 以内。取两项时下界为 $n/\log^3 n$ 量级。[上游两项定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/JointshiftPairedCliffWitness.lean#L740) 以 $n$ 没有哥德巴赫表示为前提，取 $q$ 的倍数，给出 $n/\log^4 n$ 量级的下界。我们的计数去掉了这一前提。在该前提下仍保留其额外的密度下降结论。
- [定理 2](paper.pdf#page=7) 固定 $k$，取 $[1,H]$ 内一个模 $q$ 的等差数列，$H\le n/8$ 且 $H/q\ge n^{1/3+\varepsilon}$。正比例的 $k$ 元子集具有与平均值同阶的共同素数个数，比例和比较常数只依赖 $k$。定理给出各个模数素因子的贡献。[推论 2](paper.pdf#page=10) 令平移量都是指定素数连乘积的倍数，可使合数 $n-x$ 的最小素因子超过 $c\log n$，其中 $0<c<1/15$ 任意固定。

## 核验范围

定理 1 和定理 2 引用 Goldbach-Proofs 贡献者关于[粗合数相关](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughShiftExceptionalSet.lean#L7)与[中央素数分拆数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughFifthJointExceptions.lean#L542)的例外集估计。全部上游引用见[第 2 节](paper.pdf#page=3)，已固定版本与声明行。

[本地 Lean 证明](lean/) 覆盖三个素数的上界筛，以及给定满足中央素数计数条件的任意集合后的比例估计。[JArbitrary.lean](lean/JArbitrary.lean) 从两条例外集命题导出舍弃数量上界、至少保留一半和选取结论。[JTransfer.lean](lean/JTransfer.lean) 从另三条外部命题导出短区间选择和密度下降。接口检查核对公开文件哈希，并用 Lean 证明命题相等。脚本没有重新编译上游证明。从舍弃界到比例趋于一、定理 2 与推论 2 为纸笔证明。参见[核验说明](paper.pdf#page=20)。

在匹配 Lean 4.36.0 的 Mathlib 环境里，将 PAPER 换成本目录的实际路径后运行

~~~text
lake env python -B PAPER/lean/verify.py --replay --interfaces fetch
~~~

[脚本](lean/verify.py) 在空目录中编译 1 个依赖和 12 个模块，核对 57 项声明的公理依赖并重放本地证明。最后一个选项读取指定版本的五个公开文件。离线时将 *fetch* 换成包含[原始文件](README.md#verification)的目录。不加接口选项只会跳过五处比对。将 [paper.tex](paper.tex)、[Sieve.tex](Sieve.tex)、[Fixed.tex](Fixed.tex)、[Rough.tex](Rough.tex) 与 [Mean.tex](Mean.tex) 放在同一目录，用 Tectonic 编译主文件。

本稿未经同行评审。作者使用 OpenAI Codex 辅助研究、核验与写作。
