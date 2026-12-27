# 平移哥德巴赫表示中的共同素数加数

**lfalive** · 2026 年 12 月 28 日第二版更正稿 · [English](README.md) · [PDF](paper.pdf) · [版本](../../VERSIONS.md#common-summands) · [引用](CITATION.cff)

**首版更正。** 定理 1、2 与推论 1、2 均假设第 2 节的两条例外集估计成立，任意集合与等差数列的结论都依赖这两项输入。粗合数相关估计的上游证明使用狄利克雷 $L$ 函数的广义黎曼猜想（GRH），见[调用处](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughShiftExceptionalSet/Part038.lean#L19)和[假设的具体含义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughShiftExceptionalSet/Character1.lean#L17)。首版引用了两项输入，遗漏了这一依赖。给定满足中央素数计数条件的集合后，上界筛与子集选取计数本身不依赖 GRH。本地 Lean 证明未变。

给定偶数 $n$，选出一组平移量 $h$，要求同一个素数 $x$ 能参与每个 $n+2h=x+p_h$ 的分拆，但 $n-x$ 是合数。这里 $p_h$ 均为素数，$x$ 在每个平移目标的中间三分之一区间。于是 $n-x$ 与全部平移量之积的两倍互素。$n$ 本身仍可有其他哥德巴赫表示。

## 在两项假设下的结论

- [定理 1](paper.pdf#page=2) 适用于固定 $\varepsilon>0$ 和一切充分大的偶数 $n$。从 $[1,n/8]$ 的正整数中任取至少 $n^{1/3+\varepsilon}$ 个作集合 $S$。其中满足[定义 1](paper.pdf#page=3)的合格平移量构成 $J$，占比趋于 1。设 $\delta=C_2/(64\log n)$，其中 $C_2$ 是孪生素数常数。对 $1\le k\le\delta\#J$，$J$ 的 $k$ 元子集中至少有 $\delta^k$ 的比例具有不少于 $C_2 n\delta^{k-1}/(32\log^2 n)$ 个共同素数加数。
- [推论 1](paper.pdf#page=2) 允许指定平移量所在的模 $q$ 余类，只需 $q^{30}\le n$。当 $1\le k\le n^{1/4}$ 时，平移量可限制在 $n^{2/5}$ 以内。取两项时下界为 $n/\log^3 n$ 量级。[上游两项定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/JointshiftPairedCliffWitness.lean#L740) 以 $n$ 没有哥德巴赫表示为前提，取 $q$ 的倍数，给出 $n/\log^4 n$ 量级的下界。我们的计数去掉了这一前提。在该前提下仍保留其额外的密度下降结论。
- [定理 2](paper.pdf#page=7) 固定 $k$，取 $[1,H]$ 内一个模 $q$ 的等差数列，$H\le n/8$ 且 $H/q\ge n^{1/3+\varepsilon}$。正比例的 $k$ 元子集具有与平均值同阶的共同素数个数，比例和比较常数只依赖 $k$。定理给出各个模数素因子的贡献。[推论 2](paper.pdf#page=10) 令平移量都是指定素数连乘积的倍数，可使合数 $n-x$ 的最小素因子超过 $c\log n$，其中 $0<c<1/15$ 任意固定。

## 核验范围

本文引用 Goldbach-Proofs 贡献者关于[粗合数相关](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughShiftExceptionalSet.lean#L7)与[中央素数分拆数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughFifthJointExceptions.lean#L542)的例外集估计。全部上游引用见[第 2 节](paper.pdf#page=3)，已固定版本与声明行。

[本地 Lean 证明](lean/) 覆盖三个素数的上界筛，以及给定满足中央素数计数条件的任意集合后的比例估计。[JArbitrary.lean](lean/JArbitrary.lean) 从两条例外集命题导出舍弃数量上界、至少保留一半和选取结论。[JTransfer.lean](lean/JTransfer.lean) 从另三条外部命题导出短区间选择和密度下降。接口检查核对公开文件哈希，并用 Lean 证明命题相等。脚本没有重新编译上游证明。从舍弃界到比例趋于一、定理 2 与推论 2 为纸笔证明。参见[核验说明](paper.pdf#page=11)。

在匹配 Lean 4.36.0 的 Mathlib 环境里，将 PAPER 换成本目录的实际路径后运行

~~~text
lake env python -B PAPER/lean/verify.py --replay --interfaces fetch
~~~

[脚本](lean/verify.py) 在空目录中编译 1 个依赖和 12 个模块，核对 57 项声明的公理依赖并重放本地证明。最后一个选项读取指定版本的五个公开文件。离线时将 *fetch* 换成包含[原始文件](README.md#verification)的目录。不加接口选项只会跳过五处比对。将 [paper.tex](paper.tex)、[Sieve.tex](Sieve.tex) 与 [Fixed.tex](Fixed.tex) 放在同一目录，用 Tectonic 编译主文件。

本稿未经同行评审。作者使用 OpenAI Codex 辅助研究、核验与写作。
