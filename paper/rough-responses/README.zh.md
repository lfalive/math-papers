# 实零点与算术级数中的粗糙哥德巴赫表示

lfalive · [首版 PDF](https://github.com/lfalive/math-papers/blob/066496ca5e6b063c0aa044d28868ce0093a8cbd6/paper/rough-responses/paper.pdf) · [English](README.md) · [源码](paper.tex) · [引用](CITATION.cff) · [版本记录](../../VERSIONS.md#rough-responses)

初稿、首次公开和首份预印本均为 2026 年 12 月 30 日（东八区）。本文尚未经同行评审。

## 一个指定余类上的均方公式

把偶数 $n$ 写成 $p+x$，其中 $p$ 为素数，$bn<x\le cn$。要求 $x$ 恰有 $k$ 个素因子，按重数计，且都大于 $n^{1/u}$。用含素数 2 处因子的二元哥德巴赫尺度 $Y(n)=\mathfrak S(n)n/\log^2 n$ 归一化。

选定任一偶模数 $D=X^{o(1)}$ 及任一偶余类，只看 $(X,X+H]$ 内属于该类的目标，$H=X^{1-o(1)}$。[定理 1](paper.pdf#page=3) 证明，归一化后的计数与下式之差的均方趋于零。

$$
(c-b) A_k(u)\bigl(1-(-1)^k\eta_n\bigr).
$$

可先在每个目标上对区间端点、层号和任一固定紧区间内的 $u>1$ 取最大误差，再求均方。$A_k$ 是单纯形积分。若存在例外实特征，其导子为 $r$，实零点为 $\beta$，则修正量 $\eta_n$ 由局部因子与 $X^{-2(1-\beta)}$ 相乘得到。[定理 2](paper.pdf#page=4) 还表明，计数总和除以 $Y$ 的总和时，只有 $r\mid D$ 才可能保留修正。

## 计数界能排除哪些实零点

取定 $u>2$，在全区间上把合数各层的计数相加。记 $V(u)=u\omega(u)$，$R(u)=\rho(u-1)$，其中 $\omega,\rho$ 分别为 Buchstab 函数与 Dickman 函数。考虑总和之比的上极限不超过

$$
V(u)-1+\theta(1-R(u)),\qquad 0\le\theta<1.
$$

* 只对 $D$ 的倍数检验，等价于所有本原奇实特征都有一致实无零区间 $(1-c_*/\log r,1)$。
* 对所有偶余类检验，[定理 4](paper.pdf#page=21) 逐档给出误差门槛还能覆盖哪些偶实特征。改用下界则交换两种奇偶性。
* [推论 5](paper.pdf#page=24) 把总量检验换成带任意小余量的逐行检验，每条级数中成功的目标占比有正下界即可。
* [第 8 节](paper.pdf#page=25) 另给出三个检验，分别使用一个筛限下的 Möbius 和、最小素因子分组及邻近平移的表示计数。

这些等价条件保留了实无零区间本身与逐点哥德巴赫猜想两个未决问题。[第 3 节](paper.pdf#page=6) 对照既有成果，包括 Matomäki 与 Merikoski 的局部符号、Granville 的单变量粗糙数分层。

## 复核范围

[第 9 节](paper.pdf#page=28) 列出具体参数和核验边界。素数估计、渐近论证与等价性由正文证明。[Lean 文件](checks/) 核验引理 3 的有限复数不等式、以延迟方程为前提的数值界和带显式误差的推论。复用[共同素数加数](../common-summands/profile/)和[哥德巴赫行](../prime-rows/lean/)的文件后，11 个模块逐一通过内核重放。20 份公理报告只涉及标准三公理。另有独立 Python 程序精确核对 12,140 组有限特征和以及有理数门槛。

在仓库根目录使用 Python 3 及仓库的 Lean 4.36.0 环境运行。

~~~sh
python -B paper/rough-responses/checks/Exact.py
lake env python -B paper/rough-responses/checks/Replay.py --replay --kernel
cd paper/rough-responses
tectonic paper.tex
~~~

作者使用 OpenAI Codex 辅助数学推导、写作、编程与复核。
