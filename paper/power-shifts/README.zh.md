# 稀疏平移上的哥德巴赫渐近公式与幂次中位数的最优界

lfalive · [首版 PDF](https://github.com/lfalive/math-papers/blob/6c1967372211e25b7ed42de53e836338911a3b23/paper/power-shifts/paper.pdf) · [English](README.md) · [源码](paper.tex) · [引用](CITATION.cff) · [版本记录](../../VERSIONS.md#power-shifts)

初稿、首次公开及首次标为预印本均为 2026 年 12 月 30 日，按东八区计。本文未经同行评审。

## 在短区间内只看稀疏的一组目标

用 $R(m)$ 表示把 $2m$ 写成两个素数之和的有序表示数。给定**任意充分大的基点** $n$，固定实数 $\theta>0$，取 $n^{8/33+\varepsilon}\le J^\theta\le n$，考察

$$
m=n\pm\lfloor j^\theta\rfloor,\qquad 1\le j\le J,\qquad m>0.
$$

[第 4 页](paper.pdf#page=4)给出含完整奇异级数的渐近公式。对任意固定 $A>0$，绝对误差在这些指标上的均值为 $O_A(n/\log^A n)$。取任一密度至少为固定逆对数幂的指标子集也成立。

[定理 1](paper.pdf#page=2)对一般抽样给出一个条件。在 $[1,X]$ 中长 $X^{8/33+\varepsilon}\le H\le X$ 的区间上任取整数概率分布。独立抽取两组，每组 $s$ 个数。若某个固定 $s$ 使两组之和相等的概率不超过 $(\log X)^C/H$，则绝对误差的期望为 $O_A(X/\log^A X)$。[推论 2](paper.pdf#page=3)包括系数可变的实多项式及满足导数界的光滑函数，容许各项另加任意固定对数幂量级的扰动。主要外部输入为 [Matomäki、Radziwiłł、Tao 定理 1.3(i)](https://arxiv.org/pdf/1707.01315v3#page=8)。

## 比较平移后的中位数与基点的表示数

固定整数 $d\ge2$，取 $n^{8/33+\varepsilon}\le J^d\le n^{1-\varepsilon}$。[定理 3](paper.pdf#page=5)由各奇素数处的根数确定 $R(n\pm j^d)$ 的下中位数主项。最优上界因子 $M_d$ 是下列随机乘积的中位数，其中各奇素数对应的伯努利变量相互独立。

$$
\prod_{p>2}\left(\frac{p-1}{p-2}\right)^{E_p},\qquad
\Pr(E_p=1)=\frac{\gcd(d,p-1)}p.
$$

[定理 4](paper.pdf#page=6)证明，对任意固定 $A,D>0$，除 $O_{A,D}(X/\log^A X)$ 个 $X<n\le2X$ 外，两种符号和所有允许的 $J$ 同时满足下中位数不超过 $M_d\exp(-(\log X)^{-D})R(n)$。任何较小的固定因子都会在正下密度的基点上失效。例外基点仍未排除，二元哥德巴赫猜想仍然开放。

## 复核

* [第 8、9 节](paper.pdf#page=30)区分外部整数计算、纸笔分析与有限形式证明。
* [Median.py](checks/Median.py) 用整数向外舍入和独立随机尾界证明 $2.14684358<M_2<2.14684418$。使用 NumPy 的有符号 64 位数组，已在 2.5.3 上运行，建议预留约 2 GB 内存。
* [Exact.py](checks/Exact.py) 只用 Python 标准库另算得 $2.146<M_2<2.155$，并作 3,030 项有限比较。
* [13 个 Lean 模块](checks/)核验有限矩不等式、平方差重数界、素数计数及过半结论的充分条件。31 项公理报告仅涉及标准公理，全部模块逐一通过内核重放。解析输入、极限与数值夹逼未形式化。

在仓库根目录执行以下命令。使用 Python 3、Lean 4.36.0 和仓库锁定的 Mathlib。第二条是规模较大的整数计算。

~~~sh
python -B paper/power-shifts/checks/Exact.py
python -B paper/power-shifts/checks/Median.py
lake env python -B paper/power-shifts/checks/Replay.py --replay --kernel
cd paper/power-shifts
tectonic paper.tex
~~~

作者使用 OpenAI Codex 辅助数学推导、写作、代码与验证。
