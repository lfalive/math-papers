# 哥德巴赫行的低秩近似

lfalive · [首版 PDF](https://github.com/lfalive/math-papers/blob/c35759d179ca205bd23ca9b294e9e1c16a8f0b5b/paper/prime-rows/paper.pdf) · [English](README.md) · [源码](paper.tex) · [引用](CITATION.cff) · [版本](../../VERSIONS.md#prime-rows)

初稿、首次公开和首份预印本均为 2026 年 12 月 30 日（东八区）。本文未经同行评审。

## 要用多少个公共函数？

设 $P,Q$ 是不超过 $X$ 的两组素数，规模都与 $X/\log X$ 同阶。每个和 $n$ 对应一行，在列 $p\in P$ 填入 $1_Q(n-p)$。任选一批行，只要求它们包含的有序表示数占全部配对的固定正比例。令 $\sigma_j$ 为所得矩阵从大到小排列的奇异值。

[定理 1](paper.pdf#page=2) 证明，对每个 $1\le d\le\#P$ 都有

$$
\frac{\sigma_1^2+\cdots+\sigma_d^2}{\sum_j \sigma_j^2}
\asymp \frac{\log(2d)}{\log X}.
$$

所有行共用 $d$ 个关于 $p$ 的函数，各行系数可以独立选择。上式左边是这种近似最多能消去的平方误差比例。[第 6 页的显式构造](paper.pdf#page=6) 只依赖 $P,d$，同时给出所有这类 $Q$ 和行集合的下界。定理 2 还处理表示数占比较小的情形。

[推论 4 和 5](paper.pdf#page=8) 限制可分离近似，以及在每行支撑集之外取非正值的公共函数族。结果没有给出任意指定目标的表示数下界。

## 核验范围

上界两次使用 [Ramaré 的素数限制估计](https://doi.org/10.1007/s11856-023-2586-5)，下界使用[加法大筛](https://doi.org/10.1112/S0025579300004708)。这些都是外部输入。[六个 Lean 模块](lean/) 核验两条子集估计的合并、原始单位根求和与素因子例外的有限计算。下界归约以投影后的大筛不等式为前提。分析输入、正交投影、调和和估计及最终应用均属纸笔论证。

[Exact.py](checks/Exact.py) 用有理数检查 148 组小规模目标集及维数。周期部分按模数使用剩余类指示函数张成相应空间，既约频率的求和改用 Ramanujan 和计算。

准备仓库指定的 Lean、Mathlib 缓存及 Python 3.10 或更高版本后，从仓库根目录执行

```sh
lake env python -B paper/prime-rows/checks/Replay.py --replay
python -B paper/prime-rows/checks/Exact.py
cd paper/prime-rows
tectonic paper.tex
```

OpenAI Codex 参与数学推导、形式化、核验和写作。
