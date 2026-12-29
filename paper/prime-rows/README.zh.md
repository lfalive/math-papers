# 哥德巴赫行的低秩近似

lfalive · [v2 PDF](https://github.com/lfalive/math-papers/blob/daaf2de171c7b9533b523fa6b56b549695cec8a8/paper/prime-rows/paper.pdf) · [首版 PDF](https://github.com/lfalive/math-papers/blob/c35759d179ca205bd23ca9b294e9e1c16a8f0b5b/paper/prime-rows/paper.pdf) · [English](README.md) · [源码](paper.tex) · [引用](CITATION.cff) · [版本](../../VERSIONS.md#prime-rows)

初稿、首次公开和首份预印本均为 2026 年 12 月 30 日（东八区）。第二版修订也在当天。本文未经同行评审。

## 首版的全局估计

设 $P,Q$ 是不超过 $X$ 的两组素数，规模都与 $X/\log X$ 同阶。每个和 $n$ 对应一行，在列 $p\in P$ 填入 $1_Q(n-p)$。任选一批行，只要求它们包含的有序表示数占全部配对的固定正比例。令 $\sigma_j$ 为所得矩阵从大到小排列的奇异值。

[定理 1](paper.pdf#page=2) 证明，对每个 $1\le d\le\#P$ 都有

$$
\frac{\sigma_1^2+\cdots+\sigma_d^2}{\sum_j \sigma_j^2}
\asymp \frac{\log(2d)}{\log X}.
$$

所有行共用 $d$ 个关于 $p$ 的函数，各行系数可以独立选择。上式左边是这种近似最多能消去的平方误差比例。[第 6 页的显式构造](paper.pdf#page=6) 只依赖 $P,d$，同时给出所有这类 $Q$ 和行集合的下界。定理 2 还处理表示数占比较小的情形。

[推论 4 和 5](paper.pdf#page=8) 限制可分离近似，以及在每行支撑集之外取非正值的公共函数族。结果没有给出任意指定目标的表示数下界。

## 短区间里的结果

[第 10–20 节](paper.pdf#page=10) 首次见于第二版。两组素数可以在任意位置，大小分别为 $s,t$。在正整数步长为 $\ell$ 的等差数列中，从连续 $H$ 项中任取一些行。记 $M$ 为保留下来的表示数，$E_d$ 为前 $d$ 个奇异值的平方和，令

$$
D_\ell(y)=\prod_{p\le y,\ p\nmid\ell}(1-1/p)^{-1}.
$$

[定理 6](paper.pdf#page=10) 证明，对任意 $1\le d\le H$ 有

$$
\frac{M^2 D_\ell(2d)}{sH} \ll E_d \ll \frac{tH D_\ell(2d)}{D_\ell(H)^2}.
$$

若 $M\gg\sqrt{st}\,H/D_\ell(H)$，最优保留比例 $E_d/M$ 与 $D_\ell(2d)/D_\ell(H)$ 同阶。对连续目标即 $\log(2d)/\log(2H)$。所有步长下的下界共用一族嵌套的有理频率空间。[定理 7](paper.pdf#page=11) 允许仅在差为素数处非零的复数矩阵。[推论 10](paper.pdf#page=19) 在允许的加数余类上证明许多等差数列有足够配对。

### 区间下界里的两个最优常数

当 $\ell=1$、$d\to\infty$ 且 $d=o(H)$ 时，[定理 13](paper.pdf#page=28) 构造只依赖列集合和 $d$ 的子空间，得到

$$
E_d \ge \frac{M^2}{sH}\left(\tfrac12\log d+\kappa-o(1)\right).
$$

对任意整数列，$2.259<\kappa<2.260$。对素数列，$2.845<\kappa<2.846$。复权情形用矩阵元素总和的绝对值替换 $M$，下界仍成立。[定理 15](paper.pdf#page=39) 证明，即便只考虑无权矩阵，且看到全体行后再选子空间，这两个常数也不能提高。例子取不超过 $\sqrt H$ 的全部整数或全部素数为列，目标为 $(H,2H]$ 内的整数，允许的差是所有不超过 $2H$ 的素数。

整数列的谱与 [García-Martín 等的公式 (22)](https://arxiv.org/pdf/2005.02422#page=7) 有关。他们研究了量子素数态中的 Hardy–Littlewood 矩阵。本文用[素数相关估计](https://arxiv.org/pdf/1707.01315v3#page=8) 对真实矩阵证明前若干个特征值之和的渐近式，秩可达到 $\log H$ 的任意固定次幂。素数列的谱由原始特征的导子给出。

## 核验范围

[第 20 节](paper.pdf#page=43) 说明精确范围。对起点非负的连续目标区间，列为非负整数、元素无权，[Lean 最终定理](external/WindowPublic.lean) 证明 $M^2\log(2d)\le112sH E_d$。所用子空间在选择补素数集合和目标行之前即已固定。[命题与构造](lean/WindowDictionary.lean) 经最终接口接入公开的加法大筛证明。

[Window.py](checks/Window.py) 核验包含首版六个模块在内的 19 个本地文件，共 39 项公理报告。完整重放还读取 Goldbach-Proofs 贡献者的[四个固定版本源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/62bb1fc67638c8e86f76884d688a0de35b76f608/lean/Conjectures/Goldbach)，编译前核对哈希。共 23 个模块均逐个通过内核重放。省略外部源码时，本地定理仍以加法大筛为前提。上界、复权与等差数列推广、插值及谱定理为纸笔证明。

[Exact.py](checks/Exact.py) 核对首版的 148 个小例。[Spectrum.py](checks/Spectrum.py) 核对 390 组核展开、18 个混合插值例子，并用有理区间夹住两个常数。

使用锁定的 Lean 和 Mathlib 缓存、Python 3.10 或更高版本，在仓库根目录运行下列命令。最后一条 Lean 命令会下载四个固定版本的公开文件。使用已有副本时，可把 `--fetch` 换成 `--upstream DIR`，指向上述固定版本使用 LF 换行的 `lean/` 目录。

```sh
lake env python -B paper/prime-rows/checks/Replay.py --replay
python -B paper/prime-rows/checks/Exact.py
python -B paper/prime-rows/checks/Spectrum.py
lake env python -B paper/prime-rows/checks/Window.py --replay --kernel --fetch
cd paper/prime-rows
tectonic paper.tex
```

OpenAI Codex 协助数学推导、形式化、核算和写作。
