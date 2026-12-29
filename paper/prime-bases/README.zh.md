# 稀疏加法基中共用素数加数的唯一表示

lfalive · [首版 PDF](https://github.com/lfalive/math-papers/blob/1776473a366ad3bc12e932f6f06b18d3dfe29201/paper/prime-bases/paper.pdf) · [English](README.md) · [源码](paper.tex) · [引用](CITATION.cff) · [版本](../../VERSIONS.md#prime-bases)

2026 年 12 月 30 日初稿、首次公开并发布预印本，均按东八区时间。未经同行评审。

## 每个充分大的二进区间内共用素数加数

母集包括所有奇素数，以及两个不同奇素数的乘积 $rs$，其中 $r<s$ 且 $r\ge(rs)^{1/8}$。[定理 1](paper.pdf#page=2) 从中取出一个集合 $B$，保留母集全部两项和及任意指定的有限前缀，大小为 $B(X)\asymp\sqrt{X\log X}$。每个充分大的偶数都是 $B$ 中两数之和，其中至少一项是素数。

对每个充分大的 $N=2^j$，有一个素数 $q\in B$，使得对 $B$ 中所有不超过 $\eta N/\log^2 N$ 的 $p$，和 $q+p$ 都落在 $(N,2N)$，且在 $B$ 中只有这一种无序表示。还有另外 $\lfloor\sqrt N/\log^3 N\rfloor$ 个不同素数，各自同时适用于 $B$ 中所有不超过 $\log^2 N$ 的 $p$。

到 $X$ 为止，只有一种表示的偶数共有 $\asymp\sqrt{X/\log X}$ 个。其余每个充分大的偶数 $n$ 的无序表示数与下式同阶。

$$
\log n\prod_{\substack{\ell\mid n\\\ell>2\text{ prime}}}\frac{\ell-1}{\ell-2}.
$$

[定理 2](paper.pdf#page=3) 允许把两套共用范围改成精确指定的数量。对任意趋于无穷且满足 $d_j=o(\sqrt{2^j/j})$ 的正整数列，都能构造同样大小的集合，使充分大每档 $(2^j,2^{j+1}]$ 恰有 $d_j$ 个偶数只有一种表示。这些和共用一个素数加数。其余大偶数仍有上述双边表示数估计。

## 外部输入与适用范围

* [第 6–7 页](paper.pdf#page=6) 从 Bordignon、Johnston、Starichkova 证明陈氏定理所用的筛估计中提取带最小素因子限制的配对。[第 4 页](paper.pdf#page=4) 与已有极小性和强极小性结论作比较。
* [推论 5](paper.pdf#page=30) 按素数表示数不足的例外规模估计所需合数项数目。[定理 6](paper.pdf#page=32) 另给纯素数集合的条件构造，须有例外集估计，且每个大例外数至少有一对两项均足够大的素数分拆。[第 36–37 页](paper.pdf#page=36) 引用的数值估计按外部假设处理，相应的公开 Lean 命题需要狄利克雷零点假设。二元哥德巴赫猜想仍然开放。
* [定理 7](paper.pdf#page=38) 适用于一般母集，无需筛法。若中央表示数或全部表示数满足相应增长条件，则每个固定有限段内保留的正元素，在每个充分大的二进区间都有一个共用加数给出唯一表示。

## 复核

[第 9 节](paper.pdf#page=45) 区分形式证明与纸笔证明。[27 个 Lean 模块](checks/) 完整验证定理 7、给定假设下定理 6 的定性版本，以及从有序配对的二进区间界到累积例外界的转换，后者允许任意小的正指数损失。46 项公理报告只涉及标准三公理，27 个模块逐个通过内核重放。稀疏构造、筛法和定量表示数结论采用纸笔证明。

[独立脚本](checks/Exact.py) 检验 441 项两位抽样耦合、2,700 项筛权恒等式和 61,440 个有限选取算例。在仓库根目录使用 Python 3 和本仓库的 Lean 4.36.0 环境运行。

~~~sh
python -B paper/prime-bases/checks/Exact.py
lake env python -B paper/prime-bases/checks/Replay.py --replay --kernel
cd paper/prime-bases
tectonic paper.tex
~~~

作者使用 OpenAI Codex 辅助数学推导、写作、代码与验证。
