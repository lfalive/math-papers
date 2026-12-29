# 哥德巴赫分拆中的素数中点与同时 Sidon 选取

lfalive · [首版 PDF](https://github.com/lfalive/math-papers/blob/e41c5245a78c0fe39d84b41c049796e1be43a4ce/paper/prime-midpoints/paper.pdf) · [English](README.md) · [源码](paper.tex) · [引用](CITATION.cff) · [版本](../../VERSIONS.md#prime-midpoints)

初稿、首次公开与首次标注为预印本均在 2026 年 12 月 30 日（东八区）。研究预印本尚未经同行评审。

## 相邻两行怎样给出六个素数

例如 $2\cdot8802=2203+15401$，$2\cdot8808=2803+14813$。左侧两项的平均数是 $2503$，右侧两项的平均数是 $15107$，也都是素数。四个端点可给出十个不同的两项和。[第 3 页](paper.pdf#page=3)把例子扩展到五行。当两侧各项及中点都大于三时，下标之差至少为六。

[定理 1](paper.pdf#page=2)先固定一个例外集，在每个 $[X,2X]$ 中至多 $O_A(X/(\log X)^A)$ 项，$A>0$ 可任意固定。对所有其余下标**用同一套选取**，取素数 $p_n+q_n=2n$，其中 $n/4\le p_n\le n/3$。

* 每当 $n,n+6$ 均保留，两列的平均数都为素数，即使 $n+3$ 被跳过也成立。
* 对所有充分大的起点 $n$，在长度 $\lfloor\delta n^{1/3}/(\log n)^{4/3}\rfloor$ 的每个窗口中，端点组成 Sidon 集，允许同一项自加。任选其中一部分行，端点的两项和在该窗内恰好命中这些行自己的目标。
* 每个下标可分别禁用至多 $\delta n/(\log n)^4$ 个值，端点和中点各自在所属行避开禁用集。$\delta>0$ 是足够小的常数。

[定理 2](paper.pdf#page=4)把步六链扩展到可预先指定的有向森林。每条边 $n\to m$ 满足 $n<m\le2n$、$6\mid m-n$，中点也须在合格集合中。先确定例外集，再选图。另一组参数将例外数降至 $O(X\exp(-(\log X)^c))$，允许出度增至 $(\log n)^c$，其中 $c>0$。[第 8 节](paper.pdf#page=25)按 $n^\theta$ 重设例外数、禁用预算及 Sidon 窗长，可让两项都与 $n$ 相距至多 $n^\theta$，其中 $5/8<\theta<1$。

## 覆盖所有充分大的下标

[定理 5](paper.pdf#page=28)保留每一行和每一条步六边。只有在例外下标处，才允许第二项为两个不同素数的乘积，每个因子都大于 $(2n)^{1/6}$。各行和中点分别按自己的下标判断，第一项始终取素数。该结论也适用于出度有固定上限的合格森林，无需跳过中点。[命题 6](paper.pdf#page=29)证明非负有限傅里叶权下的陈氏计数下界。[命题 7](paper.pdf#page=47)在有符号筛估计的条件下给出短窗推广。

## 证明范围与复核

长区间使用 [Leng 的三阶 Gowers 范数估计](https://arxiv.org/pdf/2212.09635v3#page=2)与 [Green–Tao 的限制估计方法](https://arxiv.org/pdf/math/0405581v2#page=10)。仅短区间加强另用 [Teräväinen 的预印本](https://arxiv.org/pdf/2610.03707v2#page=2)。解析估计及最终的素数分拆结论均为纸笔证明，每行都取双素数的结论仍缺。

[九个 Lean 模块](checks/)核验有限傅里叶等式、相同格点上的混合估计、同时剪枝、抽象候选表的在线选择和所有子窗口的精确命中性质。[合并定理](checks/MidThread.lean)以加权割和候选数条件为前提。严格编译、25 项公理报告及逐模块内核重放通过，仅用标准公理。独立脚本 [Exact.py](checks/Exact.py)核对五行示例、全部 32 个子集、13,856 项局部同余条件与 7,371 项四次矩恒等式。

在仓库根目录运行以下命令，使用 Python 3.10 或更高版本、Lean 4.36.0 和仓库锁定的 Mathlib。

~~~sh
python -B paper/prime-midpoints/checks/Exact.py
python -B paper/prime-midpoints/checks/Sieve.py
lake env python -B paper/prime-midpoints/checks/Replay.py --replay --kernel
cd paper/prime-midpoints
tectonic paper.tex
~~~

作者使用 OpenAI Codex 辅助数学推导、写作、代码与验证。
