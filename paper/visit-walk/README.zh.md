# 按访问次数跳跃的整数游走何时回到零

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/) · [English](README.md) · [版本](../../VERSIONS.md#visit-walk)

## 回零时间的渐近式

从零出发，第 $j$ 次访问整数 $x$ 时，若 $x>0$ 就向左跳 $j$ 格，否则向右跳 $j$ 格。只有落在零上才算回零。记第 $n$ 次回零时的步数为 $a(n)$，约定 $a(0)=0$。Alper Ferudun 在 [OEIS A399658](https://oeis.org/A399658) 的[条目](https://github.com/oeis/oeisdata/blob/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A399/A399658.seq)中给出了下界 $n+\lfloor(n+1)^2/4\rfloor$ 和不超过 $n(n+1)$ 的上界，并猜测 $a(n)\ge n^2-5n$。

对比范围限于条目列出的公式。核查时无法查阅 Ferudun 的[单独证明附件](https://oeis.org/A399658/a399658.txt)，因此不主张分层描述或计算方法为本文首创。

设 $z(j)$ 为 $j$ 的二进制去掉前导零后的零位数，约定 $z(0)=0$。本文证明对每个 $n\ge1$，

$$
0\le n(n+1)-a(n)\le \sum_{j=0}^{2n-1}z(j)\le n\lceil\log_2 n\rceil.
$$

因此 $a(n)/n^2\to1$。原猜想仍待解决。本文把它化成一个等价的有限集合问题。第 $m$ 层的点为 $1-m,\ldots,m$，平移 $m$ 后按模 $2m+1$ 加倍得到一个置换。每层取一个置换不变集，要求逐层包含在下一层里且顶层不含零。差值 $n(n+1)-a(n)$ 正是这些集合总大小的最大值。猜想等价于所有这样的族总大小都不超过 $6n$。

## 核验范围

Lean 已证明[游走与分层](lean/LayerWalk.lean)、[最小覆盖](lean/LayerCover.lean)、[二进制误差界](lean/BinaryVisit.lean)、[渐近式](lean/LimitVisit.lean)和[差值的极大化公式](lean/GapVisit.lean)。[LayerGrowth](lean/LayerGrowth.lean) 另给出整层必满的充分条件。计步和索引沿用 [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/OEIS/399658.lean) 的约定，授权与改写说明见 [Apache 2.0](lean/LICENSE) 及 LayerWalk 文件头。

[Walk.py](checks/Walk.py) 从顶层向下计算指定的回零时间。运行时间估计和 $n=8$ 的例子是纸笔推导。脚本不带参数时与直接模拟的前 256 次回零及 OEIS 中 $n=16384$ 的例子核对，证明不依赖这些计算。

在仓库根目录使用[固定依赖](../../README.md#checks)及 Python 3.10 以上版本运行以下命令。Lean 重编六个模块，核对 17 项公理输出。省去 `--replay` 只检查源码及数量。

```
lake env python -B paper/visit-walk/checks/Replay.py --replay
python -B paper/visit-walk/checks/Walk.py
python -B paper/visit-walk/checks/Walk.py 16384
cd paper/visit-walk
tectonic paper.tex
```

初稿和首次公开预印本均为 2026 年 12 月 27 日（UTC+08）。OpenAI Codex 协助数学推导、写作和核验。本文未经同行评审。
