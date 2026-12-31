# 哥德巴赫分拆的同余位数与移动短区间内的粗糙陈氏分拆

lfalive · [第二版 PDF](https://github.com/lfalive/math-papers/blob/dc7291155de1b5926e2548a16a8c4dbee171270c/paper/prime-digits/paper.pdf) · [首版 PDF](https://github.com/lfalive/math-papers/blob/e6264cf92d4f803316c9bf9aec4519ee41640a50/paper/prime-digits/paper.pdf) · [English](README.md) · [源码](paper.tex) · [引用](CITATION.cff) · [版本](../../VERSIONS.md#prime-digits)

初稿、首次公开及首次标为预印本均在 2026 年 12 月 30 日。2027 年 1 月 1 日第二版新增第 21 至 29 节。时间按东八区。未经同行评审。

## 任选一部分二进位

令 $X=2^k$，$L=\log X$，$N\in[X,2X)$ 是偶数。取 $p\in[X/8,X/4)$ 为奇数，记 $q=N-p$。[定理 10](paper.pdf#page=58)允许在 $p$ 的第 $1,\ldots,k-4$ 位中任选 $s\le10^{-18}k$ 位，各自指定为零或一。与首版定理 9 的平方根量级相比，可指定位数现在随 $k$ 线性增长。比例很小，结论只对充分大的 $k$ 成立，没有给出有效起点。

满足要求的奇数有 $m=X2^{-s-4}$ 个。记 $S_o(N)$ 为二元哥德巴赫奇异级数中奇素数的乘积。下表每项结论中，所有位置和值的选择共用一个例外集。

| 对 $p,q$ 的要求 | 分拆数 | 排除的目标数 |
| --- | --- | --- |
| $p$ 素，$q$ 与 $N$ 互素，是素数或两个不同素数之积，最小素因子大于 $N^{27/160}$ | $\gg m/L^2$ | 充分大时无例外 |
| 两项均素 | $(4+o(1))S_o(N)m/L^2$ | 对每个固定 $A>0$ 都是 $O_A(X/L^A)$ |
| 两项均素，保留可能的实零点项 | $\gg E^{-\epsilon}S_o(N)m/L^2$ | $O(XE^{-1/300})$ |

末行取固定的 $0<\theta<1/4$，$E=\exp(L^\theta)$，$\epsilon>0$ 任意固定。它与上一行的例外集不同。[推论 11](paper.pdf#page=59)进一步允许根据已读结果选择下一次读哪个加数的哪一位。令 $r=\lfloor10^{-18}k\rfloor$。至多读 $r/16$ 次，若通过的奇数占区间内所有奇数的比例至少为 $2^{-r/4}$，表中 $m$ 可换成实际通过的奇数个数。[第 28 节](paper.pdf#page=90)通过向低位寻找第一处不同的数字来判定借位，给出这一转移。

## 同时保留二进制和三进制末位

[定理 1](paper.pdf#page=2)对所有充分大的 $n$ 同时选取 $p_n+q_n=2n$。对二进制和三进制，已知 $n$ 的末 $Cj$ 位，就能确定两个加数在同一进制下各自的末 $j$ 位。下表任选一行。

| $C$ | $q_n$ 的最小素因子 | 每行允许禁用的整数个数 | Sidon 窗长 |
| --- | --- | --- | --- |
| 76 | $>(2n)^{.092}$ | $n^{.973}$ | $n^{.324}$ |
| 500 | $>(2n)^{.15}$ | $n^{.994}$ | $n^{.331}$ |

第一项始终为素数。在每个 $[Y,2Y]$ 内，第二项至多有 $O(Y\exp(-(\log Y)^{.08}))$ 处允许取两个不同素数之积，其余也都是素数。每个给定长度的滑动窗口内，所有端点互异，任取两项的和可唯一确定无序对，允许自加。[定理 2](paper.pdf#page=3)将输入位数放宽到 $Cj^2$ 后，可提高最小素因子门槛并减少例外。起点未必有效，二元哥德巴赫猜想仍未解决。

## 先估计各类的分拆数

例如 $2026=239+1787=257+29\cdot61$，第一项都在模 18 余 5 的类中。前一组两端均素，后一组展示允许的第二项形式。论文的结论适用于充分大的偶数。

- [定理 3、4](paper.pdf#page=4)给出指定同余类的粗糙陈氏分拆数下界。任意位置的区间长度达到 $N^{.973}$ 即可，左端为零时只需 $N^{125/132}$。更长区间允许更高的粗糙门槛。
- [定理 5、6](paper.pdf#page=6)允许更大模数。在固定比例内区间中，可处理 $2^i3^j\le N^{.0267}$。[命题 7](paper.pdf#page=34)在小例外集外恢复两项均素。[第 14 节](paper.pdf#page=37)用随机预赋高位避免把所有余类的错误代价直接相加。
- [推论 8](paper.pdf#page=42)接入[素数中点一文](../prime-midpoints/README.zh.md)的短区间判据。此项另用该文引用的短区间结果。
- [定理 9](paper.pdf#page=44)在 $[2^k,2^{k+1})$ 内每个充分大偶数上，可任意指定第一项 $p\in[2^{k-3},2^{k-2})$ 的 $c\sqrt{k/\log k}$ 个自由二进位，第二项允许为素数或粗糙半素数。任意指定至多 $c\sqrt{k}/\log k$ 位时，一个小例外集以外所有指定位方案都能取两项均素。

## 复核范围

[第 20 节](paper.pdf#page=55)和[第 29 节](paper.pdf#page=92)说明核验范围。[十二个 Lean 模块](checks/)涉及有限计数、指数比较、公分母间距和满足供给前提时的抽象构造。第二版新增两个模块，验证首个不同位的大小判定、抽象搜索树的矩和深度尾界。34 项公理查询与 12 次逐模块内核重放均通过，只用标准公理。解析估计、素数结论和将查询转化为树的过程均为纸笔证明。前三个 Python 脚本用单向整数舍入核验筛法常数，第四个脚本核查有限恒等式与小规模读位规则。

在仓库根目录使用 Python 3.10 或更新版、Lean 4.36.0 和仓库锁定的 Mathlib。

~~~sh
python -B paper/prime-digits/checks/verify.py
python -B paper/prime-digits/checks/short.py
python -B paper/prime-digits/checks/hybrid.py
python -B paper/prime-digits/checks/digits.py
lake env python -B paper/prime-digits/checks/Replay.py --replay --kernel
cd paper/prime-digits
tectonic paper.tex
~~~

作者使用 OpenAI Codex 辅助数学推导、写作、代码与核验。
