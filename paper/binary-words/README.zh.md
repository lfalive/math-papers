# 两端含全部等长二进制字串的哥德巴赫分拆

lfalive · [预印本](https://github.com/lfalive/math-papers/blob/38768cb7ae5cc050240fe965b67458b76c19864e/paper/binary-words/paper.pdf) · [English](README.md) · [LaTeX](paper.tex) · [证明和核验](checks/) · [引用信息](CITATION.cff) · [版本记录](../../VERSIONS.md#binary-words)

首稿和首份公开预印本均为 2027 年 1 月 1 日，日期按东八区计。本文未经同行评审。

设 $X=2^k$，偶数 $N$ 在 $[X,2X)$ 内。取素数分拆 $p+q=N$，其中 $X/4\le p<X/2$。分别读取两个加数的低 $k$ 位，统计有哪些长度为 $h$ 的二进制字串没有出现过。允许开头或末尾为零，字串须占连续位置，首尾不相接。记 $m=2^h$。

## 两端都含全部字串的概率

均匀随机选一对分拆。当 $k/m-\log m\to t$ 为有限实数时，[定理 1](paper.pdf#page=2)证明两端的缺字数联合趋于两个独立的泊松变量，均值都是 $e^{-t}$。对每个固定的 $A>0$，例外目标数为 $O_A(Xk^{-A})$。两端同时含全部字串的概率趋于

$$
\exp(-2e^{-t}).
$$

给定总和时，一端出现了某个字串，会限制另一端能在附近出现的字串。[第 2 至 7 节](Distribution.tex)利用目标数本身的数位控制重叠，再把只涉及少量数位的检验从等概率随机位转移到素数分拆。

## 规定更长的字串

在 $h=\lfloor\log_2 k\rfloor-1$ 时，对每个目标，同时合格的素数分拆至多有 $X\exp(-c k/\log k)$ 对。这个上界仍允许有少量解。任意充分大的偶数能否找到一对仍未解决。

- 取 $h=\lfloor\log_2 k\rfloor-3$，[定理 2](paper.pdf#page=2)给出两端都为素数的合格分拆，至多例外 $O(X\exp(-(\log X)^{.14}))$ 个目标。做法是在一端指定低位，另一端指定高位。[第 8 至 10 节](Forcing.tex)、[第 11 节](Characters.tex)和[第 12 至 13 节](Short.tex)估计短区间中满足同余限制的素数。
- 取 $h=\lfloor\log_2 k\rfloor-6$，若允许 $q$ 取两个不同素数的乘积，且两因子均大于 $N^{.092}$，[定理 3](paper.pdf#page=2)能处理每个充分大的目标。[第 14 节](Union.tex)允许在远离端点的固定比例内任选 $r$ 个不交区间，只要总长至少为 $N^{.973}\sqrt r$ 即可。不同的全字串给出不同的区间。

素数估计与筛法用到[同余位数论文第二版](https://github.com/lfalive/math-papers/blob/dc7291155de1b5926e2548a16a8c4dbee171270c/paper/prime-digits/paper.pdf)。解析和概率部分为纸笔证明。

## 逐个偶数的有限证明

[第 15 节](Finite.tex)在较长的 $h=\lfloor\log_2 k\rfloor-1$ 下，覆盖 $2^{20}$ 至 $2^{28}-2$ 的全部 133,693,440 个偶数。这些档均有 $h=3$。Lean 用整数位掩码核验素性、两端的字串和每个目标的分拆。[复核说明](checks/README.md)列出有限证明、通用组合引理和独立计算各自的范围。

OpenAI Codex 协助研究、写作、编程及核验。
