# 《按访问次数跳跃的整数游走何时回到零》撤稿说明

[English](README.md) · [版本记录](../../VERSIONS.md#visit-walk)

**2026 年 12 月 27 日首次公开为预印本，同日撤稿。** 首版只对照了 [OEIS A399658](https://oeis.org/A399658) 条目，遗漏了已覆盖稿件主要结论的公开工作。现将此稿从研究目录撤下。

据 [Michael Archuleta 的说明](https://github.com/londonrancher/oeis-lean-proofs/blob/1e9f15ff43f6b75f3cfcdc7d8603e12a8a60f031/README.md#L30-L50)，分层过程和二进制零位论证出自 Alper Ferudun。以下对照依据 Archuleta 的公开 Lean 源码。Ferudun 的独立证明附件仍未能直接查阅。

* 令 $i=n-m$、$R=n+1-x$，则 $R-i\equiv-(x+m)\pmod{2m+1}$。顶层的 $x=0$ 对应 $n+1$，与 $1$ 同属一条加倍轨道。[Upper.lean](https://github.com/londonrancher/oeis-lean-proofs/blob/1e9f15ff43f6b75f3cfcdc7d8603e12a8a60f031/OeisProofs/A399658/Upper.lean) 中的 `Bad` 每层先限制到下一个区间，再取加倍闭包，得到逐层最小的可行覆盖。因此本稿的极小化公式可直接由 [Exact.lean](https://github.com/londonrancher/oeis-lean-proofs/blob/1e9f15ff43f6b75f3cfcdc7d8603e12a8a60f031/OeisProofs/A399658/Exact.lean) 的 `return_time_exact` 推出。
* [Zeros.lean](https://github.com/londonrancher/oeis-lean-proofs/blob/1e9f15ff43f6b75f3cfcdc7d8603e12a8a60f031/OeisProofs/A399658/Zeros.lean) 已给出二进制缺量界和更强的对数估计。[Case 04](https://github.com/sunrulin123/lean-open-problem-results/blob/fe7b4421ec95b1bfdab26caf3f65c56c7cb53610/cases/04/README.md) 又加强了零位估计。

此次核对了这些工作的命题和构造，未重编它们的 Lean 工程。上述工作均未解决 $a(n)\ge n^2-5n$ 猜想。

[原版 PDF](https://github.com/lfalive/math-papers/blob/5d12a1a3cbd19af32d159e5515916a6056645a6c/paper/visit-walk/paper.pdf) · [原版源码和核验材料](https://github.com/lfalive/math-papers/tree/5d12a1a3cbd19af32d159e5515916a6056645a6c/paper/visit-walk)
