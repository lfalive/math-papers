# Kimberling 互补数列 A299634、A299635 与 A299636 的同步振荡

[PDF](paper.pdf) · [LaTeX](paper.tex) · [整数证书](checks/certificate.py) · [Lean](lean/) · [English](README.md) · [版本](../../VERSIONS.md#mex-triple)

## 三条偏差在同一段上一起变大或变小

从 $(a_0,b_0,c_0)=(1,2,3)$ 出发。第 $n$ 步先从没用过的整数中选出不小于 $2b_{n-1}$ 的最小者作为 $a_n$，再选剩下的最小正整数作为 $b_n$，然后令 $c_n=a_n+b_n$。考察三条偏差

$$
a_n-\tfrac{11}3 n,\qquad b_n-\tfrac{11}6 n,\qquad c_n-\tfrac{11}2 n.
$$

[定理 1](paper.pdf#page=1)和[定理 5](paper.pdf#page=10)定量加强了 Clark Kimberling 在 [A299634](https://oeis.org/A299634)、[A299635](https://oeis.org/A299635)、[A299636](https://oeis.org/A299636) 中列出的三条双向无界猜想，并给出同步振荡的幅度和持续长度。

- 设 $2^{-\alpha}+3^{-\alpha}=1$。各条偏差均为 $O(n^\alpha/(\log n)^\gamma)$，其中 $\gamma=\alpha/(2\cdot4.116201)>0.0957$， $0.78788491<\alpha<0.78788492$。
- 存在 $0.78788279<\sigma<0.787883$，使每个 $\lambda>1.005$ 都有如下保证。对所有充分大的 $M$，区间 $[M/\lambda,M]$ 内有一段连续下标，**三条偏差同时至少为** $cM^\sigma$，另有一段连续下标，**三条偏差同时至多为** $-cM^\sigma$。两段长度均不小于 $cM^{\sigma/\alpha}$，其中 $c>0$ 只依赖 $\lambda$，长度指数超过 $0.999997$。

**是否有无穷多个精确零点仍未解决。** 偏差变号时可能跳过零。条目中另列的特定相邻差值猜想也不在这里的结论内。

## 第二版的改进

[第 9 节](Short.tex)把所需区间比从 $9$ 降至 $1.005$，保留振幅和段长的两个指数。证明先对平滑后的拉普拉斯变换求留数，得到间距大于 2,770 的频率。再用一个三角核在短区间上比较最大的频率项与均值，迫使正负两部分都有足够的质量。

## 双向无界的已有证明

**2026 年 12 月 27 日补记。** 首版 PDF 漏引了关于[三条定性结论](https://github.com/lefttosolve2/open-math-agents/blob/21d321ab98407adea6580f4e2d6c0613be961d72/statements/oeis-a299634.lean#L46-L60)的[在先 Lean 证明](https://github.com/lefttosolve2/open-math-agents/blob/21d321ab98407adea6580f4e2d6c0613be961d72/proofs/oeis-a299634.lean)。[同仓库的移植文件](https://github.com/lefttosolve2/open-math-agents/blob/8ac22e4b8099151283bad4f7aa8d6a0c796ebd09/proofs/oeis-a299635.lean#L3-L10)把原证明归于 Robert Leshner。该证明也使用伸缩方程和一个复零点，在 $T=12{,}288$ 处作有限核验。这里查阅了源码，未重编该工程。

本稿的定量结论让三列偏差在**同一连续段**上取同号，在每个充分大的尺度都给出正负两段及段长、幅度的幂次下界。上界另有对数节省。下界的数值部分使用独立的 $X=960{,}000$ 证书。原版 PDF 和日期保留。

## 证明和有限计算

记 $B(x)$ 为 $b$ 中不超过 $x$ 的项数。由 $c_j$ 和 $3b_j$ 交错排列可得

$$
F(x)=11B(x)-6\lfloor x\rfloor+13/3,\qquad
|F(x)+F(x/2)+F(x/3)|\le9\quad(x\ge1).
$$

取 $1+2^{-s}+3^{-s}=0$ 的一个实部为 $\sigma$ 的根，对绝对值内三项分别作加权积分，公共区间上的积分恰好抵消。[第 3 至 5 页](paper.pdf#page=3)从一段有限区间上的积分下界推出此后每个大尺度上的正负两段，利用一致增量估计控制长度。

[第 6 至 7 页](paper.pdf#page=6)证明上界。将递推展开两次，深度一奇一偶，末项符号恰好相反。挑选两个邻近尺度，用方差估计比较两次平均即可得到对数改进。所用整数系数线性形式 $p\log 2-q\log 3$ 的非零下界见 [Bondareva、Luchin 和 Salikhov 的定理 1](https://www.mathnet.ru/eng/cheb619)。

- [整数证书](checks/certificate.py)使用 $10^{40}$ 倍定点整数，按原定义生成数列，核查定位复根所需的不等式，并在 $X=960000$ 处将两项积分逐个单位区间求和。[第 8 至 9 页](paper.pdf#page=8)给出误差证明。按文中记号有 $\sigma X^\sigma |I_s(X)|>12$，所需超过的误差界为 9。
- [独立初段复核](checks/prefix.py)按正整数从小到大扫描，利用 $a_{j+1}$ 仅有两个可能值，逐一比对 $3F(0),\dots,3F(X-1)$ 共 960,000 项，并检查递推。最小值和最大值分别为 $-38687$、$24997$。

### Lean 核验范围

[重编脚本](checks/Replay.py)从空目录重建 27 个模块，核对 76 项公理报告。

- [KExist](lean/KExist.lean)构造贪心系统并证明唯一性。[KDelay](lean/KDelay.lean)与 [KGrowth](lean/KGrowth.lean)给出计数递推和误差界。[KHolder](lean/KHolder.lean)控制增量，[KGap](lean/KGap.lean)证明 $r\ge1$ 时有 $b_{j+r}-b_j\le6r+2$。正文只用易证的 $12r$。
- [KSmall](lean/KSmall.lean)证明计数误差与三条偏差都是 $o(n^\alpha)$，无需有限数值计算。
- [KLogKernel](lean/KLogKernel.lean)给出平滑和对消不等式。[KLogTransfer](lean/KLogTransfer.lean)在 `Data` 局部假设以及初值和参数限制下推出带权结论。丢番图估计、相邻收敛分数论证及具体代入由纸面证明。按第 7 节记号取 $z=\log x$，$W(t)=t^\gamma$。当 $t\ge z/2$ 时，归一后的单步误差至多 $9e^{-\alpha z/2}$，乘以 $N+p+q$ 后仍可忽略。式 (2)、(3) 给出的增量为 $O(z^{-\gamma})$，故常数足够大就满足代价假设。
- [KStrong.quantitative](lean/KStrong.lean)在 $\alpha$ 的平衡方程、数值夹逼与 [FiniteWitness](lean/KFinite.lean) 假设下，证明定理 1 的同步长段。后者要求一个根、根的数值范围及一个有限和的下界。[KMain](lean/KMain.lean)只用这个见证条件即可推出三列双向无界。有限计算、数值夹逼、根定位和舍入误差论证在 Lean 外完成。
- 第 9 节的 [KResidueSeed](lean/KResidueSeed.lean) 在同一见证条件下推出变换极限非零。[KSpectrum](lean/KSpectrum.lean) 用实部方程、数值范围及相位选择推导频率界，间距估计假设不同根对应不同整数对。[KTriangle](lean/KTriangle.lean) 验证两条无穷级数的界，并从观测不等式推出正负两部分的下界。移线、整数对的对应及傅里叶分析仍用纸笔证明。Lean 中完整的同步长段定理使用 $\lambda>9$。

在仓库根目录使用 Python 3.10 或更高版本，保留断言。两项算术核验只用标准库。积分核验共算 1,120,000 个权重，可能需要几分钟。重编证明使用[锁定的 Lean 环境](../../README.md#checks)。

~~~
python -B paper/mex-triple/checks/certificate.py
python -B paper/mex-triple/checks/prefix.py
lake env python -B paper/mex-triple/checks/Replay.py --replay
cd paper/mex-triple
tectonic paper.tex
~~~

## 来源

三条数列均由 Kimberling 于 2018 年 4 月 17 日提出。核对所用的是 [A299634](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A299/A299634.seq)、[A299635](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A299/A299635.seq)、[A299636](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A299/A299636.seq) 的固定记录，均标记为 #8。[Kimberling 与 Moses 第 108 页表 9](https://www.mathstat.dal.ca/FQ/Papers1/57-5/kimberling-moses.pdf#page=13)列出了这组递推。[Ashburn 第 6 节](https://arxiv.org/pdf/2611.36931v1#page=6)处理的是他们的例 12，连续两次取最小可用正整数，求和后还要加 $n$。

初稿及首次公开预印本均为 2026 年 12 月 27 日（东八区）。第二版同日公开。OpenAI Codex 协助数学推导、写作和核验。本稿未经同行评审。
