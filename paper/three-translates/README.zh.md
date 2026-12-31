# 三个平移的二次交叠上界

lfalive · [预印本](https://github.com/lfalive/math-papers/blob/edee57acba370b5d304e80c2c3cb6d3f1dd99203/paper/three-translates/paper.pdf) · [English](README.md) · [LaTeX 源码](paper.tex) · [证明与核验](checks/) · [引用信息](CITATION.cff) · [版本记录](../../VERSIONS.md#three-translates)

初稿与首份公开预印本均为 2027 年 1 月 1 日，按北京时间记。本文未经同行评审。

## 为什么三个平移就够

设 $g$ 是整数上取值于 $[0,1]$ 的有限支集函数。记 $M=\sum_x g(x)$，$\tau_a g(x)=g(x-a)$。当正整数 $T$ 满足 $M\ge75T/4$ 时，[定理 1](paper.pdf#page=1) 给出两个整数 $0\le u\le t\le T$，使得

$$
\left\|\tfrac13g+\tfrac16\tau_u g+\tfrac12\tau_t g\right\|_2^2
\le M-\tfrac T2-\tfrac7{18}(M-\|g\|_2^2).
$$

若 $g$ 是长度为 $M$ 的区间指示函数，在 $[0,T]$ 中任意选取平移并分配概率，最多也只能节省 $T/2$。对一般集合，哪怕 $M/T$ 任意大，[Konyagin 与 Lev 的构造](https://doi.org/10.1007/s11856-010-0029-6)仍能使任意两个平移的混合都达不到这一节省量。证明先按平移损失选模数，再用损失相对模数的缺额确定短平均的长度。[第 2 节](paper.pdf#page=2)也给出实轴上的结论。

## 选出指定数量的不同平移

[定理 4](paper.pdf#page=4)把不等式用于集合 $B$ 的滑窗计数，允许按上限截断。在 $[0,T+W)$ 内可以恰好选出 $W$ 个不同平移，控制有序非对角交叠总和

$$
F(B,A)=\sum_{a,a'\in A,\ a\ne a'} |(B+a)\cap(B+a')|.
$$

[定理 5](paper.pdf#page=5)求出最坏集合 $B$ 下归一化费用 $NF(B,A)/(|A|Y)^2$ 的最小值在极限中的精确上界。设 $N\log N=o(Y^2)$、$Y=o(N)$、$B\subset[0,N)$、$|B|\le bY$，且对所有区间一致有 $|B\cap J|\le(c|J|/N+o(1))Y$。当 $0<b\le c$、$0<\theta\le4b/(75c)$ 时，在 $[0,\theta N]$ 取 $k\to\infty$ 个不同平移、$k=o(N)$，该界为 $cb-\theta c^2/2$。若还要求平移构成 Sidon 集，则 $k^3=o(N)$ 时该界不变。

## 粗合数平移的条件应用

[推论 6](paper.pdf#page=6)以两条明确的区间计数上界为前提。若 $N\ge10^{12}$、$Y\ge4\cdot10^6$，归一化费用至多 **13.496734**。若另有 $|B|\le2.733578Y$，费用至多 **10**。[第 5 节](paper.pdf#page=7)用人工构造的集合说明，仅凭这两条区间上界，保证费用 10 的系数不能提高到 $2.733594$。

算术应用取偶数 $N$，令 $Y$ 为二元哥德巴赫主项。$B$ 是满足最小素因子至少为 $N^{50/309}$ 且 $N-m$ 为素数的合数 $m$ 所成的集合。引用的区间界推导[使用狄利克雷广义黎曼猜想](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/133b0fd6fb5b3285b5bdd7ed7fb04e57d9f34391/lean/Conjectures/Goldbach/RoughShiftUniformCost/Part021.lean#L9)。实际集合满足费用 10 所需数量界仍待证。[以往的数值界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/133b0fd6fb5b3285b5bdd7ed7fb04e57d9f34391/lean/Conjectures/Goldbach/RoughShiftUniformCost/Part034.lean#L177)还把平移限制在两段端区间，本文允许在整个 $[0,N/100]$ 取平移。

## 核验

[第 6 节](paper.pdf#page=8)说明 19 个 Lean 模块的核验范围。[TrSlope](checks/TrSlope.lean) 证明整数平移的选择不等式，[TrFixed](checks/TrFixed.lean) 证明给定数量的选取界，[TrSharp](checks/TrSharp.lean) 从区间上界推出数值结论，另有固定两端的版本。75 项公理查询仅涉及标准公理，19 个模块均已独立内核重放。实轴推广、最优性与渐近结论为纸笔推导，筛法输入和算术应用中另取 Sidon 子集的步骤引用外部结果。

使用 Python 3.10 或更高版本、仓库锁定的 Lean 4.36.0 与 Mathlib。[Examples.py](checks/Examples.py) 检查十个分块例子、13,300 组平移选取和有理常数。下列命令从仓库根目录执行。

~~~sh
python -B paper/three-translates/checks/Examples.py
lake env python -B paper/three-translates/checks/Replay.py --replay --kernel
cd paper/three-translates
tectonic paper.tex
~~~

OpenAI Codex 协助了数学推导、写作、代码和核验。
