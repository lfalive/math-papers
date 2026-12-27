# 康威次素斐波那契序列中的素数频率

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/) · [English](README.md) · [版本](../../VERSIONS.md#subprime-runs)

## 非周期轨道的必要条件

从两个正整数开始，每次把前两项相加。若和为素数，原样保留。若和为合数，除以最小素因子。所有轨道是否最终周期仍待解决。

对不进入周期的轨道，可将尾部分段。每段有两次奇数和，随后是至少一次偶数和。记前 $N$ 段中素数和的次数为 $H_N$，两次奇和都是素数的段数为 $J_N$。合数经除法得到素数仍按合数计。本文证明

$$
H_N-2\theta N-2\eta J_N\longrightarrow+\infty,\qquad
\theta=0.316180751\ldots,\qquad \eta=0.086494442\ldots .
$$

因此**奇数和中**素数比例的下极限至少为 $\theta$。分母不包含偶数和。去掉固定数目的初始段，只对上式左边产生有界影响。

[Guy、Khovanova 和 Salazar 第 4 节](https://arxiv.org/pdf/1207.5099v2#page=7)已经给出了分段、最终互素性和相邻段最大值的四种倍率。本文将那四个倍率相乘，作为比较得到下界 $\log(3/2)/(2\log3)=0.184535\ldots$。新估计记录模三余数并使用十个线性形式。命题 4 的最优性限于放宽的实矩阵不等式系统，不能据此断言有实际整数轨道可以一直重复取等的回路。

## 相关频率估计

**2026 年 12 月 27 日补记。** [素数和与合数和的计数法](https://github.com/lefttosolve2/open-math-agents/blob/8ac22e4b8099151283bad4f7aa8d6a0c796ebd09/reductions/Arxiv.1207.5099.conjecture.R1.lean)及[按最小素因子加权的判据](https://github.com/lefttosolve2/open-math-agents/blob/009180db74e0017b4893fcbcaf8f67c40ed893f2/reductions/Arxiv.1207.5099.conjecture.R2.lean#L275-L302)见 Open Math Agents 仓库，源码分别归于 perturbedmuffin 和 qtyan0721。这里核对了命题，未重编该工程。

由第二个判据的逆否命题可知，非周期轨道的累计得分趋于正无穷。素数和计 9 分，奇合数和至少扣 4 分，偶合数和得零分。因此按本稿分段，累计得分至多为 $13H_N-8N+O(1)$，推出 $\liminf H_N/(2N)\ge4/13$。本稿提高了不区分因子大小时的比例门槛，并加上 $J_N$ 修正。原加权判据还区分了奇合数和的最小素因子。

## 核验范围

- **精确代数常数。** 正文由特征值导出三个倍率。[certificate.py](checks/certificate.py) 用有理区间检查了 216 种转移、560 个目标行和 1,946 个严格端点不等式。另有五个行向量恒等式在正文中代数证明。脚本核对其矩阵和特征多项式，并核对小数区间和舍入版表格。
- **Lean 有理数版本。** [SubprimeSlope](lean/SubprimeSlope.lean) 的 `SubprimeIndependent.Envelope.nonperiodic_frequency` 证明在正初值和非周期假设下存在一组满足 `ActualSegments` 的分段。`frequency` 在相同假设下对任意满足该条件的分段成立。对每个固定自然数 $K$，当 $N$ 充分大时都有 $25000H_N>15809N+4324J_N+K$。因此最终 $H_N/(2N)>0.31618+0.08648J_N/N$。精确代数倍率和实矩阵系统内的最优性是纸笔推导。
- **证明结构。** [SubprimeSegments](lean/SubprimeSegments.lean) 构造实际分段，[SubprimeEnvelope](lean/SubprimeEnvelope.lean) 以整数运算核对十个有理线性形式，[SubprimeOperator](lean/SubprimeOperator.lean) 从六种平均长度扩至全部长度，[SubprimeArithmetic](lean/SubprimeArithmetic.lean) 接入实际递推。Lean 核对了每个模三标签的两种符号，并以重复行将每组补齐三行。

## 复核

在仓库根目录使用[固定依赖](../../README.md#checks)及启用断言的 Python 3.10 以上版本运行。脚本在临时目录重编八个模块，核对 30 项公理输出。省略 `--replay` 只清点源码及输出数量。

```
lake env python -B paper/subprime-runs/checks/Replay.py --replay
python -B paper/subprime-runs/checks/certificate.py
cd paper/subprime-runs
tectonic paper.tex
```

初稿和首次公开预印本均为 2026 年 12 月 27 日（UTC+08）。OpenAI Codex 协助数学推导、写作和核验。本文未经同行评审。
