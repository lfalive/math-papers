# 素数对上的平行四边形方程

[论文](paper.pdf) · [LaTeX 源码](paper.tex) · [Lean 证明](lean/) · [算术复核](check.py) · [English](README.md) · [版本](../../VERSIONS.md#prime-parallelogram)

## 哪些素数对足以确定函数

设复值函数 $f$ 满足 $f(1)=1$，且对互素的 $a,b$ 有 $f(ab)=f(a)f(b)$。要求对所有素数 $p>q$ 成立

$$
f(p+q)+f(p-q)=2f(p)+2f(q).
$$

[定理 1](paper.pdf#page=1) 证明在正整数上恰有两解。一个是 $n^2$，另一个在奇数处取 1，在模 4 余 2 处取 0，在 4 的倍数处取 4。给定 $f(0)=0$ 后，只要再检验任意一组 $p=q$ 的方程，就只剩平方函数。

[Pak 与 Kang](https://arxiv.org/abs/2302.04037v3) 在允许两素数相等时的证明用到了二元哥德巴赫猜想。[Park 的综述定理 3.8](https://krims.kangwon.ac.kr/cms/etcResourceDown.do?key=%24cms%24IwfVAZgOgBwEwGZA&site=%24cms%24NYJwlgtgzkA#page=6) 提出能否去掉这项假设。本文用一张小表和筛法，先确定全部素数处的函数值，再从某个合适的倍数恢复高次素幂处的值。可看 [10,201 的例子](paper.pdf#page=5)。

[定理 2](paper.pdf#page=6) 还说明可以把方程取得多稀。对每个充分大的素数 $p$ 选一个较小素数 $q$，只在一列增长速度可任意快的素数处各添一道方程，就能保留恰好两解。反过来，如果只在有限多个 $p$ 处选了多道方程，即使加入全部对角方程也会留下无穷多个乘性解。

## 只用远处的和来确定函数值

去掉乘性，规定零和素数处的值为平方。对每对素数 $p\ge q$ 连接 $p+q$ 与 $p-q$。取 $I=[2X,2X+X/(\log X)^B]$，只保留和属于 $2I$ 的方程。对几乎所有 $2\le m\le X$，要让 $f(2m)$ 的值不再唯一，需要删除的和的最少个数，渐近等于 $I$ 中使 $y\pm m$ 同为素数的 $y$ 的个数。

[定理 3 与推论 1](paper.pdf#page=8) 构造长度至多为七、内部顶点两两不交的路径。例外数可节省任意固定次对数因子。证明用到素数的定量 Gowers 一致性，允许个别目标例外，仍未证明二元哥德巴赫猜想。[七步例子](paper.pdf#page=12) 只用 400,000 与 420,000 之间的和就能确定 $f(66)$。

## 复核范围

三条定理的纸笔证明均不假设素数模式猜想。Lean 4.36.0 已核验两个模型、初值代数、[表 1](Offsets.tex) 的 47 行、到 10,000 的归纳，以及从两个算术前提推出全部解分类和对角结论的步骤。两个前提是 [PTransfer.lean](lean/PTransfer.lean) 中的 `PrimeStep` 和 `PowerStep`，由论文引理 4、5 在纸面证明。稀疏检验与不交路径也属于纸笔证明。

使用仓库锁定的 Mathlib 依赖，在仓库根目录运行

```sh
python -B paper/prime-parallelogram/check.py
lake env python -B paper/prime-parallelogram/lean/verify.py
tectonic paper/prime-parallelogram/paper.tex
```

算术检查只用 Python 标准库，逐项比较表中的 85 对素数和 Lean 见证，试除验证素性，检查两处实例和初等数值界。Lean 复核在全新临时目录中编译四个模块，检查 25 项声明的公理依赖。

初稿和首次公开预印本日期均为 2026 年 12 月 27 日。预印本未经同行评审。OpenAI Codex 协助研究、形式化、核验和写作。
