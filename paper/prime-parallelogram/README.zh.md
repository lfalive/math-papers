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

[首版](https://github.com/lfalive/math-papers/blob/b09fd1eb5752491857f4267c9534f92d21c96cf4/paper/prime-parallelogram/paper.pdf)给出了三条定理的纸笔证明，Lean 在两条算术前提下核验了分类。第二版新增[附录 A](paper.pdf#page=13)，给出基于拉马努金和的另一种筛法。两项前提均已在 Lean 中证明，[定理 1](paper.pdf#page=1) 的乘性分类及对角结论已完整形式化。稀疏检验与不交路径仍为纸笔证明。

- [PPrime](lean/PPrime.lean) 证明每个整数 $x>10{,}000$ 都有更小的奇素数 $q$，使 $x+q$ 和 $x-q$ 都没有大于 $10{,}000$ 的高次素幂因子。
- [PLift](lean/PLift.lean) 的提升适用于每个 $n=\ell^j$，其中 $\ell$ 为素数且 $j\ge2$。当 $\ell=2$ 时取 $Y=n$，否则取 $Y=4n$。可以指定任一不超过 $Y$ 且异于 $\ell$ 的奇素数 $q$，相应的较大素数 $p$ 可任意大。
- 分类与对角结论见 `PrimeLaw.strict_solutions`、`PrimeLaw.with_one_diagonal` 和 `PrimeLaw.all_pairs`。两项算术输入用到了 Mathlib 的切比雪夫下界和固定模算术级数素数定理。

使用仓库锁定的 Mathlib 依赖，在仓库根目录运行

```sh
python -B paper/prime-parallelogram/check.py
lake env python -B paper/prime-parallelogram/lean/verify.py --replay
tectonic paper/prime-parallelogram/paper.tex
```

算术检查只用 Python 标准库，逐项比较表中的 85 对素数和 Lean 见证，试除验证素性，检查两处实例和初等数值界。Lean 4.36.0 在全新临时目录中编译 16 个模块，检查 111 项声明的公理依赖。加 `--replay` 时还会调用 Lean 检查器重放本地声明。

初稿、首次公开预印本和第二版日期均为 2026 年 12 月 27 日。附录 A 与完整形式化首次见于第二版。预印本未经同行评审。OpenAI Codex 协助研究、形式化、核验和写作。
