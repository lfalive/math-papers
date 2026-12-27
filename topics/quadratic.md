<a id="english"></a>

# Quadratic rings

[All topics](../README.md#papers) · [中文导读](#chinese) · [PDF history](../VERSIONS.md#topic-quadratic) · [Checks](../README.md#checks)

### [Traceless splittings with Gaussian prime determinants](../paper/gaussian-trace/README.md)

With both traces constrained, even a locally soluble pair of prescribed prime determinants can fail integrally. The paper proves existence in seven residue classes modulo $1+i$, gives a power saving for the remaining class and leaves pointwise existence open. Lean covers the identity class for determinant modulus up to 16. An independent C check reaches 4096.

[PDF](../paper/gaussian-trace/paper.pdf) · [Lean](../paper/gaussian-trace/lean/) · [Replay](../paper/gaussian-trace/checks/Replay.py) · [Versions](../VERSIONS.md#gaussian-trace)

### [Sums of two irreducibles in imaginary quadratic rings of class number two](../paper/class-two-sums/README.md)

In imaginary quadratic rings of class number two, all targets divisible by every prime ideal of norm two have infinitely many representations. For series over $\mathbb Z[\sqrt{-5}]$ Lean proves an exact criterion with a bound on the smaller constant norm. The number of possible exceptional constants in a disk of radius $Y$ is $O(Y^{14/25}(\log Y)^{12})$. Pointwise existence at odd norm remains open.

[PDF](../paper/class-two-sums/paper.pdf) · [Lean](../paper/class-two-sums/lean/) · [Replay](../paper/class-two-sums/checks/Replay.py) · [§10A](../paper/class-two-sums/cells/README.md) · [Versions](../VERSIONS.md#class-two-sums)

---

<a id="chinese"></a>

## 二次整数环

[全部分类](../README.md#chinese) · [English](#english) · [本类版本](../VERSIONS.md#topic-quadratic) · [复核方法](../README.md#checks)

### [高斯整数上行列式为素元的零迹分解](../paper/gaussian-trace/README.zh.md)

两个加数都限定零迹后，指定的素行列式对即使处处局部可解，也可能整体无解。纸笔证明覆盖模 $1+i$ 的七类目标，并对单位矩阵剩余类给出例外集的幂次节省。该类逐点存在性仍开放，Lean 覆盖行列式模长至 16，另有 C 核验至 4096。

[PDF](../paper/gaussian-trace/paper.pdf) · [Lean](../paper/gaussian-trace/lean/) · [重编](../paper/gaussian-trace/checks/Replay.py) · [版本](../VERSIONS.md#gaussian-trace)

### [类数为二的虚二次整数环中两个不可约元之和](../paper/class-two-sums/README.zh.md)

类数为二的虚二次整数环中，被所有范数二的素理想整除的每个元素都能用无穷多对不可约元表示。对 $\mathbb Z[\sqrt{-5}]$ 上的幂级数，Lean 证明给定较小常数范数上限后的充要判据。半径 $Y$ 的圆盘内，常数项的可能例外数为 $O(Y^{14/25}(\log Y)^{12})$。奇范数逐点存在性仍待证明。

[PDF](../paper/class-two-sums/paper.pdf) · [Lean](../paper/class-two-sums/lean/) · [重编](../paper/class-two-sums/checks/Replay.py) · [第 10A 节](../paper/class-two-sums/cells/README.md) · [版本](../VERSIONS.md#class-two-sums)

[回到分类](../README.md#chinese) · [All topics](../README.md#papers)
