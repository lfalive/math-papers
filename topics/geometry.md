<a id="english"></a>

# Discrete geometry

[All topics](../README.md#papers) · [中文导读](#chinese) · [PDF history](../VERSIONS.md#topic-geometry) · [Checks](../README.md#checks)

### [Sharp power bounds for cube tours in dimensions at least 13](../paper/cube-tours/README.md)

For every $d\ge13$, each finite set in the unit cube has a cyclic ordering with the sum of the $d$th powers of the edge lengths at most $2d^{d/2}$. Two opposite corners attain the bound. Nested sets of long jumps give the estimate at $d=13$. The independent Lean proof starts at $d=28$.

[PDF](../paper/cube-tours/paper.pdf) (19 pages) · [LaTeX](../paper/cube-tours/paper.tex) · [Lean](../paper/cube-tours/lean/) · [Exact checks](../paper/cube-tours/verify.py) · [Second calculation](../paper/cube-tours/audit.py) · [Versions](../VERSIONS.md#cube-tours)

### [Odd scalar projections of stacks over a planar set](../paper/odd-projections/README.md)

Every nonempty set of at most eleven points in three dimensions admits a linear functional with an odd number of distinct values. This also holds with at most four points outside one plane. In a further Lean theorem the lowest layer is arbitrary and the higher sections are centrally symmetric with centres varying affinely in height. For stacks over a fixed planar base, one criterion uses the directions of collinear triples. For arbitrary bases one can test field degrees, complex embeddings or consecutive height gaps. It suffices that all the gaps lie in $[s,2s]$ for some $s>0$. For unequal layers we cover two planes and four parallel planes with singleton outer layers when each inner layer is in convex position.

[PDF](../paper/odd-projections/paper.pdf) (32 pages) · [LaTeX](../paper/odd-projections/paper.tex) · [Lean](../paper/odd-projections/lean/) · [Checks](../paper/odd-projections/verify.py) · [Examples](../paper/odd-projections/FieldExamples.py) · [Versions](../VERSIONS.md#odd-projections)

---

<a id="chinese"></a>

## 离散几何

[全部分类](../README.md#chinese) · [English](#english) · [本类版本](../VERSIONS.md#topic-geometry) · [复核方法](../README.md#checks)

### [单位立方体巡回的精确幂和界](../paper/cube-tours/README.zh.md)

在 $d\ge13$ 维单位立方体中，任意有限点集都有逐点一次的巡回，使各边长度的 $d$ 次幂之和不超过 $2d^{d/2}$。两个对径角点取等。第 13 维用长跳跃起点集的嵌套关系，独立 Lean 证明覆盖 $d\ge28$。

[PDF](../paper/cube-tours/paper.pdf) (19 页) · [源码](../paper/cube-tours/paper.tex) · [Lean](../paper/cube-tours/lean/) · [精确核验](../paper/cube-tours/verify.py) · [独立重算](../paper/cube-tours/audit.py) · [版本](../VERSIONS.md#cube-tours)

### [平面点集的多层堆叠与奇数标量投影](../paper/odd-projections/README.zh.md)

三维空间中任意非空有限点集若至多有十一点，就有非零线性泛函取得奇数个不同的值。即使总点数不限，只要某平面外至多四点也成立。另有 Lean 定理允许最低层任取，其余各层中心对称，对称中心随高度仿射变化。沿不同高度堆叠同一平面点集时，底面的共线三元组给出方向判据。对任意底面，可用域扩张次数、复嵌入或相邻间距检验高度。例如全部相邻间距都在某个 $[s,2s]$ 内便足够，其中 $s>0$。底面可变时，任意两个平面都可。四个平行层若两端各一点且两个内层分别处于凸位置，也必有奇数投影。

[PDF](../paper/odd-projections/paper.pdf) (32 页) · [源码](../paper/odd-projections/paper.tex) · [Lean](../paper/odd-projections/lean/) · [核验](../paper/odd-projections/verify.py) · [例算](../paper/odd-projections/FieldExamples.py) · [版本](../VERSIONS.md#odd-projections)

[回到分类](../README.md#chinese) · [All topics](../README.md#papers)
