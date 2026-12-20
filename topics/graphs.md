<a id="english"></a>

# Probability and graph theory

[All topics](../README.md#papers) · [中文导读](#chinese) · [PDF history](../VERSIONS.md#topic-graphs) · [Checks](../README.md#checks)

In the matching problem, a random set must avoid selecting both ends of any edge. In 2-domination, every unselected vertex must have at least two selected neighbours.

### [Avoiding a matching under limited independence](../paper/matching-avoidance/README.md)

For fair $4t$-wise independent endpoint bits on $r$ disjoint edges, the largest avoidance probability is asymptotic to $t!/r^t$ for fixed $t$. The paper gives the next term and treats biased sampling.

[PDF](../paper/matching-avoidance/paper.pdf) (11 pages) · [LaTeX](../paper/matching-avoidance/paper.tex) · [Lean](../paper/matching-avoidance/lean/) · [Checks](../paper/matching-avoidance/checks/) · [Versions](../VERSIONS.md#matching-avoidance)

### [A degree multiplicity bound for 2-domination](../paper/quartile-domination/README.md)

For connected simple graphs of order $n>2$, a bound using degree multiplicity proves the case $d_{\lceil n/4\rceil}\ge17$ of Graffiti.pc 389a with the quartile index rounded up. The argument uses a rational certificate. Lean checks selected inequalities.

[PDF](../paper/quartile-domination/paper.pdf) (10 pages) · [LaTeX](../paper/quartile-domination/paper.tex) · [Lean](../paper/quartile-domination/lean/) · [Checks](../paper/quartile-domination/checks/) · [Versions](../VERSIONS.md#quartile-domination)

---

<a id="chinese"></a>

## 概率与图论

[全部分类](../README.md#chinese) · [English](#english) · [本类版本](../VERSIONS.md#topic-graphs) · [复核方法](../README.md#checks)

匹配问题问随机选点后，每条边都至少漏掉一个端点的概率有多大。二重支配问题问最少选多少点，才能让每个未选点至少有两个邻点入选。

### [有限独立性下，漏掉一个匹配中全部边的最大概率](../paper/matching-avoidance/README.zh.md)

在 $r$ 条互不相交的边上等概率抽样端点。固定 $t$，要求 $4t$ 重独立时，漏掉所有边的最大概率渐近于 $t!/r^t$。正文给出第二项并处理有偏抽样。

[PDF](../paper/matching-avoidance/paper.pdf) (11 页) · [源码](../paper/matching-avoidance/paper.tex) · [Lean](../paper/matching-avoidance/lean/) · [复核](../paper/matching-avoidance/checks/) · [版本](../VERSIONS.md#matching-avoidance)

### [用度数的最大重数估计二重支配数](../paper/quartile-domination/README.zh.md)

对顶点数 $n>2$ 的连通简单图，用度数的最大重数给出二重支配数上界，覆盖 Graffiti.pc 389a 上取整版中 $d_{\lceil n/4\rceil}\ge17$ 的情形。证明使用有理数证书，Lean 核验部分不等式。

[PDF](../paper/quartile-domination/paper.pdf) (10 页) · [源码](../paper/quartile-domination/paper.tex) · [Lean](../paper/quartile-domination/lean/) · [复核](../paper/quartile-domination/checks/) · [版本](../VERSIONS.md#quartile-domination)

[回到分类](../README.md#chinese) · [All topics](../README.md#papers)
