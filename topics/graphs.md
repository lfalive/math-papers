<a id="english"></a>

# Probability and graph theory

[All topics](../README.md#papers) · [中文导读](#chinese) · [PDF history](../VERSIONS.md#topic-graphs) · [Checks](../README.md#checks)

In the colouring problem, each edge distinguishes its ends by counting its own colour at both ends. In the matching problem, a random set must avoid selecting both ends of any edge. In 2-domination, every unselected vertex must have at least two selected neighbours.

### [Two locally irregular total colours from a cut of the same-parity edges](../paper/total-colours/README.md)

Retain only the edges whose endpoint degrees in the original graph $G$ have the same parity. If the resulting graph $H$ has maximum degree at most four, then a locally irregular total colouring of $G$ with two colours exists. The degrees of $G$ can be arbitrarily large. The revision adds a fixed-score test on every graph and a sharp score bound on triangle joins. Theorems 7–9 have paper and Lean proofs.

[Preprint](../paper/total-colours/paper.pdf) · [Lean theorem](../paper/total-colours/lean/FourColors.lean) · [Verification](../paper/total-colours/verify.py) · [Versions](../VERSIONS.md#total-colours)

### [Avoiding a matching under limited independence](../paper/matching-avoidance/README.md)

For fair $4t$-wise independent endpoint bits on $r$ disjoint edges, the largest avoidance probability is asymptotic to $t!/r^t$ for fixed $t$. The paper gives the next term and treats biased sampling.

[PDF](../paper/matching-avoidance/paper.pdf) (11 pages) · [LaTeX](../paper/matching-avoidance/paper.tex) · [Lean](../paper/matching-avoidance/lean/) · [Checks](../paper/matching-avoidance/checks/) · [Versions](../VERSIONS.md#matching-avoidance)

### [A degree multiplicity bound for 2-domination](../paper/quartile-domination/README.md)

The first preprint treats $q=d_{\lceil n/4\rceil}\ge17$ in Graffiti.pc 389a. The first revision of 26 December extends this to $q\ge16$ and $q\le4$. The next two revisions prove $q\ge17$ and then $q\ge16$ in Lean. The fourth revision adds a complete Lean proof for $q=4$, leaving $5\le q\le15$ under both conventions. For minimum degree at least three, $n\le8m$ implies $\gamma_2<3.997695m$ and $n\le56m$ implies $\gamma_2\le15.997117m$. The fifth revision proves the latter bound and excludes any counterexample at $q=15$ with a vertex of degree at most two in Lean. The paper also settles $q=15$ for all graphs without four-cycles, and for graphs with pairwise edge-disjoint triangles and four-cycles.

[PDF](../paper/quartile-domination/paper.pdf) (87 pages) · [LaTeX](../paper/quartile-domination/paper.tex) · [Lean](../paper/quartile-domination/lean/) · [Checks](../paper/quartile-domination/checks/) · [Versions](../VERSIONS.md#quartile-domination)

---

<a id="chinese"></a>

## 概率与图论

[全部分类](../README.md#chinese) · [English](#english) · [本类版本](../VERSIONS.md#topic-graphs) · [复核方法](../README.md#checks)

全着色要求每条边在自身颜色下区分两个端点的得分。匹配问题问随机选点后，每条边都至少漏掉一个端点的概率有多大。二重支配问题问最少选多少点，才能让每个未选点至少有两个邻点入选。

### [用同奇偶边子图的割构造局部不规则二色全着色](../paper/total-colours/README.zh.md)

在原图 $G$ 中只保留两端度数奇偶相同的边。若所得子图 $H$ 最大度至多四，则 $G$ 有局部不规则二色全着色，原图度数无上限。修订版补入适用于任意图的指定得分判据及三角形簇上的精确得分限制。定理 7 至 9 均有纸笔证明和 Lean 证明。

[预印本](../paper/total-colours/paper.pdf) · [Lean 定理](../paper/total-colours/lean/FourColors.lean) · [复验](../paper/total-colours/verify.py) · [版本](../VERSIONS.md#total-colours)

### [有限独立性下，漏掉一个匹配中全部边的最大概率](../paper/matching-avoidance/README.zh.md)

在 $r$ 条互不相交的边上等概率抽样端点。固定 $t$，要求 $4t$ 重独立时，漏掉所有边的最大概率渐近于 $t!/r^t$。正文给出第二项并处理有偏抽样。

[PDF](../paper/matching-avoidance/paper.pdf) (11 页) · [源码](../paper/matching-avoidance/paper.tex) · [Lean](../paper/matching-avoidance/lean/) · [复核](../paper/matching-avoidance/checks/) · [版本](../VERSIONS.md#matching-avoidance)

### [用度数的最大重数估计二重支配数](../paper/quartile-domination/README.zh.md)

首版覆盖 Graffiti.pc 389a 中 $q=d_{\lceil n/4\rceil}\ge17$ 的情形。12 月 26 日第一次修订覆盖 $q\ge16$ 与 $q\le4$。第二、三次修订依次在 Lean 中证明 $q\ge17$ 和 $q\ge16$ 的情形。第四次修订补齐 $q=4$ 的完整 Lean 证明，两版共同未决范围缩至 $5\le q\le15$。对最小度至少为三的非空有限简单图，$n\le8m$ 时有 $\gamma_2<3.997695m$，$n\le56m$ 时有 $\gamma_2\le15.997117m$。第五次修订在 Lean 中证明后一界，并排除第 15 档有度数至多二的点的情形。论文另证明第 15 档无四边形的情形，也覆盖三角形和四边形两两边不交的图。

[PDF](../paper/quartile-domination/paper.pdf) (87 页) · [源码](../paper/quartile-domination/paper.tex) · [Lean](../paper/quartile-domination/lean/) · [复核](../paper/quartile-domination/checks/) · [版本](../VERSIONS.md#quartile-domination)

[回到分类](../README.md#chinese) · [All topics](../README.md#papers)
