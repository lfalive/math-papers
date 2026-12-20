# Mathematical papers and Lean proofs

**lfalive** · [中文索引](#chinese) · [PDF history](VERSIONS.md) · [Reproduce the checks](#checks) · [Citation](#citation)

These research preprints cover additive combinatorics, number theory, probability and graph theory. Each paper links its proof, Lean modules and independent checks. The accompanying notes distinguish formal theorems, calculations and paper arguments. The preprints have not been peer reviewed.

The [Freiman paper](paper/freiman-lists/) brings together three studies of one labelling problem. Its Sidon subset bound doubles the constant in [Bailleul and Riblet, Theorem 2.2](https://arxiv.org/pdf/2605.03181v1#page=3). The [A-sequence construction](paper/a-sequence/) answers the threshold question on page 755 of [Yang’s 2009 paper](http://jmre.ijournals.cn/en/ch/reader/view_abstract.aspx?file_no=20090423&flag=1). See the [comparison and literature notes](paper/a-sequence/checks/literature.md).

## Papers

| Preprint | Main result | Files |
| --- | --- | --- |
| [Freiman homomorphisms with prescribed lists](paper/freiman-lists/) | Every $n$-element integer set contains a Sidon subset of size at least $(2/(3\sqrt 3)+o(1))\sqrt n$. A single map covers every residue on each of $k$ overlapping lists of size $k\exp(O(\sqrt{\log k}))$, even with prescribed offsets. | [PDF](paper/freiman-lists/paper.pdf) · [中文](paper/freiman-lists/README.zh.md) · [Lean](paper/freiman-lists/lean/) · [Checks](paper/freiman-lists/checks/) |
| [An A-sequence with reciprocal sum exceeding 2.0661062616](paper/a-sequence/) | An infinite construction exceeds $2.0661062616$. A shorter witness crosses Yang’s threshold of $2.0660$ at term 326. Lean verifies both bounds. The supremum remains undetermined. | [PDF](paper/a-sequence/paper.pdf) · [中文](paper/a-sequence/README.zh.md) · [Lean](paper/a-sequence/lean/) · [Checks](paper/a-sequence/checks/) |
| [A cubic criterion for fourth moments on sifted sets](paper/sifted-fourth/) | For every even moment $2h\ge4$, the paper characterizes uniform restriction estimates under the stated sieve hypotheses. Worst placements depend on the powers $\theta_p^{2h-1}$, fixed placements on local Fourier moments. | [PDF](paper/sifted-fourth/paper.pdf) · [中文](paper/sifted-fourth/README.zh.md) · [Lean](paper/sifted-fourth/lean/) · [Checks](paper/sifted-fourth/checks/) |
| [Avoiding a matching under limited independence](paper/matching-avoidance/) | For fair $4t$-wise independent endpoint bits on $r$ disjoint edges, the largest avoidance probability is asymptotic to $t!/r^t$ for fixed $t$. The paper gives the next term and treats biased sampling. | [PDF](paper/matching-avoidance/paper.pdf) · [中文](paper/matching-avoidance/README.zh.md) · [Lean](paper/matching-avoidance/lean/) · [Checks](paper/matching-avoidance/checks/) |
| [Simultaneous Sidon selections on overlapping intervals](paper/window-rulers/) | Lists of size $k^2\exp(O(\sqrt{\log k}))$ suffice for all $2k$ endpoints to be jointly Sidon on every window of $k$ consecutive rows. The exponent is sharp. Compatible prescribed rows are allowed at extra cost. | [PDF](paper/window-rulers/paper.pdf) · [中文](paper/window-rulers/README.zh.md) · [Lean](paper/window-rulers/lean/) · [Checks](paper/window-rulers/checks/) |
| [Sidon selections of pairs with prescribed sums](paper/sidon-pairs/) | For arbitrary distinct target sums, lists of size $Ck^{17/6}(\log k)^2$ suffice for all $2k$ endpoints to be jointly Sidon when $k$ is large. Up to $k^{2/3}$ compatible pairs can be prescribed. | [PDF](paper/sidon-pairs/paper.pdf) · [中文](paper/sidon-pairs/README.zh.md) · [Lean](paper/sidon-pairs/lean/) · [Checks](paper/sidon-pairs/checks/) |
| [A degree multiplicity bound for 2-domination](paper/quartile-domination/) | A linear bound proves the case $d_{\lceil n/4\rceil}\ge17$ of Graffiti.pc 389a with the first quartile index rounded up. Lean checks selected inequalities. The proof also uses a rational certificate. | [PDF](paper/quartile-domination/paper.pdf) · [中文](paper/quartile-domination/README.zh.md) · [Lean](paper/quartile-domination/lean/) · [Checks](paper/quartile-domination/checks/) |
| [Choosing pairs with distinct subset sums in both coordinates](paper/twin-selections/) | With both coordinates injective within each row of nonnegative pairs, $32s^5 2^s+1$ choices per row suffice. The exponential base is optimal. Disjoint prime-pair lists allow a smaller polynomial factor. | [PDF](paper/twin-selections/paper.pdf) · [中文](paper/twin-selections/README.zh.md) · [Lean](paper/twin-selections/lean/) · [Checks](paper/twin-selections/checks/) |
| [Sliding Sidon sequences with independent block translations](paper/translated-rulers/) | Eight slopes admit independent block translations. Without lists, stability against arbitrary integer perturbations of oscillation $H$ requires and admits a modulus $(2+o(1))H^3$. | [PDF](paper/translated-rulers/paper.pdf) · [中文](paper/translated-rulers/README.zh.md) · [Lean](paper/translated-rulers/lean/) · [Checks](paper/translated-rulers/checks/) |
| [Binary cubes in sets sifted by odd primes](paper/xor-cubes/) | For dense subsets of odd-prime indices, each dependent vertex saves a factor $O_d(1/\sqrt{\log H})$ in cube completion probability. A second prime constraint strengthens the estimate. | [PDF](paper/xor-cubes/paper.pdf) · [中文](paper/xor-cubes/README.zh.md) · [Lean](paper/xor-cubes/lean/) · [Checks](paper/xor-cubes/checks/) |
| [Fourth traces of prime Hankel matrices in short bands](paper/prime-hankel/) | A short-interval average of a four-form sieve gives fourth-trace bounds for arbitrary real coefficients. A grid variant counts rectangles of prime representations. | [PDF](paper/prime-hankel/paper.pdf) · [中文](paper/prime-hankel/README.zh.md) · [Lean](paper/prime-hankel/lean/) · [Checks](paper/prime-hankel/checks/) |
| [A thin partition of the primes for simultaneous Goldbach representations](paper/thin-primes/) | One fixed partition into thin classes serves overlapping intervals with an exceptional set. Lean verifies transfer and counting. Analytic estimates give the almost-all application. | [PDF](paper/thin-primes/paper.pdf) · [中文](paper/thin-primes/README.zh.md) · [Lean](paper/thin-primes/lean/) · [Checks](paper/thin-primes/checks/) |
| [Extending two Golomb rulers with prescribed row sums](paper/paired-rulers/) | The exact worst-case cost of extending two rulers by one row depends on additive relations among the prescribed sums. The paper gives constructions attaining the bound. | [PDF](paper/paired-rulers/paper.pdf) · [中文](paper/paired-rulers/README.zh.md) · [Lean](paper/paired-rulers/lean/) · [Checks](paper/paired-rulers/checks/) |
| [Disjoint prime pairs for 25,000 prescribed sums near a billion](paper/prime-interval/) | Lean certifies at least 100,000 ordered pairs for each of 33,554,432 even targets. Any list of up to 25,000 of these totals admits disjoint prime pairs, including repeated targets. | [PDF](paper/prime-interval/paper.pdf) · [中文](paper/prime-interval/README.zh.md) · [Lean](paper/prime-interval/lean/) · [Checks](paper/prime-interval/checks/) |
| [Sidon erasures in several prime-pair graphs](paper/sidon-erasures/) | After excluding a sparse set of even targets, a uniform bound controls how many Sidon sets are needed to erase representations for several targets. It also treats partial erasures. | [PDF](paper/sidon-erasures/paper.pdf) · [中文](paper/sidon-erasures/README.zh.md) · [Lean](paper/sidon-erasures/lean/) · [Checks](paper/sidon-erasures/checks/) |
| [A fixed Sidon set of small prime summands](paper/sidon-banks/) | A single Sidon set of small primes controls both summand size and multiplicity outside an exceptional set. The analytic estimate assumes Dirichlet GRH. Lean checks the transfer. | [PDF](paper/sidon-banks/paper.pdf) · [中文](paper/sidon-banks/README.zh.md) · [Lean](paper/sidon-banks/lean/) · [Checks](paper/sidon-banks/checks/) |

**Independent editions.** The [Sidon subset paper](paper/sidon-subsets/) and [cyclic image paper](paper/cyclic-representatives/) retain their own PDFs, sources and checks. The [numbering guide](paper/freiman-lists/README.md#crosswalk) links all three separate editions to the combined revision.

<a id="chinese"></a>

## 中文索引

这里收录 **lfalive** 的加法组合、数论、概率和图论预印本，均未经同行评审。各篇中文说明区分纸笔证明、Lean 已验证的结论和程序核算。可从[版本记录](VERSIONS.md)追溯初稿、各次修订及其新增结果。

[Freiman 同态整合稿](paper/freiman-lists/README.zh.md)统一讨论三种标号要求，其中 Sidon 子集下界将 [Bailleul 和 Riblet 定理 2.2](https://arxiv.org/pdf/2605.03181v1#page=3) 的常数提高一倍。[A 序列构造](paper/a-sequence/README.zh.md)回答了[杨仕椿 2009 年论文](http://jmre.ijournals.cn/en/ch/reader/view_abstract.aspx?file_no=20090423&flag=1)第 755 页的数值问题，具体对比见[文献核查](paper/a-sequence/checks/literature.md)。

| 中文说明 | 主要结果 | 论文 |
| --- | --- | --- |
| [带指定候选集的 Freiman 同态](paper/freiman-lists/README.zh.md) | 任意 $n$ 个不同整数中都有大小至少为 $(2/(3\sqrt 3)+o(1))\sqrt n$ 的 Sidon 子集。每表有 $k\exp(O(\sqrt{\log k}))$ 项时，同一映射可在 $k$ 张重叠表中分别覆盖所有余数，允许预设偏移。 | [PDF](paper/freiman-lists/paper.pdf) |
| [一个倒数和超过 2.0661062616 的 A 序列](paper/a-sequence/README.zh.md) | 无限构造的倒数和超过 $2.0661062616$，短构造在第 326 项超过杨仕椿提出的 $2.0660$。这两个下界均已用 Lean 验证，精确上确界仍未知。 | [PDF](paper/a-sequence/paper.pdf) |
| [筛集上傅里叶四次矩的立方和判据](paper/sifted-fourth/README.zh.md) | 在文中的筛维数与局部保留比例条件下，对每个偶数阶 $2h\ge4$ 给出统一限制估计的充要条件。任意放置时考察 $\theta_p^{2h-1}$ 的和，固定放置时考察局部傅里叶矩。 | [PDF](paper/sifted-fourth/paper.pdf) |
| [有限独立性下，漏掉一个匹配中全部边的最大概率](paper/matching-avoidance/README.zh.md) | 在 $r$ 条互不相交的边上等概率抽样端点。固定 $t$，要求 $4t$ 重独立时，漏掉所有边的最大概率渐近于 $t!/r^t$。正文给出第二项并处理有偏抽样。 | [PDF](paper/matching-avoidance/paper.pdf) |
| [重叠窗口中的联合 Sidon 选点](paper/window-rulers/README.zh.md) | 每行 $k^2\exp(O(\sqrt{\log k}))$ 个候选足以使每个连续 $k$ 行窗口中的 $2k$ 个端点共同满足 Sidon 条件，幂指数最优。另有延拓预设行的结果。 | [PDF](paper/window-rulers/paper.pdf) |
| [指定行和的 Sidon 配对选择](paper/sidon-pairs/README.zh.md) | 对任意 $k$ 个互异行和，当 $k$ 足够大时，每行 $Ck^{17/6}(\log k)^2$ 个候选就能使全部 $2k$ 个端点共同满足 Sidon 条件，还可预设至多 $k^{2/3}$ 个相容数对。 | [PDF](paper/sidon-pairs/paper.pdf) |
| [用度数的最大重数估计二重支配数](paper/quartile-domination/README.zh.md) | 线性上界覆盖 Graffiti.pc 猜想 389a 在 $d_{\lceil n/4\rceil}\ge17$ 时的情形，第一四分位的下标向上取整。另有有理数证书，Lean 验证部分不等式。 | [PDF](paper/quartile-domination/paper.pdf) |
| [从每行选一对数，让两列分别具有互异子集和](paper/twin-selections/README.zh.md) | 非负整数对的两个坐标在各行内分别单射时，每行有 $32s^5 2^s+1$ 个选择即足够，指数底数最优。互不相交的素数对表可改进多项式因子。 | [PDF](paper/twin-selections/paper.pdf) |
| [可逐块独立平移的滑动窗口 Sidon 序列](paper/translated-rulers/README.zh.md) | 八个斜率可共用逐块独立的平移。自由选点时，要求任意振幅为 $H$ 的整数扰动下仍保持 Sidon 性质，所需最小模数为 $(2+o(1))H^3$。 | [PDF](paper/translated-rulers/paper.pdf) |
| [奇素数筛下的二进制立方体](paper/xor-cubes/README.zh.md) | 对奇素数下标的稠密子集，每个依赖顶点使立方体补全概率多出 $O_d(1/\sqrt{\log H})$ 的因子。另加一个素数条件可进一步改进。 | [PDF](paper/xor-cubes/paper.pdf) |
| [短带上的素数 Hankel 矩阵四阶迹](paper/prime-hankel/README.zh.md) | 短区间平均的四个线性式筛给出适用于任意实权重的四阶迹上界。网格版本估计素数表示所成的矩形数。 | [PDF](paper/prime-hankel/paper.pdf) |
| [素数的固定稀疏分组与同时哥德巴赫表示](paper/thin-primes/README.zh.md) | 一个固定稀疏分组适用于重叠区间，允许例外偶数。Lean 验证迁移与计数，适用于几乎全部目标的解析估计见纸笔证明。 | [PDF](paper/thin-primes/paper.pdf) |
| [给定每行总和时，怎样同时延长两把哥隆尺](paper/paired-rulers/README.zh.md) | 两把哥隆尺延长一行时，最坏情况下精确排除多少选项取决于指定行和之间的加法关系。文中给出达到等号的构造。 | [PDF](paper/paired-rulers/paper.pdf) |
| [为十亿附近的 25,000 个指定偶数分配互不重复的素数对](paper/prime-interval/README.zh.md) | Lean 对 33,554,432 个指定偶数逐个验证至少 100,000 个有序分拆。从中选取任意至多 25,000 项，可分配互不重复的素数对，目标允许重复。 | [PDF](paper/prime-interval/paper.pdf) |
| [多个素数配对图的 Sidon 集删除问题](paper/sidon-erasures/README.zh.md) | 先剔除少量例外偶数，再统一估计同时抹去多个目标的素数分拆所需的 Sidon 集数。另处理部分删除。 | [PDF](paper/sidon-erasures/paper.pdf) |
| [用一个固定的 Sidon 素数集寻找小素加数](paper/sidon-banks/README.zh.md) | 固定的 Sidon 小素数集同时控制加数高度与分拆数量，允许例外。解析估计依赖 Dirichlet 广义黎曼猜想。Lean 验证迁移步骤。 | [PDF](paper/sidon-banks/paper.pdf) |

**独立版本。** [Sidon 子集](paper/sidon-subsets/README.zh.md)与[循环群满射](paper/cyclic-representatives/README.zh.md)仍保留各自的论文、源码和核验文件。三份独立稿与整合修订稿之间的关系见[编号对照](paper/freiman-lists/README.zh.md#crosswalk)。

<a id="citation"></a>

## Citation and previous versions · 引用与旧版

Use the paper’s `CITATION.cff` and the [version history](VERSIONS.md) to cite the PDF that actually contains the result. The record separates Git timestamps from GitHub activity and distinguishes the early A-sequence draft from the first PDF marked as a preprint. The original links to [the A-sequence preprint](https://github.com/lfalive/math-papers/blob/304d18f4cb0566da7f4c8f3e9c772609ce1d06ed/paper/note.pdf) and [the thin-partition paper](https://github.com/lfalive/math-papers/blob/304d18f4cb0566da7f4c8f3e9c772609ce1d06ed/paper/thin-primes/thin-primes.pdf) remain valid.

引用时请采用各目录的 `CITATION.cff`，同时注明实际载有结论的版本及完整提交号。重新编译或合并保留原稿记录，后续新增的结果以相应修订稿为准。本库不主张历史优先权。

OpenAI Codex assisted with mathematical arguments, formalization, checks and writing. No claim of historical priority is made. OpenAI Codex 协助数学推导、形式化、核算和写作。

<a id="checks"></a>

## Reproduce the checks · 复核方法

Use the pinned [Lean toolchain](lean-toolchain) and [Mathlib revision](lake-manifest.json). The commands below run from the repository root. Individual instructions are in each paper’s directory.

使用仓库锁定的 Lean 与 Mathlib 版本，在根目录执行下列命令。各篇目录也提供单独复核步骤。

<details>
<summary>Lean and Python commands · 展开复核命令</summary>

```sh
lake exe cache get
lake build
lake env lean paper/freiman-lists/checks/Check.lean
lake env lean paper/freiman-lists/checks/Bound.lean
python paper/freiman-lists/checks/exact.py
lake env lean paper/sidon-subsets/checks/Check.lean
python paper/sidon-subsets/checks/exact.py
lake env lean paper/cyclic-representatives/checks/Check.lean
python paper/cyclic-representatives/checks/exact.py
lake env lean paper/a-sequence/checks/Check.lean
python paper/a-sequence/checks/compare.py
python paper/a-sequence/checks/verify.py
lake env lean paper/sifted-fourth/checks/Check.lean
python paper/sifted-fourth/checks/exact.py
python paper/sifted-fourth/checks/higher.py
lake env lean paper/matching-avoidance/checks/Check.lean
python paper/matching-avoidance/checks/exact.py
lake env lean paper/window-rulers/checks/Check.lean
lake env lean paper/window-rulers/checks/CheckJoint.lean
lake env lean paper/window-rulers/checks/CheckPatches.lean
lake env lean paper/window-rulers/checks/CheckRolling.lean
python paper/window-rulers/checks/exact.py
python paper/window-rulers/checks/joint.py
python paper/window-rulers/checks/patches.py
python paper/window-rulers/checks/rolling.py
lake env lean paper/sidon-pairs/checks/Check.lean
lake env lean paper/sidon-pairs/checks/CheckAssigned.lean
python paper/sidon-pairs/checks/exact.py
python paper/sidon-pairs/checks/assigned.py
lake env lean paper/quartile-domination/checks/Check.lean
python paper/quartile-domination/checks/bound.py
lake env lean paper/twin-selections/checks/Check.lean
python paper/twin-selections/checks/exact.py
lake env lean paper/translated-rulers/checks/Check.lean
python paper/translated-rulers/checks/exact.py
python paper/translated-rulers/checks/profile.py
python paper/translated-rulers/checks/cells.py
lake env lean paper/xor-cubes/checks/Check.lean
python paper/xor-cubes/checks/exact.py
lake env lean paper/prime-hankel/checks/Check.lean
python paper/prime-hankel/checks/exact.py
lake env lean paper/thin-primes/checks/Check.lean
lake env lean paper/paired-rulers/checks/Check.lean
python paper/paired-rulers/checks/extremizers.py
lake env lean paper/sidon-erasures/checks/Check.lean
python paper/sidon-erasures/checks/exact.py
lake env lean paper/sidon-banks/checks/Check.lean
```

</details>

The [prime interval certificate](paper/prime-interval/) has a separate build because it uses large integers. Run `lake env python paper/prime-interval/checks/verify.py --replay`. Rebuild any PDF with `tectonic paper/<directory>/paper.tex`.

[素数区间证书](paper/prime-interval/README.zh.md)涉及大整数，需按上面的单独命令重放。论文源文件可用 Tectonic 编译。
