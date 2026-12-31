# PDF history · 论文版本

Each entry links to the first commit containing that PDF at its original path. Times are UTC+08:00. **Git** is the committer timestamp. **GitHub** is the push time in [repository activity](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100), matched by the full commit ID. The clocks can differ. The original data were checked on 20 December 2026. Entries from 26 December 2026 onward were checked on the indicated dates. Each link to a push feed identifies the event by number. A dash means that no activity timestamp was verified. Activity feeds are temporary. The links to files and commits pin the contents.

下表区分 Git 记录的提交时间和 GitHub 记录的推送时间，均按东八区列示。日期取两者共同所在日。链接固定到该版 PDF 首次出现的完整提交号和当时路径。旧记录于 2026 年 12 月 20 日核对。自 2026 年 12 月 26 日起的条目在各自日期核对。新记录附平台活动编号，横线表示未核实活动时间。平台动态会滚动，早期事件可能无法从当前列表查到。新结论从实际载有它的版本起算，早期稿件的日期不能覆盖后来的补充。本文库不主张历史优先权。

For a citation, use the paper’s citation file, the version containing the result and the linked commit. A change of filename or of the preprint label is identified separately. The entries describe changes within each paper, without asserting priority over other authors.

<a id="topics"></a>

[All topics](README.md#papers) · [中文索引](README.md#chinese)

[Integer sets and sequences / 整数集与序列](#topic-sets) · [Discrete geometry / 离散几何](#topic-geometry) · [Sieves and Fourier analysis / 筛法与傅里叶分析](#topic-sieves) · [Quadratic rings / 二次整数环](#topic-quadratic) · [Probability and graph theory / 概率与图论](#topic-graphs) · [Sidon selections and Golomb rulers / Sidon 选点与哥隆尺](#topic-rulers) · [Goldbach representations / 哥德巴赫表示](#topic-goldbach)

<a id="topic-sets"></a>

## Integer sets and sequences · 整数集与序列

[Reading guide](topics/sets.md) · [中文导读](topics/sets.md#chinese) · [All topics](#topics)

<a id="freiman-lists"></a>

### [Freiman homomorphisms with prescribed lists](paper/freiman-lists/README.md)

[带指定候选集的 Freiman 同态](paper/freiman-lists/README.zh.md)

The [combined revision](paper/freiman-lists/paper.pdf) of 20 December 2026 uses the last independent [Sidon subset](#sidon-subsets), [cyclic image](#cyclic-representatives) and list papers of 19 December. The [numbering guide](paper/freiman-lists/README.md#crosswalk) gives the original and current references.

12 月 20 日整合稿沿用候选集论文的标题和位置，把 19 日三份独立稿放在同一论证中。原论文的日期和链接保留如下，另见[结论编号对照](paper/freiman-lists/README.zh.md#crosswalk)。

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First](https://github.com/lfalive/math-papers/blob/980792e493855a0d0f5aff0fb2a5b0a3710306f8/paper/freiman-lists/paper.pdf) | 2026-12-19 | [09:46:55](https://github.com/lfalive/math-papers/commit/980792e493855a0d0f5aff0fb2a5b0a3710306f8) | 09:47:03 | A common map covers every label on each of $k$ lists of size $k\exp(O(\log k/\log\log k))$.<br>同一映射在每张表上取遍所有标号，初稿所需表长为 $k\exp(O(\log k/\log\log k))$。 |
| [Revision](https://github.com/lfalive/math-papers/blob/2fe12cae2de7860945b233055a0457963c2c3b09/paper/freiman-lists/paper.pdf) | 2026-12-19 | [10:04:14](https://github.com/lfalive/math-papers/commit/2fe12cae2de7860945b233055a0457963c2c3b09) | 10:04:21 | The exponent inside the exponential drops to $O(\sqrt{\log k\log\log k})$. Free Sidon representatives use $(16+o(1))k^2$ entries.<br>指数项改进为 $O(\sqrt{\log k\log\log k})$，自由标号的 Sidon 代表元只需 $(16+o(1))k^2$ 项。 |
| [Revision](https://github.com/lfalive/math-papers/blob/4d0bb262cfec872b6d2ddbf4dab7b769f5c7fd28/paper/freiman-lists/paper.pdf) | 2026-12-19 | [10:23:01](https://github.com/lfalive/math-papers/commit/4d0bb262cfec872b6d2ddbf4dab7b769f5c7fd28) | 10:23:08 | The exponent becomes $O(\sqrt{\log k})$ with prescribed offsets. The free-label bound drops to $12.983k^2$ for large $k$.<br>指定偏移时的指数项降至 $O(\sqrt{\log k})$，充分大时自由标号仅需 $12.983k^2$ 项。 |
| [Combined](https://github.com/lfalive/math-papers/blob/bc2045b8911a7d44a4bd115373b2452c06c3df78/paper/freiman-lists/paper.pdf) | 2026-12-20 | [19:26:54](https://github.com/lfalive/math-papers/commit/bc2045b8911a7d44a4bd115373b2452c06c3df78) | 19:28:05 | Integrates three preprints with one projection argument and a [numbering guide](paper/freiman-lists/README.md#crosswalk). The separate theorems date to the earlier PDFs.<br>三稿合并，统一投影论证并附[编号对照](paper/freiman-lists/README.zh.md#crosswalk)。各项结果仍归于原来载有它的独立版本。 |

**Independent editions included in the Freiman revision** · **整合稿收录的两篇独立原稿**

[Numbering guide](paper/freiman-lists/README.md#crosswalk) · [原稿与编号对照](paper/freiman-lists/README.zh.md#crosswalk)

<a id="sidon-subsets"></a>

### [Sidon subsets of arbitrary sets by random affine maps](paper/sidon-subsets/README.md)

[用随机仿射映射从任意集合选出 Sidon 子集](paper/sidon-subsets/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First](https://github.com/lfalive/math-papers/blob/d8709e5d10bba61edadebd6b60642535fbdadcab/paper/sidon-subsets/paper.pdf) | 2026-12-19 | [08:52:19](https://github.com/lfalive/math-papers/commit/d8709e5d10bba61edadebd6b60642535fbdadcab) | 08:52:26 | An affine map gives the Sidon subset constant $2/(3\sqrt3)$ in every integer set, with extensions to lists and bounded representations.<br>仿射映射给出任意整数集的 Sidon 子集常数 $2/(3\sqrt3)$，并推广到候选表与有界表示。 |

<a id="cyclic-representatives"></a>

### [Freiman maps from subsets of integers onto cyclic groups](paper/cyclic-representatives/README.md)

[把整数集的一个子集映满循环群](paper/cyclic-representatives/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First](https://github.com/lfalive/math-papers/blob/ff9bf6afeefe8990c182bd3839452551a085346a/paper/cyclic-representatives/paper.pdf) | 2026-12-19 | [09:16:01](https://github.com/lfalive/math-papers/commit/ff9bf6afeefe8990c182bd3839452551a085346a) | 09:16:08 | The first cyclic covering bounds are $(2/3-o(1))k\log k$ below and $O(k(\log k)^{\log_2 3})$ above.<br>循环群满射门槛的初稿下界为 $(2/3-o(1))k\log k$，上界为 $O(k(\log k)^{\log_2 3})$。 |
| [Revision](https://github.com/lfalive/math-papers/blob/bb29b4734b087d3ce7de4f097b85125ea69e6290/paper/cyclic-representatives/paper.pdf) | 2026-12-19 | [11:06:13](https://github.com/lfalive/math-papers/commit/bb29b4734b087d3ce7de4f097b85125ea69e6290) | 11:06:22 | Fourier sampling gives $k(\log k-4\log\log k-O(1))$ below. Overlapping intervals give $F(31)\le619$.<br>傅里叶抽样提高下界首项常数至一，重叠区间给出 $F(31)\le619$。 |

<a id="a-sequence"></a>

### [An A-sequence with reciprocal sum exceeding 2.0661062616](paper/a-sequence/README.md)

[一个倒数和超过 2.0661062616 的 A 序列](paper/a-sequence/README.zh.md)

The [Lean lower bound](https://github.com/lfalive/math-papers/blob/4d12d392bc9042d3b539249e1b6bd073bfbc6dcc/ReciprocalBest.lean) was already in the branch created on 2026-12-16 at 23:43:17. The first PDF followed on 17 December. GitHub’s [public event feed](https://api.github.com/repos/lfalive/math-papers/events?per_page=100) recorded PushEvent `30418166703` for `11aad5c` at 00:07:54 (push ID `55031941430`, public flag true), one second after the activity timestamp. This records a public push of a PDF still labelled “Private draft”. The first explicit “Preprint” footer came later, in `f9f22fb`.

12 月 16 日的初始分支已有下界的 Lean 证明。17 日的公开推送事件对应三页初稿，页脚仍标为私稿。GitHub 的活动时间与事件生成时间相差一秒。预印本标记始于当日 00:42 的四页稿，326 项构造见次日修订。

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [Draft](https://github.com/lfalive/math-papers/blob/11aad5ccb3be85032f57f3a375a858eb5e0708e9/paper/note.pdf) | 2026-12-17 | [00:07:49](https://github.com/lfalive/math-papers/commit/11aad5ccb3be85032f57f3a375a858eb5e0708e9) | 00:07:53 | The three-page draft proves the infinite lower bound $2.0661062616$. The footer reads “Private draft”.<br>三页初稿已证明无限序列下界 $2.0661062616$，页脚标为私稿。 |
| [Draft](https://github.com/lfalive/math-papers/blob/dd199fa51e55ae7af1dedf99ab85b6570b6811b3/paper/note.pdf) | 2026-12-17 | [00:33:19](https://github.com/lfalive/math-papers/commit/dd199fa51e55ae7af1dedf99ab85b6570b6811b3) | 00:33:23 | The four-page draft explicitly answers Yang with 428 terms above $2.0660$.<br>四页稿明确回答杨的问题，给出越过 $2.0660$ 的 428 项前缀。 |
| [Preprint](https://github.com/lfalive/math-papers/blob/f9f22fbc6ead065358af96b6a679c7cc364d28ee/paper/note.pdf) | 2026-12-17 | [00:42:46](https://github.com/lfalive/math-papers/commit/f9f22fbc6ead065358af96b6a679c7cc364d28ee) | 00:42:49 | First PDF marked “Preprint”. The proof and the 428-term example are unchanged.<br>首次在 PDF 标明预印本，证明与 428 项例子沿用前稿。 |
| [Revision](https://github.com/lfalive/math-papers/blob/5b895c1c75925964a49ed0df983ce8a37244e493/paper/a-sequence/paper.pdf) | 2026-12-18 | [01:04:13](https://github.com/lfalive/math-papers/commit/5b895c1c75925964a49ed0df983ce8a37244e493) | 01:04:19 | Adds the shorter 326-term witness and checks its first crossing.<br>增加 326 项短见证，核验这一构造首次越过门槛的位置。 |

The [old link](https://github.com/lfalive/math-papers/blob/304d18f4cb0566da7f4c8f3e9c772609ce1d06ed/paper/note.pdf) and the [renamed file](https://github.com/lfalive/math-papers/blob/bdd2bfbc559e927b5b469424703fd0d16929a9f1/paper/a-sequence/paper.pdf) contain the same PDF as the first marked preprint. 路径变更保留了同一份预印本。

<a id="mex-triple"></a>

### [Oscillations in Kimberling’s complementary sequences A299634, A299635 and A299636](paper/mex-triple/README.md)

[Kimberling 互补数列 A299634、A299635 与 A299636 的同步振荡](paper/mex-triple/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/054eb29c7efd2bc061903f24ee411be9c4f375bd/paper/mex-triple/paper.pdf) | 2026-12-27 | [18:18:19](https://github.com/lfalive/math-papers/commit/054eb29c7efd2bc061903f24ee411be9c4f375bd) | 18:18:23 | Kimberling’s A299634, A299635 and A299636 have simultaneous deviations of both signs on long blocks. The upper bound saves a power of the logarithm. Exact zeros remain open.<br>证明 A299634、A299635 与 A299636 偏差的三条双向无界猜想，给出同步长段和带对数改进的上界。无穷多个精确零点仍待解决。 |
| [v2](https://github.com/lfalive/math-papers/blob/4aac9e0c18b64df1fa6bb02aef5a21258f7daf68/paper/mex-triple/paper.pdf) | 2026-12-27 | [19:08:47](https://github.com/lfalive/math-papers/commit/4aac9e0c18b64df1fa6bb02aef5a21258f7daf68) | 19:08:48 | Theorem 5 shortens the interval ratio from $9$ to $1.005$ at the same exponents. Section 9 uses separated residues and two triangular averages. Three Lean modules verify parts of the argument.<br>定理 5 将所需区间比从 $9$ 降至 $1.005$，振幅和段长的指数不变。第 9 节用留数的频率间距和两个三角核。新增三个 Lean 模块验证部分步骤。 |

[v2 sources and checks · 第二版源码与核验](https://github.com/lfalive/math-papers/tree/4aac9e0c18b64df1fa6bb02aef5a21258f7daf68/paper/mex-triple) · [GitHub push 56939330857](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `2fb2ebcc85cdb27897c4a0f4dee09f2f2aad4edecd3de1c77c2fe597e0772002`

The [bibliographic correction](paper/mex-triple/README.md) credits a prior proof of qualitative unboundedness. The simultaneous long blocks and the quantitative estimates are the focus here.

[补充文献说明](paper/mex-triple/README.zh.md)列出双向无界的在先证明。本稿重点是同步长段与定量界。

[First preprint sources and checks · 首版源码与核验](https://github.com/lfalive/math-papers/tree/054eb29c7efd2bc061903f24ee411be9c4f375bd/paper/mex-triple) · [GitHub push 56933402164](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `667ac1d8993a3d4ba4606256224a00bfbb61ad72c5b9d42d95c832574b0319db`

<a id="recaman-sky"></a>

### [Periodic orbits and optimal reach in the high-altitude game for Recamán’s sequence](paper/recaman-sky/README.md)

[Recamán 序列高空游戏的周期轨道与最优可达高度](paper/recaman-sky/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/5d11679c1f8beea3e49cd833bdc04076e76d2e3a/paper/recaman-sky/paper.pdf) | 2026-12-27 | [17:03:12](https://github.com/lfalive/math-papers/commit/5d11679c1f8beea3e49cd833bdc04076e76d2e3a) | 17:03:14 | In the high-altitude game positive speed is equivalent to a periodic forced orbit of positive drift. If it occurs, $R(n+p)=R(n)+h$ eventually. The sign of the speed and both Recamán limits remain open.<br>高空游戏中正速度等价于正漂移的强制周期轨道存在，此时最终有 $R(n+p)=R(n)+h$。速度是否为正及原序列的两个极限仍未解决。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/5d11679c1f8beea3e49cd833bdc04076e76d2e3a/paper/recaman-sky) · [GitHub push 56924659883](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `9898d62c31953f7dfbed6e902da7034324ddd21b8923afe4247ebcd4ef434995`

<a id="twin-selections"></a>

### [Choosing pairs with distinct subset sums in both coordinates](paper/twin-selections/README.md)

[从每行选一对数，让两列分别具有互异子集和](paper/twin-selections/README.zh.md)

First draft and first public preprint on 19 December 2026. The revision of 30 December 2026 introduces Sections 8–12. [Version 3](https://github.com/lfalive/math-papers/blob/f8294efe0f6271a56e44c76db9a6e3ecb0599d9f/paper/twin-selections/paper.pdf) adds Sections 13–19, drafted and first released on 1 January 2027.

初稿与首次公开预印本为 2026 年 12 月 19 日。12 月 30 日修订新增第 8 至 12 节。第三版第 13 至 19 节于 2027 年 1 月 1 日成稿并首次公开。

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [Version 3](https://github.com/lfalive/math-papers/blob/f8294efe0f6271a56e44c76db9a6e3ecb0599d9f/paper/twin-selections/paper.pdf) | 2027-01-01 | [03:12:03](https://github.com/lfalive/math-papers/commit/f8294efe0f6271a56e44c76db9a6e3ecb0599d9f) | 03:12:06 | Sections 13–19. A sufficient threshold of 321,787 for fourteen restricted odd rows and 341,473 with joint Sidon for distinct large prescribed sums. External prime counts give simultaneous dissociation and Sidon for any fourteen even targets from $2^{34}$ to $2^{43}-2$.<br>第 13 至 19 节给出十四行受限正奇数表的充分数 321,787。不同大偶数为行和时，341,473 对还可同时满足联合 Sidon 条件。结合外部素数计数，覆盖 $2^{34}$ 至 $2^{43}-2$ 中任取的十四个不同偶数。 |
| [Revision](https://github.com/lfalive/math-papers/blob/b0fa7d1f208d5eb1b78e29c13a37766db06ebe1d/paper/twin-selections/paper.pdf) | 2026-12-30 | [06:50:37](https://github.com/lfalive/math-papers/commit/b0fa7d1f208d5eb1b78e29c13a37766db06ebe1d) | 06:50:39 | Sections 8–12 give one choice on every overlapping window, with each column separately dissociated, and apply the theorem to prime and rough semiprime pairs. Five new Lean modules cover finite implications.<br>第 8 至 12 节给出所有重叠窗口共用的选取，使两列分别具有互异子集和，并应用于素数与粗糙半素数分拆。新增五个 Lean 模块核验有限推论。 |
| [First](https://github.com/lfalive/math-papers/blob/95d1968fe03a5b2aac5c91d9090cbb3359562376/paper/twin-selections/paper.pdf) | 2026-12-19 | [10:39:43](https://github.com/lfalive/math-papers/commit/95d1968fe03a5b2aac5c91d9090cbb3359562376) | 10:39:51 | For injective coordinate lists, $32s^5 2^s+1$ choices give distinct subset sums in both coordinates. The exponential base is sharp.<br>两坐标在各表内均单射时，$32s^5 2^s+1$ 项可使两列各自的子集和互异，指数底数最优。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/f8294efe0f6271a56e44c76db9a6e3ecb0599d9f/paper/twin-selections) · [GitHub push 57805389436](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `96eeb26e614d54113140a6f240f7a221eadc515a7739bf7e30cac4a35efd408a`

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/b0fa7d1f208d5eb1b78e29c13a37766db06ebe1d/paper/twin-selections) · [GitHub push 57441514747](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `920183bbdd09f3ec0306b2f85ab95312076eea812e98c5eefffab8e068094d2b`

<a id="subprime-runs"></a>

### [Prime frequencies in Conway’s subprime Fibonacci sequences](paper/subprime-runs/README.md)

[康威次素斐波那契序列中的素数频率](paper/subprime-runs/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/4e5f8c949582c8e514a200e5d2f7ab5113d21909/paper/subprime-runs/paper.pdf) | 2026-12-27 | [16:34:57](https://github.com/lfalive/math-papers/commit/4e5f8c949582c8e514a200e5d2f7ab5113d21909) | 16:36:29 | Nonperiodic subprime Fibonacci orbits require a lower prime frequency above $0.31618$ among the two odd sums per run. The existence of such orbits remains open.<br>次素斐波那契非周期轨道每段两次奇和中的素数比例下极限大于 $0.31618$。这类轨道是否存在仍未知。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/4e5f8c949582c8e514a200e5d2f7ab5113d21909/paper/subprime-runs) · [GitHub push 56921642498](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `c0f351c4a724766f1c023ea9def038717ebbb439f840fa5daed50ea9a1c37752`

<a id="topic-geometry"></a>

## Discrete geometry · 离散几何

[Reading guide](topics/geometry.md) · [中文导读](topics/geometry.md#chinese) · [All topics](#topics)

<a id="cube-tours"></a>

### [Sharp power bounds for cube tours in dimensions at least 13](paper/cube-tours/README.md)

[单位立方体巡回的精确幂和界](paper/cube-tours/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/dffdc98ba0175de88a76942187f14af539f6f1f8/paper/cube-tours/paper.pdf) | 2026-12-26 | [18:26:32](https://github.com/lfalive/math-papers/commit/dffdc98ba0175de88a76942187f14af539f6f1f8) | 18:26:38 | Exact upper bound $2d^{d/2}$ for each $d\ge13$. Written proof and integer checks for dimensions 13–27, separate Lean proof from 28.<br>逐维证明 $d\ge13$ 时的精确上界 $2d^{d/2}$。第 13 至 27 维有纸笔与整数核验，独立 Lean 证明从第 28 维开始。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/dffdc98ba0175de88a76942187f14af539f6f1f8/paper/cube-tours) · [GitHub push 56762624815](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `447c5cfa2ae8db146df722a8c57621f5ace0e3af869915dbeddc8d63933aa802`

The first draft and six revisions were prepared on 26 December 2026, covering dimensions from $24,20,18,17,16,14,13$ respectively. The [first public preprint](paper/cube-tours/paper.pdf) of that day includes the [nested-set argument](paper/cube-tours/Layers.tex) in dimension 13. A separate [Lean proof](paper/cube-tours/lean/ExplicitExactAllAdaptive28.lean) covers $d\ge28$.

初稿及六次内部修订均在 2026 年 12 月 26 日完成，各稿起始维数依次为 $24,20,18,17,16,14,13$。同日[首份公开预印本](paper/cube-tours/paper.pdf)含第 13 维的[嵌套集论证](paper/cube-tours/Layers.tex)。另有[独立 Lean 证明](paper/cube-tours/lean/ExplicitExactAllAdaptive28.lean)覆盖 $d\ge28$。

<a id="odd-projections"></a>

### [Odd scalar projections of stacks over a planar set](paper/odd-projections/README.md)

[平面点集的多层堆叠与奇数标量投影](paper/odd-projections/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/376963a36e5ea3ec574a943d01386b4b95b2d82f/paper/odd-projections/paper.pdf) | 2026-12-26 | [18:33:24](https://github.com/lfalive/math-papers/commit/376963a36e5ea3ec574a943d01386b4b95b2d82f) | 18:33:28 | Two direction tests for the base and field-degree and embedding tests for the heights. The latter apply to arbitrary finite nonempty bases.<br>底面可用两类方向判据。高度的扩张次数与复嵌入判据允许任意非空有限底面。 |
| [Revision](https://github.com/lfalive/math-papers/blob/3c937ddf7ff9004de774eb7cc614faa02d58b15a/paper/odd-projections/paper.pdf) | 2026-12-26 | [18:53:47](https://github.com/lfalive/math-papers/commit/3c937ddf7ff9004de774eb7cc614faa02d58b15a) | 18:53:53 | Theorem 8 and Lemma 9 use consecutive height gaps and interval interiors to obtain odd projections for arbitrary planar bases. Lean proof and an example with 45 levels.<br>定理 8 和引理 9 用相邻间距与区间内部配置检验任意平面底面的堆叠，含 Lean 证明和恰有 45 个取值的例子。 |
| [Second revision](https://github.com/lfalive/math-papers/blob/7049b3a54d0e28b88e9687c0484f7d000e62319c/paper/odd-projections/paper.pdf) | 2026-12-26 | [21:37:39](https://github.com/lfalive/math-papers/commit/7049b3a54d0e28b88e9687c0484f7d000e62319c) | 21:37:42 | Theorem 10 covers two planes. Sections 11–18 concern singleton outer layers at four heights. Theorem 14 allows arbitrary gaps when each inner layer is in convex position. The two-plane and long-gap cases have Lean proofs, as do the denominator and second-contact steps under their stated hypotheses.<br>定理 10 覆盖任意两个平面。第 11 至 14 号结果讨论四层且两端各一点的情形。定理 14 允许两个内层分别处于凸位置、间距任意。Lean 覆盖两平面、中央长间距，以及给定前提下的分母与第二次接触步骤。 |
| [Third revision](https://github.com/lfalive/math-papers/blob/3afe9b4eb1d7f89e4dd79fa9130239f5ffae2ad8/paper/odd-projections/paper.pdf) | 2026-12-26 | [21:57:56](https://github.com/lfalive/math-papers/commit/3afe9b4eb1d7f89e4dd79fa9130239f5ffae2ad8) | 21:58:01 | Theorem 16 rules out all-even sets of ten points in three dimensions, hence all nonempty sets of at most eleven points admit an odd projection. Paper proof with three modules of conditional Lean checks.<br>定理 16 排除三维十点全偶集，因而任意至多十一点的非空点集均有奇数标量投影。论文给出纸笔证明，三个 Lean 模块核验局部推导。 |
| [Fourth revision](https://github.com/lfalive/math-papers/blob/846621436ecee619617b8c6b5b1f1408ff21c695/paper/odd-projections/paper.pdf) | 2026-12-26 | [22:24:34](https://github.com/lfalive/math-papers/commit/846621436ecee619617b8c6b5b1f1408ff21c695) | 22:24:39 | Theorem 17 in Lean permits an arbitrary bottom layer if every higher section has central symmetry about $p+zq$. Theorem 19 permits four points outside one plane, with its scalar contact argument in Lean.<br>定理 17 允许最低层任取，各上层关于 $p+zq$ 中心对称，已完整形式化。定理 19 允许任意四点在平面外，其中的标量接触计数已由 Lean 核验。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/846621436ecee619617b8c6b5b1f1408ff21c695/paper/odd-projections) · [GitHub push 56791820837](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `a787e86f2ecf1e7aabd9a5379874eb98612c4741002b4bfc53b34dcfd5a946af`

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/3afe9b4eb1d7f89e4dd79fa9130239f5ffae2ad8/paper/odd-projections) · [GitHub push 56788389785](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `bf36a29e8da422585f66d6d50f3480f5bd1f699f93c4e75caa9343210d5483b4`

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/7049b3a54d0e28b88e9687c0484f7d000e62319c/paper/odd-projections) · [GitHub push 56785838403](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `a86a49c1a0f91b10823636d296cc0ad6a06944174e107810d4b29029a621b6bc`

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/3c937ddf7ff9004de774eb7cc614faa02d58b15a/paper/odd-projections) · [GitHub push 56765826201](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `aa673d8714cae8395eb56dcf17d4be908d9dfeb788e81ca313731c2d80c374b2`

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/376963a36e5ea3ec574a943d01386b4b95b2d82f/paper/odd-projections) · [GitHub push 56763431800](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `5f95ded4e71b2179bd06b1120a57b0a1182d5bd6044c851cbacbebd684ca6ee1`

The first draft of 26 December 2026 contained the shear argument and [planar characterization](paper/odd-projections/Diamond.tex). The first public preprint adds [horizontal spans](paper/odd-projections/Field.tex) and [conjugate gaps](paper/odd-projections/Embedded.tex). The question for arbitrary finite point sets in three dimensions remains open here.

2026 年 12 月 26 日初稿含剪切论证与[平面刻画](paper/odd-projections/Diamond.tex)。同日首次公开预印本加入[水平差空间](paper/odd-projections/Field.tex)和[共轭间距](paper/odd-projections/Embedded.tex)两个方向。任意三维有限点集的情形仍未解决。

<a id="topic-sieves"></a>

## Sieves and Fourier analysis · 筛法与傅里叶分析

[Reading guide](topics/sieves.md) · [中文导读](topics/sieves.md#chinese) · [All topics](#topics)

<a id="prime-determinants"></a>

### [Prime determinants for almost all traceless integer matrices](paper/prime-determinants/README.md)

[几乎所有无迹二阶整矩阵的素行列式分解](paper/prime-determinants/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/d3d79745ed40fd3b00095ab0c1095c3423f9d644/paper/prime-determinants/paper.pdf) | 2026-12-27 | [19:25:56](https://github.com/lfalive/math-papers/commit/d3d79745ed40fd3b00095ab0c1095c3423f9d644) | 19:25:57 | Outside $O_A(H^3/(\log H)^A)$ targets one can prescribe every allowed prime determinant up to $(\log H)^2$ and obtain many larger primes. Individual results cover seven parity classes and all split targets. The general identity class remains open.<br>在 $O_A(H^3/(\log H)^A)$ 个可能例外之外，可在 $(\log H)^2$ 内任意指定满足条件的首个素数，并得到许多更大的第二素数。七个模二类及所有特征多项式分裂的情形有逐点结论。模二单位类的一般情形仍未解决。 |

[Sources and references · 当版源码与参考文献](https://github.com/lfalive/math-papers/tree/d3d79745ed40fd3b00095ab0c1095c3423f9d644/paper/prime-determinants) · [GitHub push 56941371532](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `43e97b4ee4eac3968be243b6dab5762839d2bd2a3d804c2b1c675637a1167af4`

<a id="sifted-fourth"></a>

### [A cubic criterion for fourth moments on sifted sets](paper/sifted-fourth/README.md)

[筛集上傅里叶四次矩的立方和判据](paper/sifted-fourth/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [v1](https://github.com/lfalive/math-papers/blob/17c7fd6407bd79b8d23d73f5b8d6d8b13565dd05/paper/sifted-fourth/paper.pdf) | 2026-12-19 | [10:17:13](https://github.com/lfalive/math-papers/commit/17c7fd6407bd79b8d23d73f5b8d6d8b13565dd05) | 10:17:20 | Fourth moments for forbidden proportions at most $1/4$, with separate criteria for arbitrary and fixed placements.<br>在禁用比例至多 $1/4$ 时，分别给出任意与固定放置下的四次矩判据。 |
| [v2](https://github.com/lfalive/math-papers/blob/5b14f1b2225d0c265e44376d5bdb869d35c8f58b/paper/sifted-fourth/paper.pdf) | 2026-12-19 | [17:16:45](https://github.com/lfalive/math-papers/commit/5b14f1b2225d0c265e44376d5bdb869d35c8f58b) | 17:16:56 | Both criteria extend to every even moment $2h\ge4$ for allowed densities bounded away from zero.<br>允许密度有统一正下界时，两类判据推广到所有 $2h\ge4$ 次偶矩。 |

The [previous first-edition link](https://github.com/lfalive/math-papers/blob/bb29b4734b087d3ce7de4f097b85125ea69e6290/paper/sifted-fourth/paper.pdf) points to the same PDF in a later snapshot. 旧版链接与上列初版的 PDF 完全相同。

<a id="xor-cubes"></a>

### [Binary cubes in sets sifted by odd primes](paper/xor-cubes/README.md)

[奇素数筛下的二进制立方体](paper/xor-cubes/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First](https://github.com/lfalive/math-papers/blob/e3dc7bd13eee72001a58b0927b22a0870efa37f2/paper/xor-cubes/paper.pdf) | 2026-12-19 | [11:16:47](https://github.com/lfalive/math-papers/commit/e3dc7bd13eee72001a58b0927b22a0870efa37f2) | 11:16:54 | Counts affine binary cubes in sets avoiding classes at odd primes, with a further saving from an extra prime condition.<br>计数避开奇素数指定余类的二进制仿射立方体，附加素数条件带来额外节省。 |

<a id="prime-hankel"></a>

### [Fourth traces of prime Hankel matrices in short bands](paper/prime-hankel/README.md)

[短带上的素数 Hankel 矩阵四阶迹](paper/prime-hankel/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First](https://github.com/lfalive/math-papers/blob/dd48bbc94bc2b3f1fb79296a614dcdcc74f8f6ac/paper/prime-hankel/paper.pdf) | 2026-12-19 | [10:30:37](https://github.com/lfalive/math-papers/commit/dd48bbc94bc2b3f1fb79296a614dcdcc74f8f6ac) | 10:30:44 | Uniform fourth-trace estimates for short prime Hankel bands and a grid rectangle bound.<br>给出短带素数 Hankel 矩阵的统一四阶迹估计和网格矩形计数界。 |

<a id="topic-quadratic"></a>

## Quadratic rings · 二次整数环

[Reading guide](topics/quadratic.md) · [中文导读](topics/quadratic.md#chinese) · [All topics](#topics)

<a id="gaussian-trace"></a>

### [Traceless splittings with Gaussian prime determinants](paper/gaussian-trace/README.md)

[高斯整数上行列式为素元的零迹分解](paper/gaussian-trace/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/0f9da1cf8a06886d02e8a185b08d063701660da4/paper/gaussian-trace/paper.pdf) | 2026-12-26 | [19:15:40](https://github.com/lfalive/math-papers/commit/0f9da1cf8a06886d02e8a185b08d063701660da4) | 19:15:44 | Splits outside the identity class and for square $Q$. Integral obstructions for fixed pairs, power savings and two almost-prime results. Lean covers the identity class through determinant modulus 16. C reaches 4096.<br>单位矩阵类之外和 $Q$ 为平方时的分解。指定对的整体障碍、例外集幂次节省及两项几乎素元结果。单位矩阵类中 Lean 至行列式模长 16，C 核验至 4096。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/0f9da1cf8a06886d02e8a185b08d063701660da4/paper/gaussian-trace) · [GitHub push 56768464833](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `785268a364fe09514366fddab2aa0ba9f8aa1480feace3895972ac0804f37ac2`

The draft of 20 December 2026 was unpublished. The first public preprint of 26 December adds Section 17A on obstructions to rational and bivariate polynomial parametrizations.

2026 年 12 月 20 日初稿未公开。12 月 26 日首次公开为预印本，加入第 17A 节的有理参数和二元多项式构造障碍。

<a id="class-two-sums"></a>

### [Sums of two irreducibles in imaginary quadratic rings of class number two](paper/class-two-sums/README.md)

[类数为二的虚二次整数环中两个不可约元之和](paper/class-two-sums/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/cbab05a381a930b3e72c64a946244f6fdc43481c/paper/class-two-sums/paper.pdf) | 2026-12-26 | [19:26:47](https://github.com/lfalive/math-papers/commit/cbab05a381a930b3e72c64a946244f6fdc43481c) | 19:26:50 | Irreducible pairs on admissible targets. Exact series criterion over $\mathbb Z[\sqrt{-5}]$, with the odd-norm case open. Coordinate squares through 112 by Lean and 8192 by C.<br>满足局部条件的目标有不可约元分拆。$\mathbb Z[\sqrt{-5}]$ 幂级数充要判据，奇范数逐点结论仍开放。坐标方框 Lean 至 112，C 核验至 8192。 |
| [v2](https://github.com/lfalive/math-papers/blob/30db6413be31991ac5c45436e25abe500d4ea1fd/paper/class-two-sums/paper.pdf) | 2026-12-27 | [18:51:35](https://github.com/lfalive/math-papers/commit/30db6413be31991ac5c45436e25abe500d4ea1fd) | 18:51:40 | Section 10A reduces the disk exponent $83/125$ to $14/25$, with cutoff $X^{1/16}$. For a fixed odd target a forward level of $2/3$ suffices and remains open. Includes two integer certificates and a Lean supplement.<br>第 10A 节把圆盘例外指数从 $83/125$ 降到 $14/25$，因子门槛为 $X^{1/16}$。固定奇目标正向分布达到 $2/3$ 级即充分，该条件仍开放。附两张整数证书及 Lean 补充证明。 |

[v2 sources and checks · 第二版源码与核验](https://github.com/lfalive/math-papers/tree/30db6413be31991ac5c45436e25abe500d4ea1fd/paper/class-two-sums) · [GitHub push 56937304518](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `6f7d92c61adeef1ed19e16c5385ee957379982c123278edb3d06ebdde84898b6`

[First preprint sources and checks · 首版源码与核验](https://github.com/lfalive/math-papers/tree/cbab05a381a930b3e72c64a946244f6fdc43481c/paper/class-two-sums) · [GitHub push 56769791663](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `5d1ba8d3fa5a48b08fc493471eaa40053e5534402df3beb6e88df18d209d9517`

The draft of 20 December 2026 was unpublished. The first public preprint of 26 December adds Section 11C on finite coordinate squares and updates the references and verification notes.

2026 年 12 月 20 日初稿未公开。12 月 26 日首次公开为预印本，加入第 11C 节的有限方框核验，补充文献与形式化范围。

<a id="topic-graphs"></a>

## Probability and graph theory · 概率与图论

[Reading guide](topics/graphs.md) · [中文导读](topics/graphs.md#chinese) · [All topics](#topics)

<a id="total-colours"></a>

### [Two locally irregular total colours from a cut of the same-parity edges](paper/total-colours/README.md)

[用同奇偶边子图的割构造局部不规则二色全着色](paper/total-colours/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/2f5b0e235a4d7501d859dbd3448c521f2217c74c/paper/total-colours/paper.pdf) | 2026-12-26 | [18:45:34](https://github.com/lfalive/math-papers/commit/2f5b0e235a4d7501d859dbd3448c521f2217c74c) | 18:45:37 | If the same-parity subgraph has maximum degree at most four, two colours suffice. Theorem 7 has a paper proof and a Lean proof in 55 modules.<br>只要同奇偶边子图的最大度至多四，二色即足够。定理 7 有纸笔证明和 55 模块的 Lean 证明。 |
| [Revision](https://github.com/lfalive/math-papers/blob/14c4f0288f3b04b7b359ba0b1a1812ec471bcc54/paper/total-colours/paper.pdf) | 2026-12-26 | [20:05:10](https://github.com/lfalive/math-papers/commit/14c4f0288f3b04b7b359ba0b1a1812ec471bcc54) | 20:05:13 | Theorems 8–9 give fixed-score tests and the exact threshold on triangle joins. The second Lean development covers 22 modules.<br>定理 8 至 9 给出指定得分判据及三角形与独立集连结图的精确界。第二组证明含 22 个 Lean 模块。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/14c4f0288f3b04b7b359ba0b1a1812ec471bcc54/paper/total-colours) · [GitHub push 56774398051](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `8bd431f140e3ab221301b0b18b1f9121cfe5cd8404e9851a8cb60142d047f1f6`

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/2f5b0e235a4d7501d859dbd3448c521f2217c74c/paper/total-colours) · [GitHub push 56764860651](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `643cbc5b3d428e0653b1c059bd4909f7e79cd74ceb987f588c379a621aa1178b`

First draft on 26 December 2026. The first public preprint includes the tree proof in Sections 9–11 and the Lean proof by induction on the remaining matching in Section 12.

2026 年 12 月 26 日完成初稿。首次公开预印本含第 9 至 11 节的树证明，以及第 12 节所述按剩余匹配归纳的 Lean 证明。

<a id="matching-avoidance"></a>

### [Avoiding a matching under limited independence](paper/matching-avoidance/README.md)

[有限独立性下，漏掉一个匹配中全部边的最大概率](paper/matching-avoidance/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First](https://github.com/lfalive/math-papers/blob/d8709e5d10bba61edadebd6b60642535fbdadcab/paper/matching-avoidance/paper.pdf) | 2026-12-19 | [08:52:19](https://github.com/lfalive/math-papers/commit/d8709e5d10bba61edadebd6b60642535fbdadcab) | 08:52:26 | The first two terms of the extremal avoidance probability for fair $4t$-wise independent samples, with $t$ fixed.<br>固定 $t$，给出等概率 $4t$ 重独立抽样下最大漏选概率的前两项。 |

<a id="quartile-domination"></a>

### [A degree multiplicity bound for 2-domination](paper/quartile-domination/README.md)

[用度数的最大重数估计二重支配数](paper/quartile-domination/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First](https://github.com/lfalive/math-papers/blob/269a381e90c3f27cdc4302474dbe628e3a67ccf9/paper/quartile-domination/paper.pdf) | 2026-12-20 | [01:19:45](https://github.com/lfalive/math-papers/commit/269a381e90c3f27cdc4302474dbe628e3a67ccf9) | 01:19:46 | A 2-domination bound using degree multiplicity proves Graffiti.pc 389a for first quartile degree at least 17.<br>度数最大重数给出二重支配界，覆盖 Graffiti.pc 389a 中第一四分位度数至少 17 的情形。 |
| [Revision](https://github.com/lfalive/math-papers/blob/cf48cf0ee1c695b173a2e766fdf6f0c55a7e749d/paper/quartile-domination/paper.pdf) | 2026-12-26 | [18:25:11](https://github.com/lfalive/math-papers/commit/cf48cf0ee1c695b173a2e766fdf6f0c55a7e749d) | 18:25:16 | Adds $q\le4$ and $q=16$ for both conventions. At $q=15$ this covers graphs without four-cycles and graphs with pairwise edge-disjoint short cycles.<br>两版均新增 $q\le4$ 与 $q=16$。第 15 档覆盖无四边形图及短环两两边不交的图。 |
| [Second revision](https://github.com/lfalive/math-papers/blob/e3df0d0272cf402e58650ec958ff1487766eb857/paper/quartile-domination/paper.pdf) | 2026-12-26 | [19:00:04](https://github.com/lfalive/math-papers/commit/e3df0d0272cf402e58650ec958ff1487766eb857) | 19:00:13 | Appendix B adds Theorem 25 and a complete Lean proof of Corollary 2 for every $q\ge17$.<br>附录 B 加入定理 25 和 $q\ge17$ 的推论 2 完整 Lean 证明。 |
| [Third revision](https://github.com/lfalive/math-papers/blob/e7a40a39cffe6ce8b7181ac4af2374ac447d9b84/paper/quartile-domination/paper.pdf) | 2026-12-26 | [20:49:18](https://github.com/lfalive/math-papers/commit/e7a40a39cffe6ce8b7181ac4af2374ac447d9b84) | 20:49:23 | Appendix C gives Theorem 26 for $n\le56m$ and minimum degree three or more. Corollary 11 and the entire range $q\ge16$ are proved in Lean.<br>附录 C 定理 26 适用于 $n\le56m$ 且最小度至少为三的图。在 Lean 中证明推论 11 和全部 $q\ge16$ 的情形。 |
| [Fourth revision](https://github.com/lfalive/math-papers/blob/ecdaf256e2b3617e54c60ab8803434a3d5c4a92c/paper/quartile-domination/paper.pdf) | 2026-12-26 | [22:21:55](https://github.com/lfalive/math-papers/commit/ecdaf256e2b3617e54c60ab8803434a3d5c4a92c) | 22:22:04 | Theorem 27 gives a second proof at quartile four, including a finite priority argument for perfect matchings and 578 ordered sampling profiles for the low-degree cases. Lean reduces both conventions to $5\le q\le15$.<br>定理 27 给出第四档的第二个证明。完美匹配用有限优先级，低度情形用 578 个有序抽样型。Lean 将两种约定均归约到 $5\le q\le15$。 |
| [Fifth revision](https://github.com/lfalive/math-papers/blob/ba0aa969f6c1eaf376866cccad576dc9d33e9083/paper/quartile-domination/paper.pdf) | 2026-12-26 | [22:45:18](https://github.com/lfalive/math-papers/commit/ba0aa969f6c1eaf376866cccad576dc9d33e9083) | 22:45:21 | Theorem 28 sharpens the bound for $n\le56m$ and minimum degree at least three to $\gamma_2\le15.997117m$. At $q=15$ a counterexample has no low vertices and more than $0.796m$ vertices of degree three. Appendix E gives a joint order bound at $5\le q\le15$.<br>定理 28 将最小度至少三、$n\le56m$ 的上界改进为 $\gamma_2\le15.997117m$。第 15 档反例必须没有低度点，且三度点超过 $0.796m$。附录 E 给出第 5 至 15 档的联合阶数限制。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/ba0aa969f6c1eaf376866cccad576dc9d33e9083/paper/quartile-domination) · [GitHub push 56794476560](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `76d881fe81a1140d0dbc67cd2d7db9fa637b8e16613cd61aa95bee14cbb9bac6`

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/ecdaf256e2b3617e54c60ab8803434a3d5c4a92c/paper/quartile-domination) · [GitHub push 56791491439](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `65ba7411c0afadb49e2edf60c83712adaee1bb0c56ae22119a31225ed8134ac4`

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/e7a40a39cffe6ce8b7181ac4af2374ac447d9b84/paper/quartile-domination) · [GitHub push 56779803706](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `a7a20b72b2bcff32f63df618742602b6830c8522d28c14e31bc81cdf17112e0a`

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/e3df0d0272cf402e58650ec958ff1487766eb857/paper/quartile-domination) · [GitHub push 56766570094](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `a0adb2fa2d090030f14a1eecad7713739ff9035c10df68c4f5b38ad64a52e464`

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/cf48cf0ee1c695b173a2e766fdf6f0c55a7e749d/paper/quartile-domination) · [GitHub push 56762463893](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `9d8981d18c4a67740c24cd833209adbf87095770cc25de4ed5d0bc865b319f9d`

The first archived PDF and the first public preprint are the same edition. The date of any earlier draft is unknown. The [first revision of 26 December](paper/quartile-domination/README.md) adds Sections 9–39 and the appendix. It keeps the numbering of Theorem 1, Corollary 2 and Lemmas 3–4. The first revision included Lean proofs for $q\le3$, $q\ge18$ and the special case $q=17,m=2$. The [second revision](paper/quartile-domination/Grid17.tex) adds Theorem 25 and the full Lean proof of $q\ge17$. The first two revisions give paper proofs with exact arithmetic for $q=4,16$. The [third revision](paper/quartile-domination/Grid16.tex) and [fourth revision](paper/quartile-domination/Grid4.tex) add Lean proofs at $q=16$ and $q=4$ respectively. Both conventions have now been reduced in Lean to $5\le q\le15$.

可核实的首份 PDF 与首次公开预印本为同一版。更早初稿时间未核实。[12 月 26 日首次修订](paper/quartile-domination/README.zh.md)新增第 9 至 39 节及附录，保留定理 1、推论 2、引理 3 和 4 的编号。第一次修订的 Lean 证明覆盖 $q\le3$、$q\ge18$ 与 $q=17,m=2$。[第二次修订](paper/quartile-domination/Grid17.tex)加入定理 25 与 $q\ge17$ 的完整 Lean 证明。前两次修订中第 4、16 档采用纸笔证明与精确算术。[第三次](paper/quartile-domination/Grid16.tex)和[第四次](paper/quartile-domination/Grid4.tex)修订依次补充第 16 档和第 4 档的 Lean 证明。两种约定均已在 Lean 中归约为 $5\le q\le15$。

<a id="topic-rulers"></a>

## Sidon selections and Golomb rulers · Sidon 选点与哥隆尺

[Reading guide](topics/rulers.md) · [中文导读](topics/rulers.md#chinese) · [All topics](#topics)

<a id="window-rulers"></a>

### [Simultaneous Sidon selections on overlapping intervals](paper/window-rulers/README.md)

[重叠窗口中的联合 Sidon 选点](paper/window-rulers/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [v1](https://github.com/lfalive/math-papers/blob/e45240f45300b149d476040351387f4edb39bca1/paper/window-rulers/paper.pdf) | 2026-12-19 | [10:23:40](https://github.com/lfalive/math-papers/commit/e45240f45300b149d476040351387f4edb39bca1) | 10:23:47 | Two separate Sidon columns on every overlapping window with $k^2\exp(O(\sqrt{\log k}))$ choices per row.<br>每行 $k^2\exp(O(\sqrt{\log k}))$ 个选择即可使两列在每个重叠窗口分别满足 Sidon 条件。 |
| [v2](https://github.com/lfalive/math-papers/blob/b5a72d9803a22e847600806811c31473e4577750/paper/window-rulers/paper.pdf) | 2026-12-19 | [21:07:29](https://github.com/lfalive/math-papers/commit/b5a72d9803a22e847600806811c31473e4577750) | 21:07:34 | The two columns are jointly Sidon on every window. A small sumset condition suffices on one interval.<br>同窗两列共 $2k$ 个端点联合满足 Sidon 条件。单区间另有小和集条件。 |
| [v3](https://github.com/lfalive/math-papers/blob/dc75e16735835cb5c862bcb4689f68d6891d2235/paper/window-rulers/paper.pdf) | 2026-12-20 | [00:55:39](https://github.com/lfalive/math-papers/commit/dc75e16735835cb5c862bcb4689f68d6891d2235) | 00:55:40 | Introduces extension around prescribed rows for separate columns.<br>加入两列分别满足 Sidon 条件时对预设行的延拓定理。 |
| [v4](https://github.com/lfalive/math-papers/blob/f01a5d0e21364f658adefd9ef7325c3947831210/paper/window-rulers/paper.pdf) | 2026-12-20 | [02:57:03](https://github.com/lfalive/math-papers/commit/f01a5d0e21364f658adefd9ef7325c3947831210) | 02:57:04 | Extends compatible prescribed pairs jointly on overlapping windows. The cost grows linearly in $b$ up to $\sqrt k$.<br>重叠窗口内联合延拓预设相容数对，$b\le\sqrt k$ 时所需表长随 $b$ 线性增长。 |
| [v5](https://github.com/lfalive/math-papers/blob/09461aceec87bd7622cddf9aadadd7cefb266ed6/paper/window-rulers/paper.pdf) | 2026-12-30 | [03:12:15](https://github.com/lfalive/math-papers/commit/09461aceec87bd7622cddf9aadadd7cefb266ed6) | 03:12:24 | Theorem 9 and Corollary 10. One prime-pair sequence on 229,376 even targets. Lean checks all 48-position windows and every subset of 24 consecutive rows. Outside Lean the same witness passes every test on 25 complete rows.<br>定理 9 和推论 10 为 229,376 个偶数给出同一套素数分拆。Lean 证明任意连续 48 个端点和连续 24 行的任意子集满足要求。外部复核另覆盖连续 25 整行。 |

[v5 proofs and checks · 第五版证明与复核](https://github.com/lfalive/math-papers/tree/09461aceec87bd7622cddf9aadadd7cefb266ed6/paper/window-rulers) · [GitHub push 57408636731](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `f891565568804ac0da86043d2fc382dfcb4cfca9da8707044e4e1c1ea501ee3f`

The [previous first-edition link](https://github.com/lfalive/math-papers/blob/bb29b4734b087d3ce7de4f097b85125ea69e6290/paper/window-rulers/paper.pdf) points to the same PDF in a later snapshot. 旧版链接与上列初版的 PDF 完全相同。

The first verified PDF and first public preprint date to 19 December 2026. The date of any earlier draft is unverified. Sections 25–28 were drafted and first published in v5 on 30 December 2026.

可核实的首份 PDF 与首份公开预印本日期均为 2026 年 12 月 19 日。更早初稿日期未核实。第 25 至 28 节于 12 月 30 日撰写，随第五版首次公开。

<a id="sidon-pairs"></a>

### [Sidon selections of pairs with prescribed sums](paper/sidon-pairs/README.md)

[指定行和的 Sidon 配对选择](paper/sidon-pairs/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [v1](https://github.com/lfalive/math-papers/blob/3131acd53280de642f76a65be00b727701c599fa/paper/sidon-pairs/paper.pdf) | 2026-12-19 | [20:46:23](https://github.com/lfalive/math-papers/commit/3131acd53280de642f76a65be00b727701c599fa) | 20:46:27 | For distinct target sums, $Ck^3/\log k$ choices suffice to select jointly Sidon pairs. Bounded difference multiplicities improve this.<br>互异目标和下，联合 Sidon 配对的充分表长为 $Ck^3/\log k$，差重数有界时更小。 |
| [v2](https://github.com/lfalive/math-papers/blob/fd854748c82ce4d2495a01a425afc18234b65f6d/paper/sidon-pairs/paper.pdf) | 2026-12-20 | [00:51:35](https://github.com/lfalive/math-papers/commit/fd854748c82ce4d2495a01a425afc18234b65f6d) | 00:51:35 | Improves this to $Ck^{17/6}(\log k)^2$, extends up to $k^{2/3}$ compatible pairs and handles graph constraints.<br>表长降至 $Ck^{17/6}(\log k)^2$，允许预设至多 $k^{2/3}$ 个相容数对，另处理图约束。 |
| [v3](https://github.com/lfalive/math-papers/blob/25dc1ff66065e4825174b8f8cdf7b82e1fd06e08/paper/sidon-pairs/paper.pdf) | 2026-12-26 | [20:22:02](https://github.com/lfalive/math-papers/commit/25dc1ff66065e4825174b8f8cdf7b82e1fd06e08) | 20:22:09 | Theorem 7 gives an explicit cubic threshold for arbitrary finite integer lists. The proof and reserved-target refinement use 39 Lean modules.<br>定理 7 给出任意有限整数表的显式三次界。证明和预留行和的加强版使用 39 个 Lean 模块。 |
| [v4](https://github.com/lfalive/math-papers/blob/ca278fa05a8e5707a0d1e3a035c9009766c30730/paper/sidon-pairs/paper.pdf) | 2026-12-26 | [20:58:42](https://github.com/lfalive/math-papers/commit/ca278fa05a8e5707a0d1e3a035c9009766c30730) | 20:58:53 | Supplement S gives finite tests for prime pairs, including ranked mixed batches and two counts of uncovered subsets. Five Lean modules prove selected lemmas. The arithmetic inputs are external.<br>补充材料 S 给出有限素数表的选择判据，包括混合批量的排名检验和未覆盖子集的两次计数。五个 Lean 模块核验部分引理，数值输入另验。 |
| [v5](https://github.com/lfalive/math-papers/blob/1019d4091fcd4c063d781c2580c737f76f81e0bb/paper/sidon-pairs/paper.pdf) | 2026-12-27 | [18:13:20](https://github.com/lfalive/math-papers/commit/1019d4091fcd4c063d781c2580c737f76f81e0bb) | 18:15:14 | Theorem 10 reduces the logarithmic factor to $(\log k)^{1/6}$, with the same threshold for up to $k^{2/3}(\log k)^{1/3}$ compatible fixed pairs. Theorem S3 covers $(17,0,1)$ and $(17,1,1)$ throughout band 19 using external numerical checks. Lean verifies selected lemmas.<br>定理 10 将对数因子降至 $(\log k)^{1/6}$，预设 $k^{2/3}(\log k)^{1/3}$ 对时沿用同一表长。定理 S3 用外部数值核验覆盖第 19 档全部 $(17,0,1)$、$(17,1,1)$ 批量，Lean 核验局部引理。 |
| [v6](https://github.com/lfalive/math-papers/blob/4ca7c227ec45bfae76ff2ff481f8bb5ca062fb26/paper/sidon-pairs/paper.pdf) | 2026-12-27 | [22:52:07](https://github.com/lfalive/math-papers/commit/4ca7c227ec45bfae76ff2ff481f8bb5ca062fb26) | 22:52:23 | Theorem S4 covers any 19 distinct even targets in band 19. Theorem S5 raises the unrestricted sizes in bands 16–18 to 9, 11 and 14. Lean checks the scalar harmonic identities. The row and certificate checks are external.<br>定理 S4 覆盖第 19 档任意 19 项。定理 S5 将第 16 至 18 档的任取批量提高到 9、11、14 项。Lean 核验标量调和恒等式，逐行数值和证书另验。 |
| [v7](https://github.com/lfalive/math-papers/blob/48107ab74ea60d807ac40e38b72338c2893b83b1/paper/sidon-pairs/paper.pdf) | 2026-12-27 | [23:46:23](https://github.com/lfalive/math-papers/commit/48107ab74ea60d807ac40e38b72338c2893b83b1) | 23:46:27 | Theorem S6 gives unrestricted batches of 12 and 15 in bands 17 and 18. Separated and terminal intervals in bands 16–18 admit larger batches, reaching 18 on the final 96 targets. Lean checks exchange, deletion and moment lemmas. Nine rational certificates use external row estimates.<br>定理 S6 将第 17、18 档整档提高到任取 12、15 项。第 16 至 18 档另有分离区间和末段界，第 18 档末 96 行可任取 18 项。Lean 核验交换、删除及矩界引理，九份有理证书依赖外部行估计。 |
| [v8](https://github.com/lfalive/math-papers/blob/b138e6143125d24b3af417a927526a116e382d57/paper/sidon-pairs/paper.pdf) | 2026-12-30 | [00:00:09](https://github.com/lfalive/math-papers/commit/b138e6143125d24b3af417a927526a116e382d57) | 00:00:11 | Supplement C, drafted 29 December, improves the sufficient list size to $k^{48/17}\exp(C\sqrt{\log k})$ for sufficiently large $k$ with no fixed pairs. Lean proves the twelve-shift lemma. Theorem 11 uses paper estimates for the two partial Freiman maps and exceptional rows.<br>补篇 C 初稿写于 12 月 29 日。对充分大的 $k$，不固定数对时，逐行充分表长降至 $k^{48/17}\exp(C\sqrt{\log k})$。Lean 证明十二平移引理。定理 11 的两列部分 Freiman 映射和例外行估计为纸笔推导。 |
| [v9](https://github.com/lfalive/math-papers/blob/87d01fe7bb65c8c3123802079aa6eb4c7954c9f6/paper/sidon-pairs/paper.pdf) | 2026-12-30 | [00:43:58](https://github.com/lfalive/math-papers/commit/87d01fe7bb65c8c3123802079aa6eb4c7954c9f6) | 00:43:59 | Supplement G, drafted 30 December. Theorem 13 gives $k^{31/11+\varepsilon}$ choices for each free row at large $k$. Corollary 14 allows up to $k^{7/11}$ compatible fixed pairs. Lean covers the digit lift, the column count and the greedy selection under their hypotheses. Projection and moment estimates are paper proofs.<br>补篇 G 初稿于 12 月 30 日完成。定理 13 给出充分大时每行 $k^{31/11+\varepsilon}$ 项的充分条件。推论 14 允许预设至多 $k^{7/11}$ 个相容数对。Lean 核验数位升维、列向量计数及贪心选取的条件引理。投影和矩估计为纸笔证明。 |
| [v10](https://github.com/lfalive/math-papers/blob/a9ce0ab090b0b9dff98ecd994714ef2a9803bc7d/paper/sidon-pairs/paper.pdf) | 2026-12-30 | [01:51:45](https://github.com/lfalive/math-papers/commit/a9ce0ab090b0b9dff98ecd994714ef2a9803bc7d) | 01:51:47 | Theorem S7 on S44–S55 adds nine finite cases with conditions on counts modulo three, without restricting the span of targets in a band. The eighteen-target bound covers at least 99.89233653% of the sets in band 18. The proof uses 41 integer certificates for 506 compositions and a direct extension for one more. Lean verifies the new incidence inequalities.<br>新增定理 S7，见 S44–S55。九组有限结果按模 3 计数，不限制目标在档内的跨度。第 18 档中取 18 项的集合覆盖率至少为 99.89233653%。41 份整数证书处理 506 种分布，另 1 种由直接扩张得到。Lean 核验新增的插入计数和条件不等式。 |
| [v11](https://github.com/lfalive/math-papers/blob/8cd3612d18fd1e31612d11a36ca79e2558e2fc5a/paper/sidon-pairs/paper.pdf) | 2027-01-01 | [02:18:09](https://github.com/lfalive/math-papers/commit/8cd3612d18fd1e31612d11a36ca79e2558e2fc5a) | 02:18:15 | Theorems S8–S10. Any ten distinct even numbers in $[65536,131072)$, together with composition-dependent bounds for eleven through thirteen. Six, seven, nine and ten arbitrary targets in bands 16–19 have complete Lean proofs.<br>定理 S8 至 S10 将第 16 档提高到任取十项，另按余数分布覆盖十一至十三项。第 16 至 19 档可分别任取 6、7、9、10 项，连同素数表在内已有完整 Lean 证明。 |

[v11 sources and checks · 第十一版源码与核验](https://github.com/lfalive/math-papers/tree/8cd3612d18fd1e31612d11a36ca79e2558e2fc5a/paper/sidon-pairs) · [GitHub push 57798409908](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `a6c094dcd05f2612dc1d169c1c42ae04aaa96e89a820a1d2095d9bc4ea3d8566`

[v10 sources and checks · 第十版源码与核验](https://github.com/lfalive/math-papers/tree/a9ce0ab090b0b9dff98ecd994714ef2a9803bc7d/paper/sidon-pairs) · [GitHub push 57395729855](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `77eb48c70e8352ef67319d1653669d6b036d6f7a5bbd8ca2d9b43ae0fe3dede2`

[v9 sources and checks · 第九版源码与核验](https://github.com/lfalive/math-papers/tree/87d01fe7bb65c8c3123802079aa6eb4c7954c9f6/paper/sidon-pairs) · [GitHub push 57384598933](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `9cc8abf5fb8e57d70c2b4f0f3c70ff38c60696f69802777e4e671e7b94988c32`

[v8 sources and checks · 第八版源码与核验](https://github.com/lfalive/math-papers/tree/b138e6143125d24b3af417a927526a116e382d57/paper/sidon-pairs) · [GitHub push 57377287963](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `e42b89fe918fdb8095aea206974e807cc061568793778165f10d3339a5200045`

[v7 sources and checks · 第七版源码与核验](https://github.com/lfalive/math-papers/tree/48107ab74ea60d807ac40e38b72338c2893b83b1/paper/sidon-pairs) · [GitHub push 56974513205](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `7b48d1ea7c6a69ec7216da947ec4aa270607cfbc1a5e6f5b0b973f2467e9781f`

[v6 sources and checks · 第六版源码与核验](https://github.com/lfalive/math-papers/tree/4ca7c227ec45bfae76ff2ff481f8bb5ca062fb26/paper/sidon-pairs) · [GitHub push 56967363355](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `e327ca1dd52ab6b10bc23b7621859377c99b0dd74ec5b454e83aa7175f8f6609`

[v5 sources and checks · 第五版源码与核验](https://github.com/lfalive/math-papers/tree/1019d4091fcd4c063d781c2580c737f76f81e0bb/paper/sidon-pairs) · [GitHub push 56933031128](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `b2296d6dff3e071605010867688656be7143850e7bda262076aa3008731d513e`

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/ca278fa05a8e5707a0d1e3a035c9009766c30730/paper/sidon-pairs) · [GitHub push 56780961402](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `02c908e070f4191fd6e4bf9b3bc08ed8db75ae100617975077142ccd5263d632`

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/25dc1ff66065e4825174b8f8cdf7b82e1fd06e08/paper/sidon-pairs) · [GitHub push 56776480899](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `d7511fd693e0fc927eabddc98fc37a2f4a010dc2aaa621d340963937fdf6850d`

The first verifiable draft and first public preprint are dated 19 December 2026. An earlier draft date has not been established. [Version 11](https://github.com/lfalive/math-papers/blob/8cd3612d18fd1e31612d11a36ca79e2558e2fc5a/paper/sidon-pairs/paper.pdf) adds S56–S70, drafted and first released on 1 January 2027.

可核实的首稿与首份公开预印本均为 2026 年 12 月 19 日。更早初稿日期未核实。新增 S56 至 S70 于 2027 年 1 月 1 日成稿并随第十一版首次公开。

<a id="translated-rulers"></a>

### [Sliding Sidon sequences with independent block translations](paper/translated-rulers/README.md)

[可逐块独立平移的滑动窗口 Sidon 序列](paper/translated-rulers/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [v1](https://github.com/lfalive/math-papers/blob/b0b2b343bca5029a29f25fe26369499f7c73dabc/paper/translated-rulers/paper.pdf) | 2026-12-19 | [15:56:12](https://github.com/lfalive/math-papers/commit/b0b2b343bca5029a29f25fe26369499f7c73dabc) | 15:56:21 | Eight slopes and $8H^2$ independent translations per block modulo $256H^2$.<br>模 $256H^2$ 时八个斜率共用每块 $8H^2$ 种独立平移。 |
| [v2](https://github.com/lfalive/math-papers/blob/3409da24530286f24dd12c4bfa288129221d85ec/paper/translated-rulers/paper.pdf) | 2026-12-19 | [16:56:32](https://github.com/lfalive/math-papers/commit/3409da24530286f24dd12c4bfa288129221d85ec) | 16:56:42 | Raises the count to $32H^2+8H$ and gives a sharp recurrence for coordinated adjacent blocks.<br>提高到每块 $32H^2+8H$ 种平移，并给出相邻块协调选择的精确递推。 |
| [v3](https://github.com/lfalive/math-papers/blob/70c6cbf925f5aad44877777592be8b0090e648b0/paper/translated-rulers/paper.pdf) | 2026-12-19 | [18:43:47](https://github.com/lfalive/math-papers/commit/70c6cbf925f5aad44877777592be8b0090e648b0) | 18:43:57 | Adds centred lists with separated sums and the asymptotic modulus $(2+o(1))H^3$ for stability under perturbations.<br>新增居中候选表的和间距估计，以及扰动稳定性所需的渐近模数 $(2+o(1))H^3$。 |

<a id="paired-rulers"></a>

### [Extending two Golomb rulers with prescribed row sums](paper/paired-rulers/README.md)

[给定每行总和时，怎样同时延长两把哥隆尺](paper/paired-rulers/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First](https://github.com/lfalive/math-papers/blob/096ac274d68ed6f4cdafbeac5d24107ff3d759eb/paper/paired-rulers/paper.pdf) | 2026-12-18 | [22:14:59](https://github.com/lfalive/math-papers/commit/096ac274d68ed6f4cdafbeac5d24107ff3d759eb) | 22:15:01 | Exact worst-case extension cost for distinct nonzero even offsets, with extremizers.<br>给出互异非零偶偏移下的精确最坏延拓代价及等号构造。 |
| [Revision](https://github.com/lfalive/math-papers/blob/7534379a314aae0d5820f7a71c6103153f146622/paper/paired-rulers/paper.pdf) | 2026-12-26 | [19:47:06](https://github.com/lfalive/math-papers/commit/7534379a314aae0d5820f7a71c6103153f146622) | 19:47:12 | Simultaneous extensions in finite tests, optimal block size and residual-list bounds. The new Lean development covers 37 modules.<br>任意有限检验集上的多行延拓、最优分组数及余表上界。新增 37 个 Lean 模块。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/7534379a314aae0d5820f7a71c6103153f146622/paper/paired-rulers) · [GitHub push 56772214692](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `1b6d646af54e81ae3407145e97a8c9a42afdc9b4bedb4ea8d9eeb73ba7821978`

<a id="topic-goldbach"></a>

## Goldbach representations · 哥德巴赫表示

[Reading guide](topics/goldbach.md) · [中文导读](topics/goldbach.md#chinese) · [All topics](#topics)

<a id="prime-parallelogram"></a>

### [The parallelogram equation on prime pairs](paper/prime-parallelogram/README.md)

[素数对上的平行四边形方程](paper/prime-parallelogram/README.zh.md)

First draft and first public preprint on 27 December 2026. 初稿和首次公开预印本日期均为 2026 年 12 月 27 日。

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/b09fd1eb5752491857f4267c9534f92d21c96cf4/paper/prime-parallelogram/paper.pdf) | 2026-12-27 | [22:11:48](https://github.com/lfalive/math-papers/commit/b09fd1eb5752491857f4267c9534f92d21c96cf4) | 22:12:37 | Two multiplicative solutions for distinct primes. One diagonal test with $f(0)=0$ selects the square. Sparse tests and a seven-edge path bound for almost all targets. Lean checks the classification assuming two sieve lemmas proved on paper.<br>不同素数的方程有两个乘性解。规定 $f(0)=0$ 后加一道对角方程即可选出平方函数。另证稀疏检验定理和几乎所有目标的七步路径界。Lean 已在两条纸笔筛法引理的前提下核验乘性分类。 |
| [v2](https://github.com/lfalive/math-papers/blob/72e09c1ed6b98336cf65fd6b0ddc502142614562/paper/prime-parallelogram/paper.pdf) | 2026-12-27 | [22:29:43](https://github.com/lfalive/math-papers/commit/72e09c1ed6b98336cf65fd6b0ddc502142614562) | 22:29:49 | Appendix A gives a second sieve by Ramanujan sums. Lean now proves both arithmetic inputs, the classification in Theorem 1 and its diagonal conclusion. Theorems 2 and 3 remain paper proofs.<br>附录 A 用拉马努金和给出另一种筛法。首次在 Lean 中补齐两项算术前提，完整证明定理 1 的乘性分类与对角结论。定理 2、3 仍为纸笔证明。 |
| [v3](https://github.com/lfalive/math-papers/blob/ec41aaf87715e6fe1666cf6eeaa31d723333bda0/paper/prime-parallelogram/paper.pdf) | 2026-12-27 | [23:14:03](https://github.com/lfalive/math-papers/commit/ec41aaf87715e6fe1666cf6eeaa31d723333bda0) | 23:14:08 | Theorem 4 classifies solutions for distinct odd primes. One additional test at $(3,2)$ is necessary and sufficient to recover Theorem 1. Proposition 3 determines every forced zero in the degenerate case. Lean checks all three results.<br>定理 4 给出互异奇素数对的完整分类。恢复定理 1 只需补 $(3,2)$ 一条，且这一条不可省。命题 3 刻画退化情形的所有必为零点。三项均已在 Lean 中证明。 |

[v3 sources and checks · 第三版源码与核验](https://github.com/lfalive/math-papers/tree/ec41aaf87715e6fe1666cf6eeaa31d723333bda0/paper/prime-parallelogram) · [GitHub push 56970250762](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `06c437a05faea9764df458dcbd2872cee1478454819cd5295d64549a83dc9b09`

[Sources and checks · 当版源码与复核](https://github.com/lfalive/math-papers/tree/b09fd1eb5752491857f4267c9534f92d21c96cf4/paper/prime-parallelogram) · [GitHub push 56962179513](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `a50d041bad060b470e5e94ff38921e7704407c7d03ce9470737941d55f5b3db6`

[v2 sources and checks · 第二版源码与复核](https://github.com/lfalive/math-papers/tree/72e09c1ed6b98336cf65fd6b0ddc502142614562/paper/prime-parallelogram) · [GitHub push 56964413054](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `f0d4a8826725f806d90e53807969f1d61229235b0a34a38dd946f8664b193755`

<a id="rough-responses"></a>

### [Real zeros and rough Goldbach representations in arithmetic progressions](paper/rough-responses/README.md)

[实零点与算术级数中的粗糙哥德巴赫表示](paper/rough-responses/README.zh.md)

The first draft and the [first public preprint](https://github.com/lfalive/math-papers/blob/066496ca5e6b063c0aa044d28868ce0093a8cbd6/paper/rough-responses/paper.pdf) date to 30 December 2026.

初稿和[首份公开预印本](https://github.com/lfalive/math-papers/blob/066496ca5e6b063c0aa044d28868ce0093a8cbd6/paper/rough-responses/paper.pdf)均为 2026 年 12 月 30 日。

| PDF | Date · 日期 | Git | GitHub | Results · 结论 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/066496ca5e6b063c0aa044d28868ce0093a8cbd6/paper/rough-responses/paper.pdf) | 2026-12-30 | [02:53:25](https://github.com/lfalive/math-papers/commit/066496ca5e6b063c0aa044d28868ce0093a8cbd6) | 02:53:26 | Theorems 1 and 2 give a relative mean square formula and a weighted mean in each progression. Theorem 4 characterizes one-sided tests for uniform real zero-free intervals. Lean verifies the finite energy estimate and numerical implications.<br>定理 1、2 证明每条级数上的相对均方公式与加权平均。定理 4 给出一致实无零区间的单侧等价检验。Lean 核验有限能量界与数值推论。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/066496ca5e6b063c0aa044d28868ce0093a8cbd6/paper/rough-responses) · [GitHub push 57405638335](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `6b3b7285399fd6b0338c52b9e06eb15652bc94ff8aba0461142318431dbbf4a2`

<a id="rough-subsets"></a>

### [Goldbach counts in dense prime subsets at logarithmic exceptional scales](paper/rough-subsets/README.md)

[稠密素数子集中的哥德巴赫表示数与对数尺度的例外集](paper/rough-subsets/README.zh.md)

The first draft and the [first public preprint](https://github.com/lfalive/math-papers/blob/e21886e87e81cf871f1b11fc6620b838386f048d/paper/rough-subsets/paper.pdf) date to 30 December 2026.

初稿和[首份公开预印本](https://github.com/lfalive/math-papers/blob/e21886e87e81cf871f1b11fc6620b838386f048d/paper/rough-subsets/paper.pdf)均为 2026 年 12 月 30 日。

| PDF | Date · 日期 | Git | GitHub | Results · 结论 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/e21886e87e81cf871f1b11fc6620b838386f048d/paper/rough-subsets/paper.pdf) | 2026-12-30 | [05:00:38](https://github.com/lfalive/math-papers/commit/e21886e87e81cf871f1b11fc6620b838386f048d) | 05:00:40 | Theorem 1 determines the critical density sum $2-\alpha$ under prefix bounds in a growing modulus. At equality one fixed pair of sets misses more than $X/\log X$ targets infinitely often. Theorem 2 gives two terms for extreme quantiles in one class. Theorems 3 and 4 treat sifted tuples and simultaneous exchanges of remainders. Lean checks the abstract oscillation argument and finite rectangle identities.<br>定理 1 确定增长模数上前缀条件的临界密度和 $2-\alpha$。取等号时同一对固定集合可以无穷多次漏掉超过 $X/\log X$ 个目标。定理 2 给出单个余类极端分位数的两项展开。定理 3、4 处理粗糙元组和成段低位交换。Lean 核验抽象振荡判据与有限矩形论证。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/e21886e87e81cf871f1b11fc6620b838386f048d/paper/rough-subsets) · [GitHub push 57425368395](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `67d914a417dcd3a0ad17b52af79a6d809e727a330c88c4d3dcf38db7b7f25fef`

<a id="prime-patterns"></a>

### [Prescribing all Legendre symbols among Goldbach summands](paper/prime-patterns/README.md)

[同时指定哥德巴赫分拆中全部素数间的勒让德符号](paper/prime-patterns/README.zh.md)

The first draft and the [first public preprint](https://github.com/lfalive/math-papers/blob/6ac9886340bef64d93cdabd07a4f310083e8d1cd/paper/prime-patterns/paper.pdf) date to 30 December 2026.

初稿和[首份公开预印本](https://github.com/lfalive/math-papers/blob/6ac9886340bef64d93cdabd07a4f310083e8d1cd/paper/prime-patterns/paper.pdf)均为 2026 年 12 月 30 日。

| PDF | Date · 日期 | Git | GitHub | Results · 结论 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/6ac9886340bef64d93cdabd07a4f310083e8d1cd/paper/prime-patterns/paper.pdf) | 2026-12-30 | [05:55:26](https://github.com/lfalive/math-papers/commit/6ac9886340bef64d93cdabd07a4f310083e8d1cd) | 05:55:28 | Theorem 1 counts logarithmically many representations with every Legendre symbol prescribed, outside a small exceptional set. Theorems 9–11 count arithmetic progressions. Theorem 12 and Corollary 13 allow almost primes at every large even target. Lean covers finite parts.<br>定理 1 对几乎所有偶数给出对数多组分拆的全符号计数。定理 9 至 11 处理等差数列。定理 12 与推论 13 允许几乎素数加数，对每个充分大的偶数成立。Lean 核验有限环节。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/6ac9886340bef64d93cdabd07a4f310083e8d1cd/paper/prime-patterns) · [GitHub push 57433572038](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `8f422ce655130f460b1ed57cf77cb699ba88aa4fdd5746d68873bea6fac3322e`

<a id="prime-midpoints"></a>

### [Prime midpoints and simultaneous Sidon selections in Goldbach representations](paper/prime-midpoints/README.md)

[哥德巴赫分拆中的素数中点与同时 Sidon 选取](paper/prime-midpoints/README.zh.md)

The first draft and the [first public preprint](https://github.com/lfalive/math-papers/blob/e41c5245a78c0fe39d84b41c049796e1be43a4ce/paper/prime-midpoints/paper.pdf) date to 30 December 2026.

初稿和[首份公开预印本](https://github.com/lfalive/math-papers/blob/e41c5245a78c0fe39d84b41c049796e1be43a4ce/paper/prime-midpoints/paper.pdf)均为 2026 年 12 月 30 日。

| PDF | Date · 日期 | Git | GitHub | Results · 结论 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/e41c5245a78c0fe39d84b41c049796e1be43a4ce/paper/prime-midpoints/paper.pdf) | 2026-12-30 | [06:26:37](https://github.com/lfalive/math-papers/commit/e41c5245a78c0fe39d84b41c049796e1be43a4ce) | 06:26:39 | Theorems 1–2 give one choice of prime pairs with prime midpoints and Sidon windows outside a fixed exceptional set. Section 8 uses a separate short interval estimate. Theorem 5 keeps all rows by a weighted Chen sieve, allowing semiprimes in the second column at exceptional indices. Lean proves an abstract selection theorem.<br>定理 1、2 在固定例外集外给出一套兼有素数中点和短窗 Sidon 性质的选取。第 8 节另用短区间估计。定理 5 通过加权陈氏筛保留所有行，在例外下标的第二列允许半素数。Lean 核验抽象选择定理。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/e41c5245a78c0fe39d84b41c049796e1be43a4ce/paper/prime-midpoints) · [GitHub push 57438123975](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `04b494b635d5be1a43ac04900d52b581b4fb79f995c6315434da395b1531a983`

<a id="prime-digits"></a>

### [Congruent digits in Goldbach representations and rough Chen pairs in moving intervals](paper/prime-digits/README.md)

[哥德巴赫分拆的同余位数与移动短区间内的粗糙陈氏分拆](paper/prime-digits/README.zh.md)

The first draft and the [first public preprint](https://github.com/lfalive/math-papers/blob/e6264cf92d4f803316c9bf9aec4519ee41640a50/paper/prime-digits/paper.pdf) date to 30 December 2026. The [second edition](https://github.com/lfalive/math-papers/blob/dc7291155de1b5926e2548a16a8c4dbee171270c/paper/prime-digits/paper.pdf#page=58) of 1 January 2027 adds Sections 21–29 on a positive proportion of arbitrary binary positions and adaptive bit tests.

初稿和[首份公开预印本](https://github.com/lfalive/math-papers/blob/e6264cf92d4f803316c9bf9aec4519ee41640a50/paper/prime-digits/paper.pdf)均为 2026 年 12 月 30 日。2027 年 1 月 1 日[第二版](https://github.com/lfalive/math-papers/blob/dc7291155de1b5926e2548a16a8c4dbee171270c/paper/prime-digits/paper.pdf#page=58)新增第 21 至 29 节，处理任意指定固定正比例的二进位与自适应读位。

| PDF | Date · 日期 | Git | GitHub | Results · 结论 |
| --- | --- | --- | --- | --- |
| [Second edition](https://github.com/lfalive/math-papers/blob/dc7291155de1b5926e2548a16a8c4dbee171270c/paper/prime-digits/paper.pdf) | 2027-01-01 | [00:45:23](https://github.com/lfalive/math-papers/commit/dc7291155de1b5926e2548a16a8c4dbee171270c) | 00:45:40 | Theorem 10 prescribes a positive proportion of arbitrary binary positions. It gives an all-target rough Chen bound and two exceptional-set estimates for true prime pairs. Corollary 11 allows adaptive reads of both summands.<br>定理 10 允许任意指定固定正比例的二进位，给出所有充分大偶数的粗糙陈氏分拆下界和双素数情形的两条例外集估计。推论 11 允许在两个加数上自适应读位。 |
| [First preprint](https://github.com/lfalive/math-papers/blob/e6264cf92d4f803316c9bf9aec4519ee41640a50/paper/prime-digits/paper.pdf) | 2026-12-30 | [06:44:47](https://github.com/lfalive/math-papers/commit/e6264cf92d4f803316c9bf9aec4519ee41640a50) | 06:44:50 | Theorems 1–2 give coherent binary and ternary digits, allowing a rough semiprime on exceptional rows. Theorems 3–6 count Chen pairs in progressions. Theorem 9 permits scattered binary digits.<br>定理 1、2 同时保留二进制和三进制末位，例外行允许粗糙半素数。定理 3–6 计数指定同余类的陈氏分拆。定理 9 处理任意分散的二进位。 |

[Second edition sources and checks · 第二版源码与核验](https://github.com/lfalive/math-papers/tree/dc7291155de1b5926e2548a16a8c4dbee171270c/paper/prime-digits) · [GitHub push 57785752444](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `a09b3b983fd263efb8a59c6775937b89c8e87306e01e64a61c39c800d84f29e1`

[First edition sources and checks · 首版源码与核验](https://github.com/lfalive/math-papers/tree/e6264cf92d4f803316c9bf9aec4519ee41640a50/paper/prime-digits) · [GitHub push 57440698404](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `e4d32d31e25cdffc152125cdf5540367f60aa6e350e398e4dd9e940b8d2973f1`

<a id="binary-words"></a>

### [Goldbach pairs containing all binary words](paper/binary-words/README.md)

[两端含全部等长二进制字串的哥德巴赫分拆](paper/binary-words/README.zh.md)

The first draft and the [first public preprint](https://github.com/lfalive/math-papers/blob/38768cb7ae5cc050240fe965b67458b76c19864e/paper/binary-words/paper.pdf) date to 1 January 2027.

初稿与[首份公开预印本](https://github.com/lfalive/math-papers/blob/38768cb7ae5cc050240fe965b67458b76c19864e/paper/binary-words/paper.pdf)均为 2027 年 1 月 1 日。

| PDF | Date · 日期 | Git | GitHub | Results · 结论 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/38768cb7ae5cc050240fe965b67458b76c19864e/paper/binary-words/paper.pdf) | 2027-01-01 | [02:56:51](https://github.com/lfalive/math-papers/commit/38768cb7ae5cc050240fe965b67458b76c19864e) | 02:56:54 | Joint Poisson limit for missing words in prime pairs, complete strings for almost all targets, a sieve on a union of intervals for every sufficiently large target, and a Lean proof with two primes from $2^{20}$ to $2^{28}-2$.<br>双素数分拆的缺字数联合泊松极限，几乎所有目标的完整字串，适用于每个充分大目标的区间并筛法，以及从 $2^{20}$ 至 $2^{28}-2$ 的完整双素数 Lean 证明。 |

[First edition sources and checks · 首版源码与核验](https://github.com/lfalive/math-papers/tree/38768cb7ae5cc050240fe965b67458b76c19864e/paper/binary-words) · [GitHub push 57803417075](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `27364a3d616ee98398a8f27a845c7df14fc1a2233dfe7f102c0f008d7746d9d8`

<a id="power-shifts"></a>

### [Goldbach asymptotics along sparse shifts and sharp medians for powers](paper/power-shifts/README.md)

[稀疏平移上的哥德巴赫渐近公式与幂次中位数的最优界](paper/power-shifts/README.zh.md)

The first draft and the [first public preprint](https://github.com/lfalive/math-papers/blob/6c1967372211e25b7ed42de53e836338911a3b23/paper/power-shifts/paper.pdf) date to 30 December 2026.

初稿和[首份公开预印本](https://github.com/lfalive/math-papers/blob/6c1967372211e25b7ed42de53e836338911a3b23/paper/power-shifts/paper.pdf)均为 2026 年 12 月 30 日。

| PDF | Date · 日期 | Git | GitHub | Results · 结论 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/6c1967372211e25b7ed42de53e836338911a3b23/paper/power-shifts/paper.pdf) | 2026-12-30 | [04:19:23](https://github.com/lfalive/math-papers/commit/6c1967372211e25b7ed42de53e836338911a3b23) | 04:19:25 | Theorem 1 gives the full asymptotic under a sample moment condition. Corollary 2 applies to rounded curves. Theorems 3 and 4 determine the median along integral powers and the optimal factor outside a small exceptional set, including the endpoint. Lean checks finite inequalities. An external computation gives 2.14684358 < $M_2$ < 2.14684418.<br>定理 1 给出抽样矩条件下的完整渐近公式，推论 2 处理取整曲线。定理 3、4 确定整数幂平移的中位数及舍去少量基点后的最优因子，含端点。Lean 核验有限不等式，平方常数由外部整数计算夹逼。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/6c1967372211e25b7ed42de53e836338911a3b23/paper/power-shifts) · [GitHub push 57419104993](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `1e90f311b4f9b820652c3999ecaef69f36e980c9599cd088ed6a41bd2c81157d`

<a id="prime-grids"></a>

### [Goldbach sums in individual progressions up to the two-thirds range](paper/prime-grids/README.md)

[模数可达三分之二次幂范围的哥德巴赫均方公式](paper/prime-grids/README.zh.md)

The first draft and the [first public preprint](https://github.com/lfalive/math-papers/blob/c42b62fb3d1e6c4b4010218ce7687dee74e5f477/paper/prime-grids/paper.pdf) date to 30 December 2026.

初稿和[首份公开预印本](https://github.com/lfalive/math-papers/blob/c42b62fb3d1e6c4b4010218ce7687dee74e5f477/paper/prime-grids/paper.pdf)均为 2026 年 12 月 30 日。

| PDF | Date · 日期 | Git | GitHub | Results · 结论 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/c42b62fb3d1e6c4b4010218ce7687dee74e5f477/paper/prime-grids/paper.pdf) | 2026-12-30 | [03:32:04](https://github.com/lfalive/math-papers/commit/c42b62fb3d1e6c4b4010218ce7687dee74e5f477) | 03:32:05 | Theorem 1 gives a mean square formula in each modulus with small radical up to the two-thirds range. Theorems 6 and 8 cover a possible real zero correction and simultaneous high and low bit labels. Lean verifies the finite denominator bound and graph implications.<br>定理 1 给出不同素因子之积受限的模数在三分之二次幂范围内的逐模数均方公式。定理 6 和 8 给出可能的实零点修正与高低位同时估计。Lean 核验有限分母界及图论推论。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/c42b62fb3d1e6c4b4010218ce7687dee74e5f477/paper/prime-grids) · [GitHub push 57411741792](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `2ce2151a75ef31fac9d1e66997c38d1ac7ed8624c7a5ce070d9e8dd7b1ac9065`

<a id="prime-bases"></a>

### [Prime partners for unique sums in sparse additive bases](paper/prime-bases/README.md)

[稀疏加法基中共用素数加数的唯一表示](paper/prime-bases/README.zh.md)

The first draft and the [first public preprint](https://github.com/lfalive/math-papers/blob/1776473a366ad3bc12e932f6f06b18d3dfe29201/paper/prime-bases/paper.pdf) date to 30 December 2026.

初稿和[首份公开预印本](https://github.com/lfalive/math-papers/blob/1776473a366ad3bc12e932f6f06b18d3dfe29201/paper/prime-bases/paper.pdf)均为 2026 年 12 月 30 日。

| PDF | Date · 日期 | Git | GitHub | Results · 结论 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/1776473a366ad3bc12e932f6f06b18d3dfe29201/paper/prime-bases/paper.pdf) | 2026-12-30 | [03:53:05](https://github.com/lfalive/math-papers/commit/1776473a366ad3bc12e932f6f06b18d3dfe29201) | 03:53:07 | Theorems 1 and 2 construct sparse bases from primes and products of two primes with shared partners or prescribed counts of unique sums. Lean checks Theorem 7 and the qualitative reduction for primes in Theorem 6, under their stated assumptions.<br>定理 1、2 用素数与两个素数之积构造稀疏加法基，保证共用加数或精确指定唯一表示数量。Lean 按给定假设核验定理 7 和定理 6 的纯素数定性归约。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/1776473a366ad3bc12e932f6f06b18d3dfe29201/paper/prime-bases) · [GitHub push 57415017345](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `b2e1cef1fd6ab54a189046c61ceffb46a4d884a8011bf3bd25eadc38826c5238`

<a id="prime-rows"></a>

### [Low-rank approximation of Goldbach rows](paper/prime-rows/README.md)

[哥德巴赫行的低秩近似](paper/prime-rows/README.zh.md)

The first draft and the [first public preprint](https://github.com/lfalive/math-papers/blob/c35759d179ca205bd23ca9b294e9e1c16a8f0b5b/paper/prime-rows/paper.pdf) date to 30 December 2026.

初稿和[首份公开预印本](https://github.com/lfalive/math-papers/blob/c35759d179ca205bd23ca9b294e9e1c16a8f0b5b/paper/prime-rows/paper.pdf)均为 2026 年 12 月 30 日。

| PDF | Date · 日期 | Git | GitHub | Results · 结论 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/c35759d179ca205bd23ca9b294e9e1c16a8f0b5b/paper/prime-rows/paper.pdf) | 2026-12-30 | [00:57:04](https://github.com/lfalive/math-papers/commit/c35759d179ca205bd23ca9b294e9e1c16a8f0b5b) | 00:57:07 | Theorem 1 determines the order of the sum of the first $d$ squared singular values when the rows carry a fixed positive fraction of pairs. Theorem 2 gives explicit bounds. Lean verifies the finite steps between analytic inputs.<br>当保留的行包含固定比例配对时，定理 1 确定前 $d$ 个奇异值的平方和量级。定理 2 给出显式界。Lean 核验分析估计之间的有限推导。 |
| [v2](https://github.com/lfalive/math-papers/blob/daaf2de171c7b9533b523fa6b56b549695cec8a8/paper/prime-rows/paper.pdf) | 2026-12-30 | [02:23:10](https://github.com/lfalive/math-papers/commit/daaf2de171c7b9533b523fa6b56b549695cec8a8) | 02:23:11 | Theorems 6–7 cover any progression step. Theorem 13 gives optimal second terms in two universal interval estimates when $d\to\infty$, $d=o(H)$. Theorem 15 realizes both spectra. Lean proves the explicit unweighted interval lower bound with constant $1/112$ using a public formal proof of the large sieve.<br>定理 6–7 覆盖任意步长。当 $d\to\infty$ 且 $d=o(H)$ 时，定理 13 给出两类区间通用下界的最优常数项。定理 15 构造实现这两种谱的矩阵。无权区间的 $1/112$ 下界在 Lean 中接入公开大筛证明。 |

[v2 proofs and checks · 第二版证明与复核](https://github.com/lfalive/math-papers/tree/daaf2de171c7b9533b523fa6b56b549695cec8a8/paper/prime-rows) · [GitHub push 57400821646](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `d69de1d314d6720083b671787eab78a67a6ce74d07ddf733e0baf245a42cb2d8`

[First proofs and checks · 首版源码与核验](https://github.com/lfalive/math-papers/tree/c35759d179ca205bd23ca9b294e9e1c16a8f0b5b/paper/prime-rows) · [GitHub push 57386757809](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `c934fd36516b97f2e6341b030a50e1f5c1cf2aa35c67885d9948d78832b8ec31`

<a id="prime-ranks"></a>

### [Gaps in prime rank among Goldbach summands](paper/prime-ranks/README.md)

[哥德巴赫分拆中素数加数的名次间隔](paper/prime-ranks/README.zh.md)

The first draft and the [first public preprint](https://github.com/lfalive/math-papers/blob/d3be34d31b9d4e7d2edf12af68c6e1ef42c34586/paper/prime-ranks/paper.pdf) date to 1 January 2027.

初稿与[首份公开预印本](https://github.com/lfalive/math-papers/blob/d3be34d31b9d4e7d2edf12af68c6e1ef42c34586/paper/prime-ranks/paper.pdf)均为 2027 年 1 月 1 日。

| PDF | Date · 日期 | Git | GitHub | Results · 结论 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/d3be34d31b9d4e7d2edf12af68c6e1ef42c34586/paper/prime-ranks/paper.pdf) | 2027-01-01 | [03:29:42](https://github.com/lfalive/math-papers/commit/d3be34d31b9d4e7d2edf12af68c6e1ef42c34586) | 03:29:44 | In short windows, retaining a proportion $1-o(1)$ of the marks in a symmetric isolated set with rank gaps exceeding $d$ outside $o(H)$ targets is possible exactly when $d=o(\log N)$. Smaller gaps admit stronger exceptional estimates. Finite sieve, matching and block arguments in Lean.<br>短窗内允许 $o(H)$ 个例外时，能保留比例 $1-o(1)$ 的对称孤立标记且名次间隔大于 $d$ 的充要条件是 $d=o(\log N)$。较小间隔下有更强的例外集估计。Lean 部分包括有限筛、匹配和分块。 |

[First edition sources and checks · 首版源码与核验](https://github.com/lfalive/math-papers/tree/d3be34d31b9d4e7d2edf12af68c6e1ef42c34586/paper/prime-ranks) · [GitHub push 57807618558](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `cc058c34647f0ded04ebecfa495e6d6f575281e3619a537847b684565fa9051d`

<a id="three-translates"></a>

### [Three translates with small quadratic overlap](paper/three-translates/README.md)

[三个平移的二次交叠上界](paper/three-translates/README.zh.md)

The first draft and the [first public preprint](https://github.com/lfalive/math-papers/blob/edee57acba370b5d304e80c2c3cb6d3f1dd99203/paper/three-translates/paper.pdf) date to 1 January 2027.

初稿与[首份公开预印本](https://github.com/lfalive/math-papers/blob/edee57acba370b5d304e80c2c3cb6d3f1dd99203/paper/three-translates/paper.pdf)均为 2027 年 1 月 1 日。

| PDF | Date · 日期 | Git | GitHub | Results · 结论 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/edee57acba370b5d304e80c2c3cb6d3f1dd99203/paper/three-translates/paper.pdf) | 2027-01-01 | [01:23:08](https://github.com/lfalive/math-papers/commit/edee57acba370b5d304e80c2c3cb6d3f1dd99203) | 01:23:13 | Theorem 1 gives the sharp $T/2$ saving with three translates. Theorem 5 identifies the limiting cost under interval bounds. Lean verifies the discrete selection and the numbers in Corollary 6 from the two interval hypotheses. The cited arithmetic input uses Dirichlet GRH. The mass bound for cost 10 is open.<br>定理 1 用三个平移取得最优的 $T/2$ 节省。定理 5 确定区间限制下的极限费用。Lean 核验离散选取和推论 6 从两条区间假设推出的数值界。引用的算术输入使用狄利克雷广义黎曼猜想，费用 10 的质量条件仍待证。 |

[Proofs · 证明](https://github.com/lfalive/math-papers/tree/edee57acba370b5d304e80c2c3cb6d3f1dd99203/paper/three-translates) · [GitHub push 57790975169](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `36a243bdcddbec204267bc52a4c2bd4af21d974304ac2b665857c9536ee12062`

<a id="prime-translates"></a>

### [Avoiding logarithmically many prime translates](paper/prime-translates/README.md)

[对数多个素数平移的遗漏下界](paper/prime-translates/README.zh.md)

First draft and first public preprint on 27 December 2026. 初稿和首次公开预印本日期均为 2026 年 12 月 27 日。

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/1d8539c28cd4909c3728ff99d7cacea1de5e00e6/paper/prime-translates/paper.pdf) | 2026-12-27 | [23:31:46](https://github.com/lfalive/math-papers/commit/1d8539c28cd4909c3728ff99d7cacea1de5e00e6) | 23:31:51 | Doubly exponential lower bounds with coefficients $2$ and $4C_2$, degree estimates, optimal mean and equality for dense pools under random sampling. Lean verifies the continuous variational and finite residue results.<br>双指数下界的内层系数为 $2$ 与 $4C_2$。另证阶数界、随机选取的最优平均遗漏率及正密度池取等条件。Lean 核验连续变分与有限剩余类部分。 |
| [v2](https://github.com/lfalive/math-papers/blob/9ffd9b0c641d75ee92c729690e3008de7d36b2db/paper/prime-translates/paper.pdf) | 2026-12-28 | [00:06:17](https://github.com/lfalive/math-papers/commit/9ffd9b0c641d75ee92c729690e3008de7d36b2db) | 00:06:23 | Theorem 5 proves the lower tail by finite covering estimates. It allows 2 in the pool and includes a fixed-modulus version for $k\le K\log X$. Lean verifies the bound at the limit of the Euler averages. The Bernoulli formula for the limit is proved on paper.<br>定理 5 用有限覆盖估计另证下尾界。允许候选池含 2，另有 $k\le K\log X$ 的固定模数版本。Lean 证明以有限欧拉平均的极限为基准的下尾界。该极限的伯努利公式为纸笔证明。 |

[v2 sources and checks · 第二版源码与核验](https://github.com/lfalive/math-papers/tree/9ffd9b0c641d75ee92c729690e3008de7d36b2db/paper/prime-translates) · [GitHub push 56977163938](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `a3eff990bbe9214a24267b75b31c9ca5f79a5f00407f88ab7cb012fd3f7be471`

[v1 sources and checks · 首版源码与核验](https://github.com/lfalive/math-papers/tree/1d8539c28cd4909c3728ff99d7cacea1de5e00e6/paper/prime-translates) · [GitHub push 56972590394](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `aeb6a41a8bd1d2d1a97cc2112a9a98ee1e3346124613530f469475d6bce81020`

<a id="common-summands"></a>

### [Common prime summands for shifted Goldbach problems](paper/common-summands/README.md)

[平移哥德巴赫表示中的共同素数加数](paper/common-summands/README.zh.md)

First draft and first public preprint on 28 December 2026. 初稿和首次公开预印本日期均为 2026 年 12 月 28 日。

[Version 4](https://github.com/lfalive/math-papers/blob/6b13dfa4d4d69d74814cad5c021cc6a7dc971346/paper/common-summands/paper.pdf) of 30 December adds local counts, signed sums and unconditional cost bounds in Sections 9–13. 12 月 30 日[第四版](https://github.com/lfalive/math-papers/blob/6b13dfa4d4d69d74814cad5c021cc6a7dc971346/paper/common-summands/paper.pdf)在第 9–13 节增加短窗分布、有符号和及无条件代价界。

[Version 5](https://github.com/lfalive/math-papers/blob/4753d0939246799bbc7def433f12b34e48846379/paper/common-summands/paper.pdf) of 1 January 2027 adds the minimum cost at fixed cardinality, its second-order correction and the distribution of near minimizers in Sections 14–16. 第五版于 2027 年 1 月 1 日新增第 14–16 节，给出固定平移数的最小代价、二阶修正与近极值分布。

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/fb321938e2dc210e0438e716e7a3413c5634a783/paper/common-summands/paper.pdf) | 2026-12-28 | [00:28:12](https://github.com/lfalive/math-papers/commit/fb321938e2dc210e0438e716e7a3413c5634a783) | 00:28:16 | **See the v2 correction on Dirichlet GRH.** Shared prime summands for growing sets of shifts. For fixed size in a progression, a positive proportion attain the order of the mean uniformly in the modulus. Lean verifies the sieve, selection and transfers from five published statements.<br>**请先看第二版对狄利克雷广义黎曼猜想的更正。** 多项平移的共同素数加数。固定项数时，等差数列中正比例的子集达到均值量级，比较常数与模数无关。Lean 核验上界筛、选取及五条公开命题的转移。 |
| [v2](https://github.com/lfalive/math-papers/blob/bca8ba16da780c878d3782a78534747351538bbb/paper/common-summands/paper.pdf) | 2026-12-28 | [00:39:28](https://github.com/lfalive/math-papers/commit/bca8ba16da780c878d3782a78534747351538bbb) | 00:39:33 | Correction. Both theorems and both corollaries assume two exceptional set estimates. The cited proof of the first uses Dirichlet GRH. Selection given the central counts is independent of GRH. The Lean proofs are unchanged.<br>更正。两个定理和两个推论都以两条例外集估计为前提，第一条的上游证明使用狄利克雷广义黎曼猜想。给定中央计数后，选取结论不依赖这一猜想。Lean 证明未变。 |
| [v3](https://github.com/lfalive/math-papers/blob/bdc2a93fbe11858bb72532c2de046d07277d1915/paper/common-summands/paper.pdf) | 2026-12-29 | [23:30:20](https://github.com/lfalive/math-papers/commit/bdc2a93fbe11858bb72532c2de046d07277d1915) | 23:30:23 | Unconditional Theorems 3–4 and Corollary 3. For every large even integer, selected shifts can share prime summands with rough composite complements. A separate formula gives the leading term of the mean without the roughness restriction. Paper proofs. The cost extension still uses both exceptional set assumptions. Lean sources unchanged.<br>新增无条件定理 3、4 和推论 3。对每个充分大的偶数，能选出平移量，使共同加数在原目标上的补数为粗合数。去掉粗糙条件时另有均值主项。新结论均为纸笔证明，同时要求平移目标满足代价界仍需两条例外集假设。Lean 源码未变。 |
| [v4](https://github.com/lfalive/math-papers/blob/6b13dfa4d4d69d74814cad5c021cc6a7dc971346/paper/common-summands/paper.pdf) | 2026-12-30 | [01:27:35](https://github.com/lfalive/math-papers/commit/6b13dfa4d4d69d74814cad5c021cc6a7dc971346) | 01:27:45 | Unconditional Theorems 5–9. The window $n^{8/33+\varepsilon}\le H\le n/8$ has $O_A(H/\log^A n)$ exceptional shifts for both goodness conditions. Sections 12–13 give unsigned and signed counts for all cutoffs and two correction terms for the rough composite density. Lean covers finite estimates and numerical enclosures. The original arbitrary sparse set theorem retains its assumptions.<br>新增无条件定理 5–9。在上述窗口中，两项合格要求的例外总数至多为 $O_A(H/\log^A n)$。第 12、13 节同时处理所有筛限的无符号与有符号计数，并给出粗合数密度的两个修正项。Lean 核验有限估计和数值区间。原有任意稀疏集合定理保留其假设。 |
| [v5](https://github.com/lfalive/math-papers/blob/4753d0939246799bbc7def433f12b34e48846379/paper/common-summands/paper.pdf) | 2027-01-01 | [01:45:49](https://github.com/lfalive/math-papers/commit/4753d0939246799bbc7def433f12b34e48846379) | 01:45:53 | Theorem 10 prescribes the number of translations. For typical shifted targets the expansion through second order requires $kY/(m\log^2m)\to\infty$. Corollary 7 retains the diagonal in the bounded range.<br>定理 10 固定平移数量，在典型平移目标上给出二阶展开，要求 $kY/(m\log^2m)\to\infty$。推论 7 在配额有界时保留对角项。 |

[v5 sources and checks · 第五版源码与核验](https://github.com/lfalive/math-papers/tree/4753d0939246799bbc7def433f12b34e48846379/paper/common-summands) · [GitHub push 57794059384](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `3364810b9e85b027c8cb79dfd2964569f74ad56e1e8c3a8a1d80969f79a0b48f`

[v4 sources and checks · 第四版源码与核验](https://github.com/lfalive/math-papers/tree/6b13dfa4d4d69d74814cad5c021cc6a7dc971346/paper/common-summands) · [GitHub push 57391813882](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `e0f29632785a2581a3fdf8822d0ea85ae062743e6f7f8c66d71d4c50c37630f1`

[v3 sources and checks · 第三版源码与核验](https://github.com/lfalive/math-papers/tree/bdc2a93fbe11858bb72532c2de046d07277d1915/paper/common-summands) · [GitHub push 57372300682](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `cb44e070ef30247534952137cad2fc4742028c8ad31a2225265d9eff3d519a59`

[v2 sources and checks · 更正稿源码与核验](https://github.com/lfalive/math-papers/tree/bca8ba16da780c878d3782a78534747351538bbb/paper/common-summands) · [GitHub push 56981563497](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `3805ececcab0941b6b8dae60b7ba541e7a52f077fd1ab694e02bbf7e78722052`

[v1 sources and checks · 首版源码与核验](https://github.com/lfalive/math-papers/tree/fb321938e2dc210e0438e716e7a3413c5634a783/paper/common-summands) · [GitHub push 56980062857](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `6abee73175b2f4de19ab584b326363d4a5727cc35c7472d9b8b77d30f7efc608`

<a id="xor-pairs"></a>

### [Partial binary translations and correlations of Goldbach representations](paper/xor-pairs/README.md)

[二进制部分平移与哥德巴赫表示的相关估计](paper/xor-pairs/README.zh.md)

The combinatorial draft dates to 29 December 2026. The digital sieve and the [first public preprint](https://github.com/lfalive/math-papers/blob/b501c2213eec81af25cdea48b1ce06a3efc2a2ee/paper/xor-pairs/paper.pdf) date to 30 December 2026.

组合初稿完成于 2026 年 12 月 29 日，数字筛和[首份公开预印本](https://github.com/lfalive/math-papers/blob/b501c2213eec81af25cdea48b1ce06a3efc2a2ee/paper/xor-pairs/paper.pdf)均为 12 月 30 日。

| PDF | Date · 日期 | Git | GitHub | Results · 结论 |
| --- | --- | --- | --- | --- |
| [First preprint](https://github.com/lfalive/math-papers/blob/b501c2213eec81af25cdea48b1ce06a3efc2a2ee/paper/xor-pairs/paper.pdf) | 2026-12-30 | [00:26:42](https://github.com/lfalive/math-papers/commit/b501c2213eec81af25cdea48b1ce06a3efc2a2ee) | 00:26:46 | Theorem 1 classifies orbits and characterizes diameters at most two and three. Theorem 6 gives the pointwise upper bound $O_K(N(\log b)^{12}/b^4)$ for each nonzero mask. Corollary 7 allows an exceptional set. Lean covers the combinatorial criteria and the discrete part of the digital proof.<br>定理 1 刻画轨道及两步、三步的充要条件。定理 6 对每个非零掩码给出一致上界 $O_K(N(\log b)^{12}/b^4)$。推论 7 的无条件结论允许有例外。Lean 核验组合判据和数字筛中的离散推导。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/b501c2213eec81af25cdea48b1ce06a3efc2a2ee/paper/xor-pairs) · [GitHub push 57381751312](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `d6d4d420fd4e9396d20dda307fbcf34d51fa1609db67f1154cae806162fd32ab`

<a id="thin-primes"></a>

### [A thin partition of the primes for simultaneous Goldbach representations](paper/thin-primes/README.md)

[素数的固定稀疏分组与同时哥德巴赫表示](paper/thin-primes/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First](https://github.com/lfalive/math-papers/blob/304d18f4cb0566da7f4c8f3e9c772609ce1d06ed/paper/thin-primes/thin-primes.pdf) | 2026-12-17 | [22:25:46](https://github.com/lfalive/math-papers/commit/304d18f4cb0566da7f4c8f3e9c772609ce1d06ed) | 22:25:55 | One thin partition works in many classes for almost all even targets. The transfer and counting results have Lean proofs.<br>一个固定稀疏分组同时覆盖几乎所有偶目标的多个组别，Lean 核验迁移与计数。 |
| [Relink](https://github.com/lfalive/math-papers/blob/bdd2bfbc559e927b5b469424703fd0d16929a9f1/paper/thin-primes/paper.pdf) | 2026-12-17 | [23:39:49](https://github.com/lfalive/math-papers/commit/bdd2bfbc559e927b5b469424703fd0d16929a9f1) | 23:39:55 | The file moves and the link to the external Lean check changes. The mathematics is unchanged.<br>文件迁移，更新 Lean 独立核验链接，数学内容不变。 |

<a id="prime-interval"></a>

### [Disjoint prime pairs for 25,000 prescribed sums near a billion](paper/prime-interval/README.md)

[为十亿附近的 25,000 个指定偶数分配互不重复的素数对](paper/prime-interval/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First](https://github.com/lfalive/math-papers/blob/a5b04ed88a42ae3578a119160c39ac8e4cf353b3/paper/prime-interval/paper.pdf) | 2026-12-18 | [23:23:52](https://github.com/lfalive/math-papers/commit/a5b04ed88a42ae3578a119160c39ac8e4cf353b3) | 23:23:56 | Lean certifies disjoint prime pairs for lists of up to 25,000 targets in a fixed interval, allowing repeats.<br>在指定区间内为至多 25,000 个可重复目标分配互不相交的素数对，结论由 Lean 核验。 |

<a id="sidon-erasures"></a>

### [Sidon erasures in several prime-pair graphs](paper/sidon-erasures/README.md)

[多个素数配对图的 Sidon 集删除问题](paper/sidon-erasures/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First](https://github.com/lfalive/math-papers/blob/cb8e9db3424b909dcd625fd7f1c184c6c31e09d3/paper/sidon-erasures/paper.pdf) | 2026-12-19 | [09:25:17](https://github.com/lfalive/math-papers/commit/cb8e9db3424b909dcd625fd7f1c184c6c31e09d3) | 09:25:24 | Joint and partial Sidon erasures in prime-pair graphs, with a stronger estimate for congruent targets.<br>多个素数配对图的联合与部分删除界，同余目标有更强估计。 |

<a id="sidon-banks"></a>

### [A fixed Sidon set of small prime summands](paper/sidon-banks/README.md)

[用一个固定的 Sidon 素数集寻找小素加数](paper/sidon-banks/README.zh.md)

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [First](https://github.com/lfalive/math-papers/blob/bdd2bfbc559e927b5b469424703fd0d16929a9f1/paper/sidon-banks/paper.pdf) | 2026-12-17 | [23:39:49](https://github.com/lfalive/math-papers/commit/bdd2bfbc559e927b5b469424703fd0d16929a9f1) | 23:39:55 | A fixed Sidon set of small prime summands via a deterministic transfer. The analytic input assumes Dirichlet GRH.<br>借助确定性迁移选出固定的 Sidon 小素数集，解析输入依赖 Dirichlet 广义黎曼猜想。 |

## Withdrawn preprints · 已撤下的预印本

<a id="visit-walk"></a>

### [Return times for a walk with jumps given by visit counts](paper/visit-walk/README.md)

[按访问次数跳跃的整数游走何时回到零](paper/visit-walk/README.zh.md)

**Withdrawn on 27 December 2026.** Earlier work covers the layer formula and binary bound. See the [withdrawal notice](paper/visit-walk/README.md) for sources and the change of coordinates.

**2026 年 12 月 27 日撤稿。** 已有工作覆盖分层公式与二进制界，来源和坐标对应见[撤稿说明](paper/visit-walk/README.zh.md)。

| PDF | Date · 日期 | Git | GitHub | Change · 本版内容 |
| --- | --- | --- | --- | --- |
| [Archived preprint](https://github.com/lfalive/math-papers/blob/5d12a1a3cbd19af32d159e5515916a6056645a6c/paper/visit-walk/paper.pdf) | 2026-12-27 | [16:12:11](https://github.com/lfalive/math-papers/commit/5d12a1a3cbd19af32d159e5515916a6056645a6c) | 16:12:10 | For OEIS A399658, a minimum over permutation-invariant covers and a binary digit bound give $a(n)\sim n^2$. The linear error conjecture remains open.<br>分层置换不变覆盖的极小化公式和二进制误差界给出 $a(n)\sim n^2$，线性误差猜想仍待解决。 |

[Sources and checks · 当版源码与核验](https://github.com/lfalive/math-papers/tree/5d12a1a3cbd19af32d159e5515916a6056645a6c/paper/visit-walk) · [GitHub push 56918921736](https://api.github.com/repos/lfalive/math-papers/activity?per_page=100) · SHA-256 `9297deafe49d6698d9333e660a8a0575c3ba0598750d4857eda897dde465c159`
