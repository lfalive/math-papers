# A degree multiplicity bound for 2-domination

lfalive · Fifth revision of 2026-12-26 · [First public preprint 2026-12-20](https://github.com/lfalive/math-papers/blob/269a381e90c3f27cdc4302474dbe628e3a67ccf9/paper/quartile-domination/paper.pdf) · [Version history](../../VERSIONS.md#quartile-domination)

[Paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

For a finite connected simple graph on $n>2$ vertices, let $a$ be the number of vertices of degree at most two. Let $m$ be the largest number of occurrences of any one degree. The minimum size of a set in which every outside vertex has at least two neighbours is denoted by $\gamma_2$.

## The improved bound at $n\le56m$

[Theorem 28](Narrow.tex) improves on Section 19 and Appendix C. For every finite simple graph of minimum degree at least three,

$$
n\le56m \quad\Longrightarrow\quad 10^6\gamma_2\le15997117m.
$$

At first quartile degree 15 a counterexample has minimum degree at least three, $50.338m<n\le52m$, and more than $0.796m$ vertices of degree three. For $m=2,3,4$, respectively, all degrees from three through $15,14,7$ must occur exactly $m$ times. The [Lean proof](lean/Narrow389.lean) charges neighbours of degrees three and four separately. Replacing the cost of each low vertex by one leaves a final low-degree case eliminated by [sampling about one root](lean/QuotaMix389.lean).

At $q=13$ and $m\ge13$ a counterexample cannot have a low vertex. This follows arithmetically from the first price bound in E.1.

[Table E.4](lean/Through389.lean) relates order, low vertices and degree multiplicity. The [reductions](lean/Tightened389.lean) for both conventions still require a proof in the remaining cases at $5\le q\le15$. Section 39 gives stronger small-multiplicity restrictions on paper.

[ReplayRange.py](checks/ReplayRange.py) covers 242 modules with 312 axiom checks including previous results. Use `--only-range` for 150 modules with 193 checks up to `Narrow389`. [RebuildQuotas.py](checks/RebuildQuotas.py) regenerates the five sampling tables. [QuotaAudit.py](checks/QuotaAudit.py) checks the 37 interpolation rows, degree prices and constants in Table E.4 independently.

## Result

Theorem 1 gives the bound

$$
\gamma_2 < a + 0.17541144\,n + 6.46792824\,m.
$$

Order the degrees as $d_1\le\cdots\le d_n$ and put $q=d_{\lceil n/4\rceil}$. If $q\ge17$, then $n\le 4((q-2)m+a)$ and $m\ge2$, so

$$
\gamma_2 + 1 \le m(q+a).
$$

This proves the high-quartile case of [Graffiti.pc Conjecture 389a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/). On orders divisible by four we use the original index $n/4$. On other orders this is the [ceiling variant](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture389a/). The corollary uses the ceiling convention. It does not treat a general floor variant.

## The lower quartiles

The revision proves both conventions for $q\le4$ and $q\ge16$. The general cases $5\le q\le15$ remain open here. [Theorem 5](Cuts.tex) covers $q\le3$ and gives the small-multiplicity calculation at $q=4$. For $m\ge3$ a maximum cut reduces that case to $a=0$, $n=8m$ and $\gamma_2=4m$.

[Theorems 18–19 and Corollary 20](Anchor.tex) rule this out. For any nonempty finite simple graph of minimum degree at least three,
$$
 n\le8m\quad\Longrightarrow\quad \gamma_2<3.997695m.
$$
With a perfect matching the bound improves to $\gamma_2<3.9974m$. A sample starts with one endpoint of each matched pair. When a replacement adds a neighbour of a removed vertex, that vertex needs only one further neighbour. For a maximum matching, vertices missed by the matching get independent coins. Their extra cost is at most $0.07003$ apiece. The degree bound extends to graphs with low vertices by restoring missing degrees across copies. It implies $(n-a)/m>10.442$ at $q=5$ and $(n-a)/m>12.9187$ at $q=6$ in any counterexample.

[Section 11](Reserve.tex), [Lemma 8](Extension.tex) and [Theorem 13](Marked.tex) describe the equality case $2\gamma_2=n$ with minimum degree at least three. Every maximum cut has a perfect crossing matching. If $w$ vertices have exactly two crossing neighbours and $\tau$ is the fewest edge deletions making the graph bipartite, then $812w\ge350n-2573m$ and $576\tau\ge303n-1942m$.

[Theorem 16 and Corollary 17](Secondary.tex) give separate short-cycle estimates when $n\le8m$, the minimum degree is at least three and $M$ is a perfect matching. They give $\gamma_2<3.9916m$ in the absence of four-cycles. The proof uses a second matching between pairs of $M$.

## The new high-quartile threshold

[Theorem 10 and Corollary 11](Pairs.tex) prove $q=16$ under both quartile conventions. More generally, for every nonempty finite simple graph of minimum degree at least three, even if disconnected,

$$
n\le56m \quad\Longrightarrow\quad \gamma_2<15.999m.
$$

An initial selection may include entire trees of $h$ vertices that can be replaced with $h-1$ outside vertices. [Theorem 9](Trees.tex) and the [cost calculation](TreeCosts.tex) improve the estimate at $q=17$ to $\gamma_2<16.893m+1.513a$ and give order restrictions for $9\le q\le15$. They also handle the $a>0$ branch at $q=16$.

For $a=0$, minimizing a potential determines a set of forced vertices. We round a fractional bipartite subgraph and let opposite ends of its edges test complementary random labels. [Section 18](PairCosts.tex) controls the dependence inside each neighbourhood. [Section 19](PairTotal.tex) bounds the total expected cost. The [appendix](TreeRoots.tex) gives a separate check for $m=2,3$ using two prescribed roots in the last case.

[Corollary 12](LowCosts.tex) assigns unit cost to every vertex of degree at most two. A counterexample at $q=15$ then requires $a=0$ and $50.33m<n\le52m$. At $q=14$ it requires $(n-a)/m>44.67$ and $a=0$ for $m\ge4$. At $q=17$ we obtain $\gamma_2<16.702m+1.528a$.

## A short-cycle condition at quartile 15

[Theorem 14 and Corollary 15](ShortCycles.tex) require $c_*>281m/131$ in a counterexample at $q=15$. Here $c_*$ counts triangles containing a vertex of degree at most 17 and four-cycles with two opposite vertices of degree at most 17. In particular this excludes all graphs of girth at least five. For minimum degree at least three and $n\le52m$, the bound is $\gamma_2<14.9438m+0.0262c_*$. A weighted version permits cycles to share the cost of deleting an arc.

[Theorem 21](Triangle.tex) allows arbitrary triangles. If $c_4$ counts only the indicated four-cycles, then $\gamma_2<14.969m+0.023232c_4$. Thus $c_4>4m/3$ is necessary. An edge is marked when it lies in two counted short cycles, at least one of them a four-cycle. If $b'$ is the number of distinct endpoints of such edges, [Theorem 22](Sparse.tex) gives $\gamma_2<14.99295m+0.352b'$. A counterexample requires $b'>m/50$ and $\sum_e(t_e-1)_+>97m/1000$, where $t_e$ counts the indicated cycles through $e$.

[Theorem 23](Few.tex) gives a table of bounds on the number of low vertices for $5\le q\le15$. [Corollary 24](Three.tex) sharpens it. At $q=15$ the possible orders reduce to $104$ for $m=2$ and $153$ through $156$ for $m=3$. In the version with $4\mid n$, only $104$ and $156$ remain at these multiplicities. At $q=14$ one needs $a=0$ for $m\ge3$ and at $q=13$ for $m\ge14$. These restrictions leave the general case open.

The first archived PDF and first public preprint coincide on 20 December 2026. No earlier draft date is asserted. Theorems 5, 9, 10, 13, 14, 16, 18, 19, 21, 22 and 23, Lemma 8 and Corollaries 11, 12, 15, 17, 20 and 24 first appeared in the [earlier revision of 26 December](https://github.com/lfalive/math-papers/blob/cf48cf0ee1c695b173a2e766fdf6f0c55a7e749d/paper/quartile-domination/paper.pdf). The [second revision](https://github.com/lfalive/math-papers/blob/e3df0d0272cf402e58650ec958ff1487766eb857/paper/quartile-domination/paper.pdf) added Theorem 25 and the full Lean proof of Corollary 2. The [third revision](https://github.com/lfalive/math-papers/blob/e7a40a39cffe6ce8b7181ac4af2374ac447d9b84/paper/quartile-domination/paper.pdf) added Theorem 26 and proved Theorem 10 and Corollary 11 in Lean. The [fourth revision](https://github.com/lfalive/math-papers/blob/ecdaf256e2b3617e54c60ab8803434a3d5c4a92c/paper/quartile-domination/paper.pdf) added Theorem 27 and a full Lean proof at quartile four. The fifth revision adds Theorem 28 on unused degree multiplicities and the order table in E.4. The original numbers of Theorem 1, Corollary 2 and Lemmas 3–4 are unchanged.

## A Lean proof for all graphs at quartile four

[Appendix D, Theorem 27](Grid4.tex), proves the $q=4$ assertion for both conventions. The [top-level theorem](lean/Fourth389.lean) is `WoW389.four`. It applies to every connected finite simple graph with more than two vertices and $q=4$. No hypothesis on $m$ or $a$ remains.

* With minimum degree at least three and a perfect matching, [the degree prices](lean/Anchor389.lean) give $10^{10}\gamma_2\le39973777303m$ when $n\le8m$. The priority calculation uses 160 intervals, 371 row patterns and 16,481 ordered endpoint comparisons. The coefficient $3.9973777303$ is slightly larger than in Theorem 18. A [maximum cut](lean/Tight389.lean) and [matching across it](lean/Match389.lean) suffice for $a=0$ or $m\ge3$.
* For $m=2$ and $a>0$, [fix at most two low vertices](lean/Approach389.lean), including every leaf. Use zero, two or three roots to partition the remaining vertices by adjacency. The [profile table](checks/four/Profiles4.jsonl) has 395 entries, giving 578 ordered profiles. [Kernel checks](lean/Lookup389.lean) verify coverage and the integer inequalities. [Audit4.py](checks/four/Audit4.py) separately tests the 578 profiles and 507,615 vectors of class counts. The floating-point margins are unused.
* [Combined389.lean](lean/Combined389.lean) reduces both versions to $5\le q\le15$. The declarations `WoW389.upper_of_middle` and `WoW389.original_of_middle` assume the remaining cases. The implication is conditional.

The [replay](checks/Replay4.py) covers 226 modules and 276 axiom checks. The `--only-four` option selects 141 modules and 169 checks up to `Fourth389`. Run one replay at a time. The two largest endpoint tests can each use more than 5 GB. [Rebuild4.py](checks/four/Rebuild4.py) regenerates 44 data modules in a temporary directory and compares them with the published sources. The generators require Python 3.11 or later. [Examples4.py](checks/four/Examples4.py) checks the six rows in D.2 and the incidence count in D.1.

## A Lean proof for every first quartile degree at least 16

[Theorem 26 in Appendix C](Grid16.tex) proves $10^6\gamma_2\le15998486m$ for any finite simple graph of minimum degree at least three and $n\le56m$. It covers the entire case $q=16$ by the [reduction to $a=0$](lean/Exact389.lean). The declarations `WoW389.Lottery.fiftySix`, `WoW389.sixteen` and `WoW389.large16` are in [Sixteen389.lean](lean/Sixteen389.lean).

[Finite priorities](lean/Depth389.lean) give the same [tree charges](lean/Tree389.lean) as in Section 14. The [rounding](lean/Birk389.lean) uses two slots per vertex. Every edge has the same [coupling law](lean/PairLaw389.lean). The [integer recurrence](lean/DP389.lean) and its [proof](lean/WitnessDP389.lean) check 728 initial profiles with 7,479 states. The [optional generator](checks/trees/Rebuild16.py) uses Python 3.11 or later. Its outputs are checked in Lean, with no correctness assumption on Python. The [clean replay](checks/Replay16.py) includes the independent [degree thresholds](lean/Iid389.lean), Appendix B and the [remaining cases](lean/Reduced389.lean), for a total of 149 modules and 175 axiom checks. Appendix D handles $q=4$ separately.

### The case $q\ge17$

[Theorem 25 in Appendix B](Grid17.tex) treats any nonempty finite simple graph with $\delta\ge3$ and $n\le60m$, even if disconnected. It gives $100000\gamma_2<1699782m$. A counterexample at $q=17$ must have $a=0$ by the [fixed-sample bound](lean/LastFixed389.lean), and the degree count gives $n\le60m$. The [formal theorem](lean/Seventeen389.lean) then rules out every multiplicity. This proves the quartile assertion in Lean without requiring the stronger coefficients from the paper argument.

Use 700 labels, 57 thresholds and one exceptional neighbour per vertex. [Integer powers](lean/Tangent389.lean) allow the estimates to be combined by degree. [Steps389.lean](lean/Steps389.lean) contains the witnesses and [Window389.lean](lean/Window389.lean) joins the comparisons. All calculations needed for the theorem are checked by the kernel. The [optional generator](checks/Rebuild17.py) reproduces all 57 tables. The [clean replay](checks/Replay17.py) checks the 67 modules in this proof and 75 axiom reports, all within the standard axiom set.

## Why the deletion rule matters

An initial independent sample leaves some vertices with only one selected neighbour. We group their possible repairs into a hypergraph. A transversal can meet several demands with one addition. When processing the original sample in reverse label order, a deletion may create a compulsory repair at one designated neighbour. The score already pays for that repair. Lemma 4 gives a correlation bound even though the score is not monotone. Section 5 converts a choice of one exception into an estimate that can be summed by degree.

## Verification

Use Python 3.10 or later with assertions enabled. For Lean use the repository's pinned toolchain and Mathlib cache. Run from the repository root.

~~~sh
python paper/quartile-domination/checks/bound.py
python -B paper/quartile-domination/checks/cuts/replay.py
python -B paper/quartile-domination/checks/trees/Verify16.py
python -B paper/quartile-domination/checks/trees/VerifyPairs16.py
python -B paper/quartile-domination/checks/trees/Neighbourhoods.py
python -B paper/quartile-domination/checks/trees/Verify15.py
python -B paper/quartile-domination/checks/trees/VerifyGirth15.py
python -B paper/quartile-domination/checks/trees/ShortAudit.py
python -B paper/quartile-domination/checks/trees/VerifySecondary4.py
python -B paper/quartile-domination/checks/trees/VerifyRows4.py
python -B paper/quartile-domination/checks/trees/CycleAudit.py
python -B paper/quartile-domination/checks/trees/VerifyAnchor4.py
python -B paper/quartile-domination/checks/trees/AnchorAudit.py
python -B paper/quartile-domination/checks/trees/Unmatched.py
python -B paper/quartile-domination/checks/trees/VerifyTriangle15.py
python -B paper/quartile-domination/checks/trees/TriangleAudit.py
python -B paper/quartile-domination/checks/trees/TrianglePrices.py
python -B paper/quartile-domination/checks/trees/VerifySparse15.py
python -B paper/quartile-domination/checks/trees/SparseAudit.py
python -B paper/quartile-domination/checks/trees/VerifyFewRoots.py
python -B paper/quartile-domination/checks/trees/FewTable.py
python -B paper/quartile-domination/checks/trees/VerifyThreeRoots.py
python -B paper/quartile-domination/checks/Rebuild17.py
python -B paper/quartile-domination/checks/trees/Rebuild16.py
python -B paper/quartile-domination/checks/four/Rebuild4.py
python -B paper/quartile-domination/checks/four/Audit4.py
python -B paper/quartile-domination/checks/four/Examples4.py
python -B paper/quartile-domination/checks/RebuildQuotas.py
python -B paper/quartile-domination/checks/QuotaAudit.py
lake env python -B paper/quartile-domination/checks/ReplayRange.py --replay
lake build QuartileDomination
lake env lean paper/quartile-domination/checks/Check.lean
~~~

- [Perfect matching](checks/trees/VerifyAnchor4.py) checks 371 row patterns and 14,911 edge configurations against [the price table](checks/trees/Anchor4.json). [Independent replay](checks/trees/AnchorAudit.py) expands 15,461 typed row patterns. [Unmatched vertices](checks/trees/Unmatched.py) adds 13,357 mixed edge configurations and the two order restrictions. The arguments of Sections 28–31 use paper proofs and exact arithmetic.
- [Four-cycle prices](checks/trees/TrianglePrices.py) and [bivariate products](checks/trees/TriangleAudit.py) test 7,808 active rows, 578 covariance inequalities and 88,046 other rows. [Overlap costs](checks/trees/SparseAudit.py) use 1,026 active configurations, 19,828 marked cases and 691,186 ordinary cases. [Low-degree reduction](checks/trees/FewTable.py) and [root sampling](checks/trees/VerifyFewRoots.py) test the final table with [81 profiles](checks/trees/FewRoots.json). [Three-root sampling](checks/trees/VerifyThreeRoots.py) adds [527 profiles](checks/trees/ThreeRoots.json). Theorems 21–23 and Corollary 24 combine paper proofs with exact arithmetic.
- [Large389](lean/Large389.lean) proves the conjectured inequality for $q\ge18$ using a different estimate. It uses 50 labels, with the final bound split at $n=62m$ and $n=63m$. [Exact389](lean/Exact389.lean) proves the case $q=17,m=2$ and constraints on possible counterexamples at $q=15,16,17$. These include $a=0$ at $q=16,17$. Neither argument takes a numerical table from Python as a premise.
- [Small389](lean/Small389.lean) proves the $q\le3$ case. [Tight389](lean/Tight389.lean) proves the equality restrictions for $q=4,m\ge3$ and the strict crossing-degree bound in the equality case. These files and their three dependencies audit nine declarations.
- [Second matching](checks/trees/VerifySecondary4.py), [local conditions](checks/trees/VerifyRows4.py) and [direct binary averages](checks/trees/CycleAudit.py) use [new tree weights](checks/trees/Weights4.txt) to verify the estimates in Sections 25–27. Matching and sampling arguments are on paper.
- [Conditional sampling](checks/trees/VerifyGirth15.py) and [the independent calculation](checks/trees/ShortAudit.py) check 985 active and 89,445 other configurations. The latter keeps a separate cost allowance at each degree. The graph and independence arguments are on paper.
- [Match389](lean/Match389.lean) checks the cover, matching and perfect matching results in four declarations. [Marked rows](checks/cuts/VerifyMarked4.py) checks 2307 local inequalities for each of two tables. Their counting argument is on paper.
- [Extend389](lean/Extend389.lean) checks Lemma 8, its obstruction and the $3n/8$ bound in three further declarations.
- [The tree verifier](checks/trees/Verify16.py) checks 1,885 local profiles, the [integral weights](checks/trees/Weights16.txt), all fixed sample sizes used in the proof and the [nine two-root certificates](checks/trees/Root16.json). Tree replacements, probabilistic inequalities and the reduction to local profiles have paper proofs.
- [The dependent-sample verifier](checks/trees/VerifyPairs16.py) checks the two cost rows, rounding gains and final coefficient. [Independent subset expansion](checks/trees/Neighbourhoods.py) checks both probability polynomials on 1,447 marked graphs. Sections 16–19 give a sharper coefficient than Appendix C by paper proof and exact arithmetic. Appendix C proves Theorem 10 and Corollary 11 in Lean. Appendix E improves both coefficients.
- [Low-degree costs](checks/trees/Verify15.py) checks the affine inequalities for Corollary 12 and a separate single-root calculation at order 108.
- [The cut verifier](checks/cuts/replay.py) checks the $m=2,3,4,5$ profiles, grouped samples and 2611 rational price inequalities without a solver. Run all stages in order. The exchange lemma, reassignment and probability estimates have paper proofs. The entire theorem is not formalized.
- [bound.py](checks/bound.py) checks 211 grid points and 83,767 degree cases, including the separate test at the endpoint of the grid. It uses integers and fractions for every acceptance test. A floating logarithm proposes an integer which must pass an independent integer inequality. No parameter table or solver is required.
- [QuartileDomination.lean](lean/QuartileDomination.lean) proves finite weighted covariance, the layer and centre averaging inequalities, the exponential estimate and the integer implication for the quartile bound.
- [Check.lean](checks/Check.lean) combines the averaging inequalities and derives the quartile conclusion given the decimal estimate and the degree counts. It reports the axiom dependencies of seven declarations.
- The graph construction, deletion invariant, probabilistic inputs, transversal lemma and tail estimate have paper proofs. The linear bound for graphs has no complete Lean formalization.

OpenAI Codex assisted with the mathematics, writing and verification. This manuscript has not been peer reviewed.
