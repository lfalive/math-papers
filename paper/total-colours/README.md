# Two locally irregular total colours from a cut of the same-parity edges

lfalive · 26 December 2026 · Preprint · [Versions](../../VERSIONS.md#total-colours) · [中文](README.zh.md)

[Manuscript](paper.pdf) · [Main source and cut](paper.tex) · [Score comparisons](Scores.tex) · [Assembly and formal scope](Verification.tex) · [Reserved edges](Tilt.tex) · [Lean sources](lean) · [Verification](verify.py)

For a finite simple graph $G$, let $H$ retain the edges whose endpoints have degrees of the same parity in $G$. **[Theorem 7](Peeling.tex)** proves that $\Delta(H)\le4$ suffices for a locally irregular total colouring with at most two colours. There is no bound on the degrees in $G$. When both ends of an internal edge need the same unique available position, reserve it immediately. Trees of previous reservations allow simultaneous changes of the cut, after which Hall's theorem settles the remaining edges.

Theorem 1 gives a locally irregular total colouring with at most two colours if $\Delta(H)\le4$ and no vertex of degree four in $H$ has more than one neighbour of degree four in $H$. Each edge must distinguish its two ends by the score in its own colour, counting the vertex along with incident edges. The theorem includes $\Delta(H)\le3$ and examples of arbitrarily large minimum degree in $G$.

Theorem 2 gives a cut criterion. For isolated edges left inside the cut parts, a system of signed linear forms on Boolean variables avoids one prescribed value per row. At a vertex incident with several internal edges, unused crossing edges preserve its score while later vertices are processed. The criterion gives the degree condition via a maximum cut chosen with a secondary objective.

**Theorem 5** strengthens Theorem 1. Under $\Delta(H)\le4$ it suffices that the vertices of degree four in $H$ induce a triangle-free graph. Among maximum cuts of $H$, minimize the total weight on one side with weight two for degree four and one for smaller degrees. Hall's theorem then assigns a distinct crossing edge to each internal edge on this side. A vertex colour on the other side absorbs changes on its reserved edge. This applies, for example, to $G=K_{4,4}$, which fails the hypothesis of Theorem 1.

**[Theorem 6](Fans.tex)** allows triangles of degree-four vertices. Let $J$ be induced in $H$ by vertices of $H$-degree at least three, using the degrees in $H$ just once. It suffices that $\Delta(H)\le4$ and each component of $J$ contain at most 19 vertices of $H$-degree four.

More generally, in a triangle $uvw$ of vertices of $H$-degree four, suppose the two other neighbours of $u$ are adjacent and both have $H$-degree four, and likewise for $v$. The two pairs may overlap. In each component of $J$ it suffices to exclude four pairwise disjoint sets $N_H(u)\cup N_H(v)$ of this kind. The proof allocates crossing edges component by component and changes a nonempty subset of three targets in a triangle to the middle value.

The [paper of Flaszczyńska et al.](https://arxiv.org/abs/2603.13178v1) proves the conjecture on cacti, subcubic graphs and split graphs. The example on page 1 lies outside these three classes. The general case $\Delta(H)\ge5$ remains open here.

## Lean proof of Theorem 7

[FourColors.lean](lean/FourColors.lean) proves `ClackyTLIR.Split.parityFourColors` for every finite simple graph satisfying the degree condition on $H$. The output consists of two functions on vertices and unordered pairs with values in `Fin 2`. The conclusion checks every edge in the original graph. The corollary `degreeFourColors` only asks for $\Delta(G)\le4$.

[Section 12](Verification.tex) explains the formal induction. At each stage count the neighbours made invisible by past decisions and add one unit per occupied position in the test set. The [invariant](lean/Load.lean) tests sets of cost at most four. [Undoing one forced choice](lean/Retro.lean) uses a fourth candidate beyond the three that can be blocked. This proves [the induction step](lean/Advance.lean). A [Hall matching](lean/Assign.lean) and [reverse insertion](lean/Restore.lean) complete the reservations. The proof in Sections 9–11 uses trees instead.

The package also proves [Theorem 1](lean/FourMatchingColors.lean), [Theorems 5 and 6](lean/Fans.lean), [signed avoidance](lean/AvoidRows.lean) and two [related](lean/CenterGraph.lean) [cut criteria](lean/ParityMatchingSum.lean). The combined relaxation in Theorem 2 has a paper proof.

## Which prescribed scores are possible?

[Theorem 8](FixedTotals.tex) applies to every finite simple graph. Prescribe both scores at each vertex, check their total, rule out ties in both colours on one edge and subtract the incidences forced by ties in one colour. Let $R,B$ be the nonnegative red and blue quotas left and $J$ the free edges. For each set $S$ count the neighbours in $S$ of every outside vertex, using just $J$. The sum of the positive excesses over their red quotas must be at most the total blue quota in $S$. This single-set condition is also sufficient. A separate equivalent test uses continuous edge weights with intervals of width at most one.

The cut test is an application of classical degree-constrained subgraph theory. The paper includes a direct proof by matching and rounding directed cycles. The diagonal cells let us change vertex colours on odd cycles. Finding scores for all graphs remains open here.

[Theorem 9](paper.pdf#page=16) considers the join of $t$ disjoint triangles with $3t-1$ independent vertices for $t\ge2$. Require the three red scores on each triangle to be consecutive, allowing a separate starting point and order for every triangle. Then the least possible maximum red score on the independent side is **two**. The proof supplies a colouring attaining two, and excludes a family of choices based on shifted layers of independent sets.

The [new proofs](scores/lean) include [the residual tests](scores/lean/Residual.lean), [elimination of the second set](scores/lean/OneCut.lean), [real weights](scores/lean/Intervals.lean) and [both halves of the exact threshold](scores/lean/JoinSharp.lean). The public version uses `ScoreAssign.lean` for the matching step to keep it separate from `lean/Assign.lean` in the earlier development. The [second replay](scores/checks/Replay.py) covers 22 modules and 33 axiom reports.

## Reproduction

[Archive of proofs and diagnostics](checks/DegreeFour.zip) · [Check script](verify.py) · [Citation](CITATION.cff)

Lean 4.36.0 checked 55 modules and 120 axiom reports in a clean directory. All reports use at most `propext`, `Classical.choice` and `Quot.sound`. The first command checks the archive and compares the released sources. The second recompiles in a new directory with the repository's [pinned dependencies](../../README.md#checks). Run these commands at the repository root.

```sh
python -B paper/total-colours/verify.py
lake env python -B paper/total-colours/verify.py --replay
python -B paper/total-colours/scores/checks/Replay.py
lake env python -B paper/total-colours/scores/checks/Replay.py --replay
cd paper/total-colours
tectonic paper.tex
```

First draft, first public preprint and score revision on 26 December 2026. OpenAI Codex assisted with the mathematics, writing and verification. This preprint has not undergone peer review.
