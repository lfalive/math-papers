# Sharp power bounds for cube tours in dimensions at least 13

lfalive · 26 December 2026 · First public preprint · [Versions](../../VERSIONS.md#cube-tours) · [Citation](CITATION.cff) · [中文](README.zh.md)

[Manuscript](paper.pdf) · [Main source](paper.tex) · [Grid packing](Grid.tex) · [Multiaffine bound](Multiaffine.tex) · [Path costs](Estimates.tex) · [Local paths](Corners.tex) · [Tour](Finish.tex) · [Dimension 13](Layers.tex) · [Verification](Verification.tex) · [Arithmetic](verify.py) · [Independent calculation](audit.py)

For each integer $d\ge13$, a finite set of real points in the unit cube admits a cyclic ordering with $\sum_i\|x_i-x_{i+1}\|_2^d\le2d^{d/2}$. Each point is visited once. A pair of opposite corners attains equality.

This preprint uses the path-family approach of [Gordeev](https://arxiv.org/abs/2603.22010v1), who proved the normalized upper bound $2+o(1)$ as $d$ tends to infinity. Traverse the components of a forest in order, jumping to a nearest available endpoint. In dimensions 14 through 27, all edges apart from the longest jump and the closing edge cost at most $1.40$ in total after dividing lengths by $\sqrt d$. A two-edge exchange replaces an expensive edge by two edges of total cost at most $0.30$ in dimensions 14 through 27. If no such exchange exists, all but at most two points lie in two small regions. We can then construct a tour directly from paths with prescribed endpoints. From dimension 28 onward the corresponding allowances are $0.54$ and $0.40$. For the original question and the dimension-three obstruction, see [Bollobás and Meir](https://doi.org/10.1016/0167-6377%2892%2990057-A) and [Balogh, Clemen and Dumitrescu](https://doi.org/10.1007/s00453-024-01257-w).

For the packing bound in dimensions 13 and 14 we adapt Delsarte's positivity argument to real points of the cube. A symmetric multiaffine polynomial attains its maximum outside a ball about the origin at a point whose coordinates strictly between zero and one are all equal. This reduces each continuous test to integer comparisons.

**In dimension 13**, the sets of sources above a threshold grow as that threshold decreases. For each ordered pair we use the polynomial at the first threshold at which both points occur. The [nested-set inequality](Layers.tex) bounds the normalized path cost after omitting one longest jump by $1.483$. Each of the two marked edges has allowance $0.25$. For a failed exchange we sharpen the enclosing radius and choose between visiting the two exceptional points together and visiting them on separate connections.

The numerical comparisons use exact integer arithmetic and fractions. From this directory, with Python 3.10 or later and Tectonic, run

```powershell
python -B verify.py
python -B audit.py
tectonic paper.tex
```

[Cube14.py](Cube14.py) verifies [587 integer polynomials](polynomials.txt) in 35,895 tests using the signs of quadratic radicals. [Layers.py](Layers.py) checks [134 simultaneous polynomials](layers.txt) by 7,272 tests. The second calculation encloses the radicals in rational intervals and recomputes each sum in the Bernstein basis. Only the standard library is needed for verification. The optional searches for [dimension 13](LayerSearch.py) and [dimension 14](Search.py) need NumPy and SciPy. They write separate files `candidate-layers.txt` and `candidate-polynomials.txt`. The proof uses no floating-point solver output without checking it.

The [separate Lean proof](lean/sources.zip) establishes the asserted upper bound from dimension 28, using a different cutoff, a discrete corner cover and certified packing sums. The [independent replay](lean/checks.zip) records 577 successful compilations, 807 axiom reports and 777 warnings. The [checker](lean/check.py) verifies the source and log archives. The fifteen additional dimensions rely on the written proof. A direct calculation checks all 94,799 packing bounds and their weighted totals. The argument leaves the general case in dimensions 4 through 12 unresolved.

The [final Lean declarations](lean/ExplicitExactAllAdaptive28.lean) include the real-power formulation. Run the commands below from the repository root. The first checks the saved reports without Lean. The second compiles all 577 modules sequentially with the pinned Lean and Mathlib dependencies in a new temporary directory. The 27 files under `TLIR` are dependencies for the path and exchange arguments. All 577 belong to the transitive import closure.

~~~sh
python -B paper/cube-tours/lean/check.py
lake env python -B paper/cube-tours/lean/check.py --replay
~~~

The first local draft of 26 December 2026 covered dimensions 24 and above. The first revision on the same date adds dimensions 20 through 23. The second revision adds dimensions 18 and 19. The third revision adds dimension 17 with the weighted grid argument. The fourth revision adds dimension 16. The fifth adds dimensions 14 and 15. The sixth adds dimension 13. The present version is the first public preprint. Its date is also 26 December 2026. OpenAI Codex assisted with the mathematics, writing and verification. The manuscript has not undergone peer review.
