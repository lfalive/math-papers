# Return times for a walk with jumps given by visit counts

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/) · [中文说明](README.zh.md) · [Versions](../../VERSIONS.md#visit-walk)

## A quadratic asymptotic

Start at zero. On the $j$th visit to $x$, jump $j$ places left if $x>0$ and right otherwise. A return requires a landing on zero. Let $a(n)$ be the step of the $n$th return, with $a(0)=0$. In [OEIS A399658](https://oeis.org/A399658), Alper Ferudun [records](https://github.com/oeis/oeisdata/blob/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A399/A399658.seq) a lower bound $n+\lfloor(n+1)^2/4\rfloor$, an upper bound at most $n(n+1)$ and the conjecture $a(n)\ge n^2-5n$.

The comparison above uses the formulas in the linked entry. We could not inspect Ferudun’s separate [proofs file](https://oeis.org/A399658/a399658.txt), so we make no claim of novelty for the layer description or the computation method.

For $n\ge1$, let $z(j)$ be the number of zeros in the usual binary expansion of $j$, with $z(0)=0$. We prove

$$
0\le n(n+1)-a(n)\le \sum_{j=0}^{2n-1}z(j)\le n\lceil\log_2 n\rceil.
$$

Thus $a(n)/n^2\to1$. The conjecture remains open. We give an equivalent finite extremal problem. In layer $m$, doubling modulo $2m+1$ permutes the sites $1-m,\ldots,m$ after translation by $m$. The deficit $n(n+1)-a(n)$ is the largest total size of nested invariant sets, one per layer, with zero excluded at the top. The conjecture would bound every such total by $6n$.

## Verification

The [walk](lean/LayerWalk.lean), [minimum cover](lean/LayerCover.lean), [binary digit bound](lean/BinaryVisit.lean), [limit](lean/LimitVisit.lean) and [maximum deficit](lean/GapVisit.lean) have Lean proofs. [LayerGrowth](lean/LayerGrowth.lean) gives a separate sufficient condition for a layer to be full. The iteration and indexing follow [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/OEIS/399658.lean). See the [Apache 2.0 license](lean/LICENSE) and attribution in LayerWalk.

[Walk.py](checks/Walk.py) computes one return by downward closure. Its running time and the example at $n=8$ are paper arguments. Without an argument it compares against the first 256 direct returns and checks the example at 16384 from OEIS. These checks are independent of the proof.

Run from the repository root with the [pinned dependencies](../../README.md#checks) and Python 3.10 or later. The Lean replay checks six modules and 17 axiom reports. Omitting `--replay` counts the sources and reports only.

```
lake env python -B paper/visit-walk/checks/Replay.py --replay
python -B paper/visit-walk/checks/Walk.py
python -B paper/visit-walk/checks/Walk.py 16384
cd paper/visit-walk
tectonic paper.tex
```

First draft and first public preprint on 27 December 2026 (UTC+08). OpenAI Codex assisted with the mathematics, writing and verification. This work has not undergone peer review.
