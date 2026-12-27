# Periodic orbits and optimal reach in the high-altitude game for Recamán’s sequence

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/) · [中文说明](README.zh.md) · [Versions](../../VERSIONS.md#recaman-sky)

## What positive speed would imply

In [Clément Chardine’s game](https://arxiv.org/pdf/2612.03291v1#page=4), an integer walk starts at height at most zero and takes unit steps. A step from height at least two goes up exactly when some earlier height was one lower and the average height from that time through the present equals that earlier height. Below two the walk can choose either direction. Write $R(n)$ for the largest height reachable by time $n$.

We prove that $\rho=\lim R(n)/n$ is positive if and only if a two-sided walk exists with the rule enforced at **all** heights and with $u_{t+p}=u_t+h$ for positive integers $p,h$. If so, one can choose such a walk with

$$
R(n+p)=R(n)+h\quad\text{for all sufficiently large }n,\qquad \rho=h/p.
$$

[Theorem 6.2](https://arxiv.org/pdf/2612.03291v1#page=8) of Chardine characterizes positive speed by a stationary law of positive drift. Our result reduces [Problem 9.3](https://arxiv.org/pdf/2612.03291v1#page=11) to the periodic case and gives the exact eventual recurrence. The argument extracts two last visits with matching recent histories in a finite optimal play. Every positive-gain cycle must also have a drop of at least three.

**The sign of the rate remains open.** If no such cycle exists, the original Recamán sequence satisfies $a_n=o(n^2)$ and the proportion of subtractions tends to $1/2$, by the transfer in Chardine’s Sections 2–4. A cycle would not by itself refute those limits.

## Related upper bound

**Bibliographic note, 27 December 2026.** [Theorem 2 of Sarvesh Kapre’s preprint](https://sarveshkapre.com/papers/recaman-nineteen/recaman-nineteen.pdf#page=2) gives $19R(n)\le n+194$, hence $\rho\le1/19$. Combined with the periodicity theorem here, this would require $p\ge19h$ in the positive-speed case. I checked the theorem statement without replaying its finite certificate.

## Verification

- [SkyCount](lean/SkyCount.lean) and [SkyGuard](lean/SkyGuard.lean) prove the repeated histories and the two-sided extension. [SkyRate](lean/SkyRate.lean) proves eventual affine periodicity and [SkyLimits](lean/SkyLimits.lean) proves the dichotomy and both conditional limits. [SkyArithmetic](lean/SkyArithmetic.lean) and [SkyTransfer](lean/SkyTransfer.lean) give a direct formalization of the transfer from the recurrence.
- [SkyCertificate](lean/SkyCertificate.lean) gives a finite test for each period. [SkyLast](lean/SkyLast.lean) proves the last-visit obstruction for two-sided walks having a last visit at every integer height and the required drawdown on cycles. The one-sided variant, the stationary interpretation and the approximation algorithm are paper arguments.
- [Intervals.py](checks/Intervals.py) enumerates short plays and period words. At 14 it gives $R(13)=3$, $R(14)=4$ and the rate interval $[0,3/13]$. These values illustrate the algorithm. Chardine’s Theorem 5.2 already gives the better upper bound $1/7$. The algorithm can approximate the rate within any positive tolerance. It does not decide whether it vanishes.

Use Python 3.10 or later and the [pinned dependencies](../../README.md#checks) from the repository root. The replay recompiles 11 modules in a temporary directory and checks 39 axiom reports. Without the replay flag it counts sources and reports only.

~~~
lake env python -B paper/recaman-sky/checks/Replay.py --replay
python -B paper/recaman-sky/checks/Intervals.py 14
cd paper/recaman-sky
tectonic paper.tex
~~~

First draft and first public preprint on 27 December 2026 (UTC+08). OpenAI Codex assisted with the mathematics, writing and verification. This work has not undergone peer review.
