# Prime determinants for almost all traceless integer matrices

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Pointwise results](Pointwise.tex) · [中文说明](README.zh.md) · [Versions](../../VERSIONS.md#prime-determinants)

For a traceless integer matrix $M$ of order two, ask for $M=X+Y$ with $X,Y$ traceless integral and both determinants positive primes. Right multiplication by a quarter-turn gives an equivalent problem for symmetric matrices.

## Counting the possible exceptions

If every entry of $M$ has absolute value at most $H$, the number of possible exceptions is $O_A(H^3/(\log H)^A)$ for every fixed $A>0$. Outside this set one can prescribe **any** prime $P\le(\log H)^2$ as $\det X$ subject to two necessary conditions for $\det Y>P$.

- Some entry of $M$ is nonzero modulo $P$.
- If $M$ is the identity modulo two, then $P=2$.

For each such $P$ we obtain $\gg_A\sqrt H/(\log H)^2$ distinct larger primes $\det Y$. The proof averages along a parabola, controls major arcs through the Barban–Davenport–Halberstam estimate and shows that a truncated singular series is usually positive.

## Individual matrices

Seven of the eight parity classes admit prime decompositions pointwise. For nonzero $M$ with $-\det M$ a square, including zero, any allowed $P$ without a size limit gives infinitely many choices of the other prime. For every nonzero $M$ with an allowed $P$, a weaker pointwise conclusion gives a second determinant which is prime or a product of two distinct primes, with all factors exceeding any prescribed bound.

The prime conclusion for every target remains open in the identity class with $-\det M$ nonsquare. The exceptional-set argument gives no test for excluding a particular target from the exceptions.

## Publication and verification

First draft and first public preprint on 27 December 2026. This version is a paper proof and has not been peer reviewed. See the [references](PointwiseRefs.tex) for the pointwise inputs. Run `tectonic paper.tex` from this directory to rebuild the PDF. OpenAI Codex assisted with research, verification and writing.
