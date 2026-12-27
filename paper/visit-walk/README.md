# Withdrawal of *Return times for a walk with jumps given by visit counts*

[中文说明](README.zh.md) · [Version history](../../VERSIONS.md#visit-walk)

**First public preprint and withdrawal, 27 December 2026.** I withdrew this preprint from the research catalogue after finding earlier public work covering the results on [OEIS A399658](https://oeis.org/A399658). The original comparison with the OEIS entry missed those sources.

Michael Archuleta [credits Alper Ferudun](https://github.com/londonrancher/oeis-lean-proofs/blob/1e9f15ff43f6b75f3cfcdc7d8603e12a8a60f031/README.md#L30-L50) with the layer process and the zero-bit argument. The following identifications use Archuleta’s public Lean sources. I could not inspect Ferudun’s separate proofs file.

* Put $i=n-m$ and $R=n+1-x$. Then $R-i\equiv-(x+m)\pmod{2m+1}$. The top seed $x=0$ corresponds to $n+1$, in the doubling orbit of $1$. In [Upper.lean](https://github.com/londonrancher/oeis-lean-proofs/blob/1e9f15ff43f6b75f3cfcdc7d8603e12a8a60f031/OeisProofs/A399658/Upper.lean), `Bad` restricts to the next interval and takes the doubling closure. This gives the least admissible cover at each layer. The minimum in the withdrawn preprint therefore follows from `return_time_exact` in [Exact.lean](https://github.com/londonrancher/oeis-lean-proofs/blob/1e9f15ff43f6b75f3cfcdc7d8603e12a8a60f031/OeisProofs/A399658/Exact.lean).
* [Zeros.lean](https://github.com/londonrancher/oeis-lean-proofs/blob/1e9f15ff43f6b75f3cfcdc7d8603e12a8a60f031/OeisProofs/A399658/Zeros.lean) gives the binary deficit estimate and a stronger logarithmic bound. [Case 04](https://github.com/sunrulin123/lean-open-problem-results/blob/fe7b4421ec95b1bfdab26caf3f65c56c7cb53610/cases/04/README.md) improves the zero-bit estimate further.

These comparisons concern the statements and constructions. I have not rebuilt those projects. The conjectured bound $a(n)\ge n^2-5n$ remains open in these works.

[Archived PDF](https://github.com/lfalive/math-papers/blob/5d12a1a3cbd19af32d159e5515916a6056645a6c/paper/visit-walk/paper.pdf) · [Original sources and checks](https://github.com/lfalive/math-papers/tree/5d12a1a3cbd19af32d159e5515916a6056645a6c/paper/visit-walk)
