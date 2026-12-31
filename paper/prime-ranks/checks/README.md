# Finite proofs and consistency checks

From the repository root, use Python 3.10 or later with the standard library. Only the last command needs Lean, using the pinned toolchain and Mathlib from this repository.

~~~sh
python -B paper/prime-ranks/checks/Examples.py
python -B paper/prime-ranks/checks/Replay.py
lake env python -B paper/prime-ranks/checks/Replay.py --replay --kernel
~~~

The first command checks 154,614 cases, including exact rational calculations of the sieve square, all graphs on five vertices with all choices of marked vertices, several families of finite block inequalities and a direct test on small even targets. The count includes different tests on the same example. It gives consistency checks only.

The second command inspects the source imports and counts the reports. The last command recompiles twenty modules in a temporary directory, checks the 84 axiom reports and replays each module in the kernel. It expects the Lean 4.36.0 release at commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. The only permitted dependencies in those reports are propext, Classical.choice and Quot.sound.

* [Matching counts](RbMoment.lean) and [covers](RbPacking.lean) work with finite graphs and upper bounds for simultaneous hits.
* [Ranks](RbPrime.lean), [transfer](RbTarget.lean), [isolation](RbIsolated.lean) and [the combined inequality](RbCombined.lean) give the finite consequences of such covers. The last theorem uses r+1 for the moment order in Section 9.
* [Sieve weights](RsPair.lean), [truncation](RsLevel.lean) and [a product upper bound](RsHalf.lean) implement Section 5 over rational numbers. The budget is a hypothesis about rational costs, with no floating point input.

The asymptotic estimates, including the arithmetic averages over matchings and the short-window estimate used in Section 8, are outside these proofs. See [Section 12](../paper.pdf#page=19) for the exact scope.
