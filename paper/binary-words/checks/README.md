# Verification

Use Python 3.10 or newer with assertions enabled. The scripts use only its standard library. From the repository root, run

~~~sh
python -B paper/binary-words/checks/Examples.py
python -B paper/binary-words/checks/witness.py --through 27 --choose
python -B paper/binary-words/checks/Replay.py
lake env python -B paper/binary-words/checks/Replay.py --replay --kernel
~~~

The last line needs the [pinned Lean and Mathlib environment](../../../lakefile.toml) and enough memory to elaborate the large integer masks. The replay script runs one module at a time. It compiles a fresh copy with warnings treated as errors, checks the axiom reports and replays each module from its imports. The 27 modules contain 351 reports. Permitted axioms are propositional extensionality, classical choice and quotient soundness. The shorter invocation checks only the import closure and report count.

## What the proofs cover

- [WdWalk](WdWalk.lean) and [WdWord](WdWord.lean) construct a string containing every binary word. [WdResidue](WdResidue.lean), [WdPair](WdPair.lean), [WdSplit](WdSplit.lean) and [WdBatch](WdBatch.lean) prove the block arithmetic and reductions in Section 8. Arithmetic supply is a hypothesis in the reductions.
- [WdTransfer](WdTransfer.lean) proves the finite estimate (2) for nonnegative weights, allowing an additional event.
- [WdCell](WdCell.lean) and [WdMany](WdMany.lean) place many pairs of strings. [WdGear](WdGear.lean), [WdMerge](WdMerge.lean), [WdShort](WdShort.lean), [WdAdjust](WdAdjust.lean), [WdCount](WdCount.lean) and [WdString](WdString.lean) give the elementary lower bound of Section 14. [WdPower](WdPower.lean) combines the geometry and the count. It proves the total length divided by the square root of the interval count is at least $X^{.974}$ when $k\ge2^{166}$. The sieve on this union is a paper argument.
- [WdBase](WdBase.lean) and the WdRow files give the entire finite result of Section 15, including the primality of both summands and both word tests. [WdSeed](WdSeed.lean) and [WdGroups](WdGroups.lean) generate numerical masks from lists of candidates. The last band uses eight pieces to limit the cost of a single verification. The finite proof checks these lists, with no dependence on how the candidates were found.

## Independent numerical checks

[Examples.py](Examples.py) tests the transfer inequality on small finite laws, counts pairs of overlapping windows, checks the avoidance recursion and the congruences for the character family, and tests the exponent margins and the adjacent-block construction. [witness.py](witness.py) independently sieves the odd numbers and reconstructs the word masks. Without the last option it checks just the supplied lists and coverage. The optional search uses the indicated seed to reproduce the lists. These computations provide checks of finite statements. They do not certify the asymptotics.

The paper supplies the analytic estimates, the arguments on overlap and the probability limits.
