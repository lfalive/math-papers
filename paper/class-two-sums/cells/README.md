# Lean supplement for the two signed weights

[Integer enclosures](../CellBounds.py) · [Replay script](Replay.py)

Run `lake env python -B paper/class-two-sums/cells/Replay.py --replay` from the repository root with the pinned Lean and Mathlib dependencies. The script builds eight modules in a fresh temporary directory and checks 79 axiom reports. Omitting `--replay` only inspects the sources and prepares the table module. Run `python -B paper/class-two-sums/CellBounds.py` separately for the integer enclosures.

## What the proofs establish

* [BinWeights](BinWeights.lean) counts marked submultisets by products of binomial coefficients. In a word with an even number of nonprincipal labels, the good shapes are one principal digit or two nonprincipal digits. When the bin upper ends sum to more than the table limit, the weight of a good word is at most one. Subtracting its positive part on bad words therefore gives a lower bound for the number of good words in any finite family.
* The replay script reads both tables directly from `CellBounds.py`, after checking a digest of the source with normalized line endings. It generates `OddTables.lean` in memory. Lean checks the lengths 610 and 850 and the support and sign conditions by kernel reduction. [CellMargins](CellMargins.lean) proves the final numerical subtractions and the conditional counting inequalities, taking the forward and reverse bounds as hypotheses.
* [CellPolynomial](CellPolynomial.lean) proves the degree-seven approximation formula, bounds for the reciprocal on the unit interval, the derivative formulas and the finite Taylor identity. [TruncatedPowers](TruncatedPowers.lean) proves a convolution identity by integration by parts, splitting at the knot for the discontinuous degree-zero term.
* [CubeExpansion](CubeExpansion.lean) applies that identity repeatedly, leaving the signed endpoint terms uncollected. [CubeSection](CubeSection.lean) identifies their sum with the iterated cumulative integral. For at least two bins its derivative exists at every point and equals the section integral in the first coordinates, with the last coordinate determined by their sum.
* [CubeBounds](CubeBounds.lean) proves both bounds for the true reciprocal product on a strip and an upper bound on a section, expressed in terms of the polynomial expansion. The main statements are `OddCells.strip_bounds` and `OddCells.slice_upper`. The cumulative convention uses a strict inequality, and the last coordinate of a section lies in $(0,1]$. These choices have no effect on the positive-dimensional integrals in the paper.

The large integer loops for grouping coefficients, tabulating sieve functions, enclosing strip and section costs, and enumerating bad patterns run in Python. The Lean proofs do not certify those loops. The prime ideal distribution estimates, the sieves and the exceptional-set argument are analytic proofs in the paper. The pointwise distribution hypothesis at level $2/3$ remains open.
