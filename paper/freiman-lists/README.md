# Freiman homomorphisms with prescribed lists

lfalive · [First PDF 2026-12-19](https://github.com/lfalive/math-papers/blob/980792e493855a0d0f5aff0fb2a5b0a3710306f8/paper/freiman-lists/paper.pdf) · [Combined revision 2026-12-20](https://github.com/lfalive/math-papers/blob/bc2045b8911a7d44a4bd115373b2452c06c3df78/paper/freiman-lists/paper.pdf) · [Version history](../../VERSIONS.md#freiman-lists)

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff) · [Earlier editions and numbering](#crosswalk)

One labelling of integers must respect every equality of two pair sums. How many labels can we realize, and must the labels be chosen in advance? The three independent preprints of 19 December now share a projection argument and notation. Their original files and dates are listed [below](#crosswalk).

## Partial and complete coverage

- **Some labels, Sections S1–S4.** In any set of $n$ integers there is a Sidon subset of size at least $(2/(3\sqrt 3)+o(1))\sqrt n$. The key estimate in Lemma S2 counts collisions only inside the selected half of each interval. This doubles the constant of [Bailleul and Riblet, Theorem 2.2](https://arxiv.org/pdf/2605.03181v1#page=3). It also gives, for the first $n$ primes, the constant in [their conditional Theorem 3.3](https://arxiv.org/pdf/2612.29225v1#page=11) without a conjecture on primes.
- **All labels on one list, Sections C1–C7.** Let $F(k)$ be the smallest size guaranteeing a subset that maps bijectively onto the cyclic group of order $k$ while preserving equalities of pair sums. The lower bound is $k(\log k-4\log\log k-O(1))$, and $2k(\log_2 k)^{\log_2 3}$ entries suffice for every $k\ge2$. In particular, $F(31)\le619$ by Theorem C5.
- **All labels on every list, Sections 1–8.** A common map works even when lists overlap and the desired labels have entry-dependent offsets.

### Simultaneous coverage

Let $A_1,\dots,A_k$ be arbitrary sets of integers. For all sufficiently large $k$, if every list has size at least

$$
k\exp\!\left(B\sqrt{\log k}\right)
$$

for an absolute constant $B$, one can assign labels modulo $k$ to a subset of their union so that

- every label occurs in every list
- $x+y=u+v$ among labelled integers implies $f(x)+f(y)=f(u)+f(v)$ modulo $k$.

The lists may overlap arbitrarily. One can even specify an arbitrary offset $b_i(x)$ at each entry and require every value of $f(x)-b_i(x)$ to occur in each list. In particular, choose $x_i\in A_i$ of label $i$ to get distinct representatives for which all equalities of pair sums persist on the indices modulo $k$.

### Free labels

When the labels may be assigned freely, one projection and Hall's theorem give **Sidon representatives from lists of size $12.983 k^2$ for large $k$**. Equal sums of representatives force equality of the two unordered index pairs, including repetitions. For $k\ge26$ and any prime $p$ with $2(p-1)>5k$, a sufficient size is

$$
\left\lceil\frac{26kp}{5}\right\rceil.
$$

For instance, $12{,}735$ choices per list suffice for $k=31$ and $p=79$. The argument penalizes both missing hits and repeated hits on one label. Integrality improves the estimate when a large group of lists could violate Hall's condition. For fixed $h\ge2$, the least guaranteed list size for representatives whose $h$-term sums determine all multisets of indices is $\Theta_h(k^h)$. The lower bound follows by taking all lists equal to an interval.

### The role of Fourier analysis

Several random affine maps to the circle determine the labels. Small rounding errors preserve additive relations. The main estimate controls a high moment of the weighted count for each label. We group integer Fourier matrices by rational rank and count exceptional frequencies by bounding the growth of sums of their coordinates. Each extra coordinate gives a Sidon colour. Translating the label by a fixed shift for each colour preserves equal sums, even if the order of the summands differs across coordinates. The resulting Fourier estimate in Proposition 6 is uniform over all input lists.

<a id="crosswalk"></a>

## Earlier editions and numbering

The combined revision of **20 December 2026** uses the following independent versions of **19 December 2026**. Their original dates apply to the results in those versions. This revision consolidates the proofs, notation, references and verification notes.

| Independent PDF | Earlier location | Combined revision |
| --- | --- | --- |
| [Sidon subsets of arbitrary sets by random affine maps](https://github.com/lfalive/math-papers/blob/d8709e5d10bba61edadebd6b60642535fbdadcab/paper/sidon-subsets/paper.pdf) | Theorem 1, Lemma 2, Corollary 3 | S1, S2, S3 |
| [Freiman maps from subsets of integers onto cyclic groups](https://github.com/lfalive/math-papers/blob/bb29b4734b087d3ce7de4f097b85125ea69e6290/paper/cyclic-representatives/paper.pdf) | Theorem 1, Lemma 2, Theorem 3, Lemma 4, Theorem 5 | C1, C2, C3, C4, C5 |
| [Freiman homomorphisms with prescribed lists](https://github.com/lfalive/math-papers/blob/4d0bb262cfec872b6d2ddbf4dab7b769f5c7fd28/paper/freiman-lists/paper.pdf) | Sections 1–12, statements 1–9, equations (1)–(20) | Original numbers, including Proposition 6 |

The S and C sections and equations take the same prefixes. The cyclic appendix is now Section C7. Verification notes are together in Section 12. The separate [Sidon](../sidon-subsets/) and [cyclic](../cyclic-representatives/) directories retain the original PDFs, sources and checks.

The [first cyclic paper](https://github.com/lfalive/math-papers/blob/ff9bf6afeefe8990c182bd3839452551a085346a/paper/cyclic-representatives/paper.pdf) gives the lower constant $2/3$. Its revision raises that constant to one and adds the 619-element result. The [first list paper](https://github.com/lfalive/math-papers/blob/980792e493855a0d0f5aff0fb2a5b0a3710306f8/paper/freiman-lists/paper.pdf) gives the exponent $O(\log k/\log\log k)$ inside the exponential. The [second](https://github.com/lfalive/math-papers/blob/2fe12cae2de7860945b233055a0457963c2c3b09/paper/freiman-lists/paper.pdf) replaces it by $O(\sqrt{\log k\log\log k})$ and gives the free-label constant 16. The [third](https://github.com/lfalive/math-papers/blob/4d0bb262cfec872b6d2ddbf4dab7b769f5c7fd28/paper/freiman-lists/paper.pdf) contains the current offset theorem and improved constant. The [window paper](../window-rulers/) cites Proposition 6 of this third version.

## Verification

- [SidonSubsets.lean](../sidon-subsets/lean/SidonSubsets.lean) proves the prime-dependent finite inequality in Theorem S1 and the partial choice estimate in Lemma S2.
- [CyclicRepresentatives.lean](../cyclic-representatives/lean/CyclicRepresentatives.lean) proves Lemma C2 and the finite criterion in Theorem C3. [CyclicFour.lean](../cyclic-representatives/lean/CyclicFour.lean) proves Theorem C5. The asymptotic estimates in S1 and C1, the bounded multiplicity extension in S3 and the encoding argument in C4–C5 have paper proofs.

- [FreimanLists.lean](lean/FreimanLists.lean) bounds the number of reductions of integer vectors in a rational subspace modulo any positive integer. It also proves the finite count in Section 12. Bounded defects spanning at most $s$ dimensions over the rationals allow at most $|E|^s k^s$ frequencies, where $E$ contains the defects and zero. The estimate applies to every positive modulus.
- The same module proves the finite Sidon bound for arbitrary lists of integers, reusing the affine moment identities and Ruzsa's construction in [Sidon subsets](../sidon-subsets/).
- [Check.lean](checks/Check.lean) deduces the box bound $(2B+1)^{ts}k^s$ when the defect vectors lie in $[-B,B]^t$. The same file verifies the first Sidon criterion. The axiom checks use only propositional extensionality, classical choice and quotient soundness.
- [Bound.lean](checks/Bound.lean) verifies the sharper finite Sidon bound of Theorem 9 and the $12{,}735$ example.
- [exact.py](checks/exact.py) compares second and fourth moments computed in two ways on finite circles of order $8k$, for $k=3,4,6$. It checks the colour Fourier formula, mixed orders of summands, small Hall assignments and lifting identities on 1,219 subsets of units. The growth and continuous Fourier estimates, the case $h>2$ and the asymptotic theorems have paper proofs.

From the repository root with the pinned Mathlib cache available, run

~~~sh
lake build SidonSubsets CyclicFour FreimanLists
lake env lean paper/sidon-subsets/checks/Check.lean
python paper/sidon-subsets/checks/exact.py
lake env lean paper/cyclic-representatives/checks/Check.lean
python paper/cyclic-representatives/checks/exact.py
lake env lean paper/freiman-lists/checks/Check.lean
lake env lean paper/freiman-lists/checks/Bound.lean
python paper/freiman-lists/checks/exact.py
tectonic paper/freiman-lists/paper.tex
~~~

This preprint has not been peer reviewed. OpenAI Codex assisted with the mathematics, formalization, tests and writing. No claim of historical priority is made.
