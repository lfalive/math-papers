# Common prime summands for shifted Goldbach problems

**lfalive** · Preprint v5, 1 January 2027 · [中文说明](README.zh.md) · [v5 PDF](https://github.com/lfalive/math-papers/blob/4753d0939246799bbc7def433f12b34e48846379/paper/common-summands/paper.pdf) · [Versions](../../VERSIONS.md#common-summands) · [Citation](CITATION.cff)

## Prescribing the exact number of translations

The first draft and public preprint date to 28 December 2026. Version 5 of 1 January 2027 adds the unconditional [Sections 14–16](paper.pdf#page=46). As in [version 4](https://github.com/lfalive/math-papers/blob/6b13dfa4d4d69d74814cad5c021cc6a7dc971346/paper/common-summands/paper.pdf#page=20), take $n^{8/33+\varepsilon}\le H\le n/8$ and $m=n+2h$, where $n$ is sufficiently large and even. For fixed $\varepsilon,A>0$ the conclusions hold outside $O_{\varepsilon,A}(H/\log^A n)$ shifts $1\le h\le H$.

Let $B$ consist of composites $x$ with least prime factor at least $m^{50/309}$ and $m-x$ prime. Let $Y=Y(m)$ denote the Goldbach main term. For fixed $0<\rho\le1$ choose exactly $k$ distinct translations from $\{0,\ldots,\lfloor\rho m\rfloor\}$, calling the set $D$. [Theorem 10](paper.pdf#page=47) minimizes the normalized overlap

$$
 K_m(D)=\frac{m}{(kY)^2}\sum_{\substack{a,b\in D\\a\ne b}} \left|(B+a)\cap(B+b)\right|.
$$

With $d=\rho k/(\lfloor\rho m\rfloor+1)$, $\ell=\log m$ and $\beta=(309/50)\omega_B(309/50)-1$, the minimum is $\beta^2(1-\rho/2+d/6)+o(1)$ whenever $kY/m\to\infty$.

- If $kY/(m\ell^2)\to\infty$, [formula (33)](paper.pdf#page=47) gives both further terms through $o(\ell^{-2})$. To first order, one fills two intervals of equal length at the ends. The [first variation](paper.pdf#page=50) determines how the distribution function changes at order $1/\ell$. Near minimizers have that shape in $L^2$ and [mean squared load error](paper.pdf#page=53) of order $o(\ell^{-2})$.
- Under the same lower growth condition, if $k^3\ell^4=o(m)$ the second-order minimum stays the same when all positive differences in $D$ must be distinct.
- At $k=\lceil10m/Y\rceil$ and $\rho=1/100$ the diagonal contribution persists. [Corollary 7](paper.pdf#page=56) bounds the lower and upper limits of the minimum strictly between $5.82465$ and $6.06952$. Its exact value at this scale remains open.

The new conclusions concern the shifted targets. These estimates do not give a bound for every original $n$.

## Short windows with a correlation bound

Version 4 first appeared on 30 December 2026. The new [Sections 9–13](paper.pdf#page=20) are unconditional. Take $n$ even and sufficiently large, $L=\log n$, $n^{8/33+\varepsilon}\le H\le n/8$ and $m=n+2h$ for $1\le h\le H$. For fixed $\varepsilon,A>0$ we can discard $O(H/L^A)$ shifts.

For $0<\alpha<1/2$, count composites $x\le tm$ with every prime factor at least $m^\alpha$ and $m-x$ prime. Normalize by $Y(m)$, the Goldbach singular series times $m/\log^2m$. On the remaining shifts [Theorem 5](paper.pdf#page=20) gives

$$
\left(\omega_B(1/\alpha)/\alpha-1\right)t+O_\alpha(\log L/L)
$$

simultaneously for $0\le t\le1$, with Buchstab's function $\omega_B$. A separate finite weighted count gives accuracy $L^{-A}$. The theorem also separates contributions by the number of prime factors with multiplicity. The proof uses [Matomäki, Radziwiłł and Tao, Theorem 1.3(i)](https://arxiv.org/pdf/1707.01315v3#page=8) on prime differences.

- At $\alpha=50/309$, write $\beta=\omega_B(1/\alpha)/\alpha-1$. [Theorem 6](paper.pdf#page=28) proves both parts of [Definition 1](paper.pdf#page=3) at the shifted targets. All integers from $0$ to $\lfloor m/100\rfloor$ work as the translation set, with the constant $6.25$ in place of $6.352452$.
- [The cost calculation](paper.pdf#page=29) allows translations in $[0,\rho m]$ for fixed $0<\rho\le1$. The full interval gives normalized cost $\beta^2(1-\rho/3)+o(1)$. Among sets of at least $r=o(m)$ translations with $rY(m)/m\to\infty$, the minimum is $\beta^2(1-\rho/2)+o(1)$. The size requirement in Definition 1 alone does not justify the latter formula.
- [Corollary 4](paper.pdf#page=30) gives a two-sided threshold for persistence of the normalized count under a fixed tolerance. [Theorem 7](paper.pdf#page=31) controls exceptional shifts in every class simultaneously for almost all moduli up to $\sqrt H$. With one prescribed common offset one may go up to $H^{1-\gamma}$ for any fixed $0<\gamma<1$.
- [Corollary 5](paper.pdf#page=32) applies this to shared primes. For example when $H=\lfloor n^{2/5}\rfloor$, a positive proportion of pairs of shifts are good and share primes $x$ with $n-x$ a rough composite as in Theorem 3.

[Theorems 8–9](paper.pdf#page=34) cover every threshold $0\le z\le m$, interval and residue class simultaneously. The sum of $\mu(x)$ over $x$ in a given class and interval with $P^-(x)>z$ and $m-x$ prime equals the negative sum of Dickman weights $\rho(\log x/\log z-1)$ over prime pairs with $x>z$, up to $m/L^A$. The weights are zero for $z<2$. For the unsigned count the proof uses a finite local product at small cutoffs and Buchstab's function above $\exp\sqrt{\log m}$. These are absolute errors and can exceed the main term for short intervals or sparse classes.

[Corollary 6](paper.pdf#page=43) determines the next two terms in the composite case at $50/309$. Write $b(n)$ for the normalized count at the original target, and let the tolerance be $\tau\ge0$. If $b(n)\le\beta+\tau+c_1/L+0.4/L^2$, then $b(n)\le b(n+2h)+\tau$ outside $O(H/L^A)$ shifts. The explicit coefficient satisfies $1.4695<c_1<1.4702$.

The original target may be exceptional. Theorems 1–2 and Corollaries 1–2, with their original quantifiers, retain both hypotheses.

## Unconditional results added in v3

The first draft and first public preprint appeared on 28 December 2026. The same day v2 corrected the assumptions of Theorems 1–2 and Corollaries 1–2. The results below first appear in the 29 December revision. They are paper proofs.

Write $L=\log n$ and take $n$ even and sufficiently large. Choose $k$ distinct positive shifts uniformly as an unordered set $T$. Let $W_T$ consist of the primes $x$ in the middle third of each $n+2h$ with all $n+2h-x$ prime and $n-x$ composite.

- [Theorem 3](paper.pdf#page=11) takes shifts from $1$ to $H$, where $n^{1/15+\varepsilon}\le H\le n/8$. Fix $k\ge1$ and $0<\alpha<1/6$. Count only $x$ in $(5n/12,7n/12]$ such that every prime factor of $n-x$ is at least $n^\alpha$. A positive proportion of the sets $T$ have this count of order $S_n n/L^{k+2}$, where $S_n$ is the product of $(p-1)/(p-2)$ over odd primes dividing $n$. This includes $\alpha=50/309$.
- More generally choose from multiples of $q$. For $Q^2 n^{1/15+\varepsilon}\le H$, all but $O_D(Q/L^D)$ moduli $q\le Q$ have the analogous bound with an extra factor $(2q/\varphi(2q))^k$, for any fixed $D>0$ with the other parameters fixed. Thus every modulus up to any fixed power of $L$ works in its stated range. One can also restrict to any fixed positive proportion of the eligible primes at the original target. Under $Q^2 n^{1/6+\varepsilon}\le H$, the mean is asymptotic to the size of this restricted set times $(2q/(\varphi(2q)L))^k$. [Corollary 3](paper.pdf#page=12) allows the number of shifts to grow.
- [Theorem 4](paper.pdf#page=18) counts all of $W_T$. For $n^{1/6+\varepsilon}\le H\le n^{1-\varepsilon}$ and unrestricted shifts up to $H$, the mean is asymptotic to $2^k n/(3L^{k+1})$. A formula with local factors holds for every residue class for almost all moduli in the stated range.

The argument counts prime translates of each complement using [Koukoulopoulos, Theorems 1.2–1.3](https://arxiv.org/pdf/1405.6592v2#page=3). The rough composite supply follows by marking one factor, applying the linear sieve to the quotient and bounding the total error by Bombieri–Vinogradov. These conclusions allow selected shifts. They do not bound the correlation cost at $n$ or provide a Goldbach representation of $n$. The [v3 extension with a cost bound](paper.pdf#page=17) uses both exceptional set assumptions. Corollary 5 supplies an unconditional version in the window range specified above.

## Results under the two hypotheses

**Correction to v1.** Theorems 1–2 and Corollaries 1–2 assume both exceptional set estimates in Section 2. The cited proof of the rough composite estimate uses the generalized Riemann hypothesis for Dirichlet $L$-functions (GRH). See [the use of the hypothesis](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughShiftExceptionalSet/Part038.lean#L19) and [its identification as GRH](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughShiftExceptionalSet/Character1.lean#L17). The first preprint cited both estimates but omitted this dependency. The sieve and selection bound given a set meeting the central count are independent of GRH. The local Lean proofs are unchanged.

- [Theorem 1](paper.pdf#page=2) starts with any set $S$ of at least $n^{1/3+\varepsilon}$ positive shifts up to $n/8$, for fixed $\varepsilon>0$ and all sufficiently large even $n$. Almost all shifts in $S$ are good in the sense of [Definition 1](paper.pdf#page=3). Write $J$ for these shifts and $\delta=C_2/(64\log n)$, where $C_2$ is the twin prime constant. For each $1\le k\le\delta\#J$, at least a proportion $\delta^k$ of the $k$-sets in $J$ have at least $C_2 n\delta^{k-1}/(32\log^2 n)$ shared primes.
- [Corollary 1](paper.pdf#page=2) gives the selection in any residue class modulo $q$ with $q^{30}\le n$, with shifts up to $n^{2/5}$ and $1\le k\le n^{1/4}$. The lower bound for two shifts has order $n/\log^3 n$. The [earlier pair theorem](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/JointshiftPairedCliffWitness.lean#L740) assumes no Goldbach representation of $n$, takes multiples of $q$ and gives order $n/\log^4 n$. We retain its extra density drop if that assumption holds.
- [Theorem 2](paper.pdf#page=7) fixes $k$ and takes a progression in $[1,H]$ with $H\le n/8$ and $H/q\ge n^{1/3+\varepsilon}$. A positive proportion of the $k$-sets attain the order of the mean, with constants depending only on $k$. The scale includes separate local factors for primes dividing the modulus. [Corollary 2](paper.pdf#page=10) forces the least prime factor of the composite complement above $c\log n$ for any fixed $0<c<1/15$.

## Verification

[Version 5 checks](paper.pdf#page=59) cover the discrete kernel inequality, projection of cumulative masses, completion of the square, comparison of translation counts with a model under discrepancy hypotheses, block averaging and the two integer bounds. [Replay.py](optimal/Replay.py) recompiles thirteen files, checks 67 axiom reports and offers independent kernel replay. [Finite.py](optimal/Finite.py) tests 4,007 quadratic forms and 10,794 translation cases and checks the numerical interval above. The analytic estimates, continuum optimization, asymptotics and Sidon argument are paper proofs. Run from the repository root

~~~sh
lake env python -B paper/common-summands/optimal/Replay.py --replay --kernel
python -B paper/common-summands/optimal/Finite.py
~~~

The [version 4 Lean files](profile/) verify the finite Gram and transfer bounds, the dyadic rectangle maximum, the first correction coefficient, the coarse [Buchstab enclosure](paper.pdf#page=27), the deduction of goodness from counts and the exceptional modulus bound for arbitrary classes. The complete analytic and asymptotic arguments and the cost optimization are paper proofs. [Replay.py](profile/Replay.py) rebuilds 21 new modules and 12 dependencies from the original proof, with 41 new and five earlier axiom reports. The [integer test](profile/Exact.py) also checks the finer enclosure and small cases of the exact identities. With the pinned Mathlib environment, run from the repository root

~~~sh
lake env python -B paper/common-summands/profile/Replay.py --replay
python -B paper/common-summands/profile/Exact.py
~~~

Theorems 1 and 2 use the Goldbach-Proofs contributors’ exceptional set estimates [for rough composite correlations](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughShiftExceptionalSet.lean#L7) and [for central prime counts](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughFifthJointExceptions.lean#L542). [Section 2](paper.pdf#page=3) links all external declarations at the exact revision used.

[Local Lean proofs](lean/) verify the three-prime sieve and the frequency estimate for any supplied set meeting the central prime counts. [JArbitrary.lean](lean/JArbitrary.lean) derives a bound for discarded shifts, retention of at least half and the selection theorem from the two exceptional set estimates. [JTransfer.lean](lean/JTransfer.lean) proves the short-window selection and the density drop from three external propositions. The interface check verifies the published file hashes and proves equality of the statements in Lean. It does not rebuild the upstream proofs. The deduction of density one from the discard bound, Theorem 2 and Corollary 2 are proved on paper. See [the scope statement](paper.pdf#page=57).

From a Mathlib environment matching Lean 4.36.0, replace PAPER with the path to this directory and run

~~~text
lake env python -B PAPER/lean/verify.py --replay --interfaces fetch
~~~

The [script](lean/verify.py) compiles one prerequisite and twelve modules in a fresh directory, checks axiom dependencies for 57 declarations and replays the local proofs. The final option reads five public Lean files from the pinned revision. To work offline, replace *fetch* with a directory containing the exact files [RoughShiftExceptionalSet.lean](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughShiftExceptionalSet.lean), [RoughFifthJointExceptions.lean](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/RoughFifthJointExceptions.lean), [JointshiftJointShortWindow.lean](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/JointshiftJointShortWindow.lean), [JointshiftCheapDensityCap.lean](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/JointshiftCheapDensityCap.lean) and [JointshiftMissDensity.lean](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/fb0278707b463bf45a8361daec61519f67ee7032/lean/Conjectures/Goldbach/JointshiftMissDensity.lean). Omitting the interface option skips only these comparisons. To build the paper use Tectonic on [paper.tex](paper.tex) with [Sieve.tex](Sieve.tex), [Fixed.tex](Fixed.tex), [Rough.tex](Rough.tex), [Mean.tex](Mean.tex), [Profile.tex](Profile.tex), [Weights.tex](Weights.tex) and [Optimal.tex](Optimal.tex) alongside.

The preprint has not been peer reviewed. The author used OpenAI Codex for research, verification and preparation.
