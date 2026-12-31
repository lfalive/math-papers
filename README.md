# Mathematical papers and Lean proofs

**lfalive** · [中文索引](#chinese) · [PDF history](VERSIONS.md) · [Reproduce the checks](#checks) · [Citation](#citation)

## Papers

Choose a topic for the preprints, PDFs, Lean proofs and independent checks. The 41 entries include one combined paper. Its earlier editions remain available with their original dates. These preprints have not been peer reviewed.

| Topic | Subjects | Papers |
| --- | --- | ---: |
| [Integer sets and sequences](topics/sets.md) | Freiman maps, Sidon subsets, reciprocal and subset sums, complementary sequences, Recamán’s game and subprime sequences | 6 |
| [Discrete geometry](topics/geometry.md) | Sharp Euclidean tour bounds in the cube and odd scalar projections of stacks | 2 |
| [Sieves and Fourier analysis](topics/sieves.md) | Prime determinants, even moments on sifted sets, binary cubes and prime Hankel matrices | 4 |
| [Quadratic rings](topics/quadratic.md) | Prime determinants and additive representations in quadratic rings | 2 |
| [Probability and graph theory](topics/graphs.md) | Locally irregular total colouring, matching avoidance and 2-domination | 3 |
| [Sidon selections and Golomb rulers](topics/rulers.md) | Prescribed sums in one batch or overlapping windows, block shifts and one-row extensions | 4 |
| [Goldbach representations](topics/goldbach.md) | The prime parallelogram equation, real zeros, density thresholds, quadratic characters, prime midpoints, prescribed digits, binary words, sparse shifts, growing moduli, sparse bases, spectra of Goldbach rows, gaps in prime rank, quadratic overlap, prime translates, common summands, binary shifts, thin prime classes, disjoint pairs, erasures and small summands | 20 |

<a id="chinese"></a>

## 中文索引

按方向查阅 41 篇预印本。点击分类可查看每篇的主要结论、适用条件和 PDF，另附已有的 Lean 证明与复核材料。整合稿计一篇，独立原稿及其首发日期保留在[版本记录](VERSIONS.md)中。所有预印本均未经同行评审。

| 研究方向 | 内容 | 主文 |
| --- | --- | ---: |
| [整数集与序列](topics/sets.md#chinese) | Freiman 标号、Sidon 子集、A 序列倒数和、子集和恢复、互补数列、Recamán 高空游戏与次素数列 | 6 |
| [离散几何](topics/geometry.md#chinese) | 单位立方体的巡回幂和界、平面点集的多层堆叠与奇数投影 | 2 |
| [筛法与傅里叶分析](topics/sieves.md#chinese) | 素行列式、筛集上的偶次矩、异或立方体与素数 Hankel 矩阵 | 4 |
| [二次整数环](topics/quadratic.md#chinese) | 二次整数环中的素行列式与加法表示 | 2 |
| [概率与图论](topics/graphs.md#chinese) | 局部不规则全着色、漏掉匹配的概率与二重支配 | 3 |
| [Sidon 选点与哥隆尺](topics/rulers.md#chinese) | 单批与重叠窗口的指定行和、逐块平移与单行延拓 | 4 |
| [哥德巴赫表示](topics/goldbach.md#chinese) | 素数对的平行四边形方程、实零点、密度门槛、二次特征、素数中点、指定位、二进制字串、稀疏平移、大模数余类、稀疏加法基、哥德巴赫行的谱、素数名次间隔、二次交叠、素数平移、共同素数加数、二进制平移、稀疏分组、互不重复的配对、删除问题与小素加数 | 20 |

<a id="citation"></a>

## Citation and previous versions · 引用与旧版

Use the paper’s `CITATION.cff` and the [version history](VERSIONS.md) to cite the PDF that actually contains the result. The record separates Git timestamps from GitHub activity and distinguishes the early A-sequence draft from the first PDF marked as a preprint. The original links to [the A-sequence preprint](https://github.com/lfalive/math-papers/blob/304d18f4cb0566da7f4c8f3e9c772609ce1d06ed/paper/note.pdf) and [the thin-partition paper](https://github.com/lfalive/math-papers/blob/304d18f4cb0566da7f4c8f3e9c772609ce1d06ed/paper/thin-primes/thin-primes.pdf) remain valid.

引用时请采用各目录的 `CITATION.cff`，同时注明实际载有结论的版本及完整提交号。重新编译或合并保留原稿记录，后续新增的结果以相应修订稿为准。本库不主张历史优先权。

OpenAI Codex assisted with mathematical arguments, formalization, checks and writing. No claim of historical priority is made. OpenAI Codex 协助数学推导、形式化、核算和写作。

<a id="checks"></a>

## Reproduce the checks · 复核方法

Use the pinned [Lean toolchain](lean-toolchain) and [Mathlib revision](lake-manifest.json). The commands below run from the repository root. Individual instructions are in each paper’s directory.

使用仓库锁定的 Lean 与 Mathlib 版本，在根目录执行下列命令。各篇目录也提供单独复核步骤。

<details>
<summary>Lean and Python commands · 展开复核命令</summary>

```sh
lake exe cache get
lake build
lake env lean paper/freiman-lists/checks/Check.lean
lake env lean paper/freiman-lists/checks/Bound.lean
python paper/freiman-lists/checks/exact.py
lake env lean paper/sidon-subsets/checks/Check.lean
python paper/sidon-subsets/checks/exact.py
lake env lean paper/cyclic-representatives/checks/Check.lean
python paper/cyclic-representatives/checks/exact.py
lake env lean paper/a-sequence/checks/Check.lean
python paper/a-sequence/checks/compare.py
python paper/a-sequence/checks/verify.py
lake env python -B paper/mex-triple/checks/Replay.py --replay
python -B paper/mex-triple/checks/certificate.py
python -B paper/mex-triple/checks/prefix.py
lake env python -B paper/recaman-sky/checks/Replay.py --replay
python -B paper/recaman-sky/checks/Intervals.py 14
lake env python -B paper/subprime-runs/checks/Replay.py --replay
python -B paper/subprime-runs/checks/certificate.py
lake env lean paper/sifted-fourth/checks/Check.lean
python paper/sifted-fourth/checks/exact.py
python paper/sifted-fourth/checks/higher.py
lake env lean paper/matching-avoidance/checks/Check.lean
python paper/matching-avoidance/checks/exact.py
lake env lean paper/window-rulers/checks/Check.lean
lake env lean paper/window-rulers/checks/CheckJoint.lean
lake env lean paper/window-rulers/checks/CheckPatches.lean
lake env lean paper/window-rulers/checks/CheckRolling.lean
python paper/window-rulers/checks/exact.py
python paper/window-rulers/checks/joint.py
python paper/window-rulers/checks/patches.py
python paper/window-rulers/checks/rolling.py
python -B paper/window-rulers/checks/Sliding/Exact.py
lake env python -B paper/window-rulers/checks/Sliding/Replay.py --kernel
lake env lean paper/sidon-pairs/checks/Check.lean
lake env lean paper/sidon-pairs/checks/CheckAssigned.lean
lake env python -B paper/sidon-pairs/checks/ReplaySinger.py --replay
lake env python -B paper/sidon-pairs/checks/ReplayCarry.py --replay
lake env python -B paper/sidon-pairs/checks/ReplayGrouped.py --replay
python -B paper/sidon-pairs/finite/checks/SmallIncidence/Verify.py
python -B paper/sidon-pairs/finite/checks/Ten/CheckTen.py
python -B paper/sidon-pairs/finite/checks/Ten/CheckProfiles.py
python -B paper/sidon-pairs/finite/checks/Ten/CheckCross.py
python -B paper/sidon-pairs/finite/checks/Ten/Coverage.py
python -B paper/sidon-pairs/finite/checks/Ten/Direct.py
python -B paper/sidon-pairs/finite/checks/Ten/DirectCross.py
lake env python -B paper/sidon-pairs/finite/checks/Ten/Replay.py --replay --kernel
lake env python -B paper/sidon-pairs/finite/checks/Fifth/Replay.py --replay --kernel
python -B paper/sidon-pairs/blocks/checks/Replay.py
python -B paper/sidon-pairs/blocks/checks/Costs.py
lake env python -B paper/sidon-pairs/finite/checks/Replay.py --replay
python -B paper/sidon-pairs/finite/checks/PairBoundsRanked.py
python -B paper/sidon-pairs/finite/checks/PhaseRecursion.py
# The next two commands require NumPy. 以下两项需 NumPy。
python -B paper/sidon-pairs/finite/checks/PhaseAudit.py --cpu 24
python -B paper/sidon-pairs/finite/checks/PhaseMomentsCPU.py --step 2081
python paper/sidon-pairs/checks/exact.py
python paper/sidon-pairs/checks/assigned.py
lake env lean paper/quartile-domination/checks/Check.lean
python paper/quartile-domination/checks/bound.py
python -B paper/quartile-domination/checks/cuts/replay.py
python -B paper/quartile-domination/checks/trees/Verify16.py
python -B paper/quartile-domination/checks/trees/VerifyPairs16.py
python -B paper/quartile-domination/checks/trees/Neighbourhoods.py
python -B paper/quartile-domination/checks/trees/Verify15.py
python -B paper/quartile-domination/checks/trees/VerifyGirth15.py
python -B paper/quartile-domination/checks/trees/ShortAudit.py
python -B paper/quartile-domination/checks/trees/VerifySecondary4.py
python -B paper/quartile-domination/checks/trees/VerifyRows4.py
python -B paper/quartile-domination/checks/trees/CycleAudit.py
python -B paper/quartile-domination/checks/trees/VerifyAnchor4.py
python -B paper/quartile-domination/checks/trees/AnchorAudit.py
python -B paper/quartile-domination/checks/trees/Unmatched.py
python -B paper/quartile-domination/checks/trees/VerifyTriangle15.py
python -B paper/quartile-domination/checks/trees/TriangleAudit.py
python -B paper/quartile-domination/checks/trees/TrianglePrices.py
python -B paper/quartile-domination/checks/trees/VerifySparse15.py
python -B paper/quartile-domination/checks/trees/SparseAudit.py
python -B paper/quartile-domination/checks/trees/VerifyFewRoots.py
python -B paper/quartile-domination/checks/trees/FewTable.py
python -B paper/quartile-domination/checks/trees/VerifyThreeRoots.py
python -B paper/quartile-domination/checks/Rebuild17.py
python -B paper/quartile-domination/checks/trees/Rebuild16.py
python -B paper/quartile-domination/checks/four/Rebuild4.py
python -B paper/quartile-domination/checks/four/Examples4.py
python -B paper/quartile-domination/checks/four/Audit4.py
python -B paper/quartile-domination/checks/RebuildQuotas.py
python -B paper/quartile-domination/checks/QuotaAudit.py
lake env python -B paper/quartile-domination/checks/ReplayRange.py --replay
lake env lean paper/twin-selections/checks/Check.lean
python paper/twin-selections/checks/exact.py
lake env python -B paper/twin-selections/checks/Sliding/Replay.py --replay --kernel
python -B paper/twin-selections/checks/Central/Bounds.py
python -B paper/twin-selections/checks/Central/Samples.py paper/twin-selections/checks/Central/Triple42.json.gz
lake env python -B paper/twin-selections/checks/Central/Replay.py --replay --kernel
lake env lean paper/translated-rulers/checks/Check.lean
python paper/translated-rulers/checks/exact.py
python paper/translated-rulers/checks/profile.py
python paper/translated-rulers/checks/cells.py
lake env lean paper/xor-cubes/checks/Check.lean
python paper/xor-cubes/checks/exact.py
lake env lean paper/prime-hankel/checks/Check.lean
python paper/prime-hankel/checks/exact.py
python -B paper/prime-parallelogram/check.py
lake env python -B paper/prime-parallelogram/lean/verify.py
lake env lean paper/thin-primes/checks/Check.lean
lake env lean paper/paired-rulers/checks/Check.lean
python paper/paired-rulers/checks/extremizers.py
python -B paper/paired-rulers/checks/directions.py
python -B paper/paired-rulers/checks/Replay.py
lake env python -B paper/xor-pairs/checks/Replay.py --replay
python -B paper/xor-pairs/checks/Finite.py
python -B paper/xor-pairs/checks/Sieve.py
python -B paper/rough-subsets/checks/Exact.py
lake env python -B paper/rough-subsets/checks/Replay.py --replay --kernel
python -B paper/prime-patterns/checks/Exact.py
lake env python -B paper/prime-patterns/checks/Replay.py --replay --kernel
python -B paper/prime-midpoints/checks/Exact.py
python -B paper/prime-midpoints/checks/Sieve.py
lake env python -B paper/prime-midpoints/checks/Replay.py --replay --kernel
python -B paper/prime-digits/checks/verify.py
python -B paper/prime-digits/checks/short.py
python -B paper/prime-digits/checks/hybrid.py
lake env python -B paper/prime-digits/checks/Replay.py --replay --kernel
python -B paper/binary-words/checks/Examples.py
python -B paper/binary-words/checks/witness.py --through 27 --choose
lake env python -B paper/binary-words/checks/Replay.py --replay --kernel
python -B paper/power-shifts/checks/Exact.py
lake env python -B paper/power-shifts/checks/Replay.py --replay --kernel
python -B paper/prime-bases/checks/Exact.py
lake env python -B paper/prime-bases/checks/Replay.py --replay --kernel
python -B paper/prime-grids/checks/Exact.py
lake env python -B paper/prime-grids/checks/Replay.py --replay --kernel
python -B paper/rough-responses/checks/Exact.py
lake env python -B paper/rough-responses/checks/Replay.py --replay --kernel
lake env python -B paper/prime-rows/checks/Replay.py --replay
python -B paper/prime-rows/checks/Exact.py
python -B paper/prime-rows/checks/Spectrum.py
lake env python -B paper/prime-rows/checks/Window.py --replay --kernel
# With the four pinned public large-sieve sources · 可选，联网复核上游大筛及最终定理
lake env python -B paper/prime-rows/checks/Window.py --replay --kernel --fetch
lake env python -B paper/common-summands/optimal/Replay.py --replay --kernel
python -B paper/common-summands/optimal/Finite.py
python -B paper/prime-ranks/checks/Examples.py
lake env python -B paper/prime-ranks/checks/Replay.py --replay --kernel
python -B paper/three-translates/checks/Examples.py
lake env python -B paper/three-translates/checks/Replay.py --replay --kernel
lake env lean paper/sidon-erasures/checks/Check.lean
python paper/sidon-erasures/checks/exact.py
lake env lean paper/sidon-banks/checks/Check.lean
python -B paper/cube-tours/verify.py
python -B paper/cube-tours/audit.py
python -B paper/cube-tours/lean/check.py
python -B paper/odd-projections/examples.py --grid
python -B paper/odd-projections/FieldExamples.py
python -B paper/odd-projections/Consecutive.py
python -B paper/odd-projections/verify.py
python -B paper/odd-projections/FourHeights.py
python -B paper/odd-projections/swing/verify.py
python -B paper/odd-projections/contact/verify.py
python -B paper/odd-projections/ten/verify.py
python -B paper/odd-projections/extreme/verify.py
python -B paper/total-colours/verify.py
python -B paper/total-colours/scores/checks/Replay.py
python -B paper/gaussian-trace/checks/Replay.py
python -B paper/gaussian-trace/FixedPair.py --test
python -B paper/gaussian-trace/Solve.py --test
python -B paper/gaussian-trace/TwoFactorBounds.py
python -B paper/gaussian-trace/RoughValues.py
python -B paper/class-two-sums/checks/Replay.py
python -B paper/class-two-sums/Blocks.py --test
python -B paper/class-two-sums/ZeroCost.py --test
python -B paper/class-two-sums/SlopeTests.py --test
python -B paper/class-two-sums/OddBounds.py
python -B paper/class-two-sums/PrincipalBounds.py
python -B paper/class-two-sums/CellBounds.py
lake env python -B paper/class-two-sums/cells/Replay.py --replay
```

</details>

The [prime interval certificate](paper/prime-interval/) has a separate build because it uses large integers. Run `lake env python paper/prime-interval/checks/verify.py --replay`. Rebuild any PDF with `tectonic paper/<directory>/paper.tex`.

[素数区间证书](paper/prime-interval/README.zh.md)涉及大整数，需按上面的单独命令重放。论文源文件可用 Tectonic 编译。
