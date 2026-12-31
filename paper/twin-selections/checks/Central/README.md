# Small batches of odd pairs

The files in this directory accompany Sections 13–19 of version 3. All paths in the first block below start at the repository root. Use Python 3.10 or newer with assertions enabled.

~~~sh
python -B paper/twin-selections/checks/Central/Bounds.py
python -B paper/twin-selections/checks/Central/Samples.py paper/twin-selections/checks/Central/Triple42.json.gz
python -B paper/twin-selections/checks/Central/Replay.py
lake env python -B paper/twin-selections/checks/Central/Replay.py --replay --kernel
~~~

## Which steps are verified

- [Bounds.py](Bounds.py) uses exact rational arithmetic for the central coefficients and all three thresholds for the two-column problem. It checks the number of extra equations, the nonzero-coefficient condition and the four-row count in Proposition 11. The last threshold, 341,473, includes the joint Sidon requirement.
- [Samples.py](Samples.py) independently sieves the odd ranges for each of the nine minimizing targets in the table. Its checks use only the standard library. They establish the counts at the stated targets. Exhaustive lower bounds require the computations described below.
- [Replay.py](Replay.py) checks the local Lean source closure. With both options it compiles each module with the pinned toolchain, inspects the axiom reports and invokes the kernel replayer. Only propositional extensionality, classical choice and quotient soundness are permitted. The 13 modules have 58 axiom reports. [ChFourteen](ChFourteen.lean) and [ChSmall](ChSmall.lean) prove the unrestricted, interval and residue selection tests for up to fourteen rows. They check the numbers 539,637, 410,287 and 321,787, as well as failure of the corresponding numerical tests one unit below at fourteen rows. In the interval tests Lean assumes a common lower bound $X$ for all second coordinates, $sH<2X$ and each diameter at most $H$. The paper permits a separate centre for each row.
- The Sidon estimates in Propositions 9 and 11 and the application in Theorem 12 are paper arguments using exact finite arithmetic. Prime-pair counts are external inputs to Theorem 12.

## Recomputing the prime counts

Use an NVIDIA device with the CUDA driver and NVRTC 13, Python and NumPy. On Windows set `CUDA_DLL_DIR` to the folder containing the NVRTC DLLs if they are not on the loader path. Keep the checked sources in LF format. The compressed file records SHA-256 hashes of the six Python and CUDA files used in the three-block computation. The GPU programs below write new JSON files. Choose unused paths.

From this directory run

~~~sh
python -B VerifyTriple.py Triple42.json.gz --samples 3
python -B HighRows.py 34 41 counts34to41.json
python -B HighVerify.py counts34to41.json
python -B TripleRows.py 42 counts42.json
python -B VerifyTriple.py counts42.json --samples 3
~~~

The first command runs on the CPU. It checks the source hashes, modulus, block coverage and small-prime masks. It also recounts selected rows independently, including a minimizing target. The JSON contains a summary for each block, not all transform coefficients. Recompute the transforms for the full check. The earlier eight bands have the table entries and recomputation programs. The original per-block outputs for them are not included.

Each transform uses $2^{26}$ coefficients. A block at index $t$ tests the evens from $t2^{26}+2$ through $(t+1)2^{26}$. Both boundary blocks are included for a band. This tests a superset of the requested targets, and a minimizing row in the band establishes equality. The three-block file has 65,537 consecutive records. They give the block index, minimum count, a minimizing target, the number of odd primes in the high block and the number in even index positions in that block.

The optional limit on the GPU scripts is for partial testing. A partial file provides no full-band bound. The three-block program can resume a checkpoint with the same source hashes. The complete computation is substantial.
