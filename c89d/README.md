# A lower bound for the Ramsey multiplicity of seven-cliques

@jamesal1 · 17 December 2026 · Proposed entry for [89d](https://teorth.github.io/optimizationproblems/constants/89d.html)

The [argument](PROOF.md) gives $c_7\ge2231/100000000000=2.231\cdot10^{-8}$. This draft awaits independent review. OpenAI Codex assisted with the argument, certificate search, verification code, Lean formalization and text.

## Reproduce the finite checks

From this directory, use a 64-bit Linux machine with Python 3.10 or newer, NumPy and g++ with C++17 and signed 128-bit integers. The replay was tested with Python 3.14.10, NumPy 2.5.5 and GCC 14.2.0. Leave assertions enabled. No solver is needed.

~~~sh
python3 -B verify.py --inputs ./input-cache
~~~

The first run downloads three coefficient files from pinned commits of [Eriksson](https://github.com/lluiseriksson/ramsey-k7-flag-cascade/tree/dc9778a20f79ed56660affa17f30a622a7f49683/certificates) and [Pinho](https://github.com/rpinho/math-certificates/tree/603b40c6fee0f0c8a5b6cfa2b07f6f96545fb857/c89c/round3). [inputs.py](inputs.py) records their paths and checks SHA-256 on every run. An already populated cache allows offline verification. Omitting `--inputs ./input-cache` checks only the new certificate, taking the three inequalities in Section 2 as inputs.

The checker compiles the two C++ programs in a temporary directory. [inputs.cpp](inputs.cpp) rebuilds the graphs on seven and eight positions, [k4_cover.cpp](k4_cover.cpp) builds the eleven-position marking cover, [verify.py](verify.py) evaluates the corrections and [algebra.py](algebra.py) checks the polynomials by exact subdivision. The input to the new comparison is [joint2231.json](joint2231.json), SHA-256 `dec5c9460737a212628ee74b75aa99a942cd56be973f41ff0ecf7108242e3da0`.

Expect positive input slack numerators 9857280, 49079520 and 80652135479055120, followed by these results.

~~~text
marked 489262 groups 396944 incidences 560511 peak 330 zero/five 716
direct minimum 424661131694219687992019/420000000000000000000000000
polarization [1280, 331, 655, 412, 941, 886, 1023, 822, 889, 1320, 1389, 923, 777, 564]
weight boxes 45
affine choice boxes [108, 70, 56]
affine choice boxes [45, 43, 30]
affine choice boxes [105, 82, 61]
affine choice boxes [49, 45, 33]
affine choice boxes [78, 64, 58]
affine choice boxes [37, 39, 39]
PASS  finite checks for c7 >= 2231 / 100000000000
~~~

## Lean proof

[Statement.lean](lean/Statement.lean) gives the definition in terms of unordered seven-element subsets and proves `RamseySeven.lower_bound`.

Use elan with the pinned Lean 4.36.0 toolchain, GNU Make and a C++17 compiler. From this directory run

~~~sh
cd lean
lake exe cache get
make
~~~

The Makefile generates two large local witness files for the eleven-vertex cover before invoking Lake. See the [Lean proof map](lean/README.md) for the theorem statements, trust assumptions, regeneration commands and proof structure.

[Compression.lean](lean/Compression.lean) proves `Comparison.Normalize.k7`, the bound $2231/100000000000\le c_7$, and `Comparison.Normalize.k7_limit`, which includes convergence of the minima. Lean verifies the sampling identities, the three input inequalities, both polynomial checks, graph coverage and the integer inequality on all 396,944 eleven-vertex representatives. The theorem `Comparison.Normalize.compression` equates the ordered and compressed scores for each qualifying mark. The finite proofs use `native_decide` and depend on the Lean native compiler and runtime. Run `lake env lean Statement.lean` in the Lean directory to inspect the axiom reports.

On 64-bit Linux, after building Lean, run the optional comparison from this directory with `python3 -B audit.py`. It compares the two multisets of exact integer residuals after subtracting the claimed margin and clearing denominators. The representative lists use different orders. The comparison checks numerical agreement and does not enter the proof.
