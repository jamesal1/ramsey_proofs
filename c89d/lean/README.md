# Lean proof map for 89d

Start with [Statement.lean](Statement.lean). Its definition of `RamseySeven.graphMinimum` counts monochromatic seven-element subsets of `Fin n`, divides by the binomial coefficient and takes the infimum over symmetric Boolean colourings. The theorem `RamseySeven.lower_bound` states that these numbers converge to a limit at least $2231/100000000000$. No auxiliary inequality or computational equality is a hypothesis.

[Compression.lean](Compression.lean) proves the two results used for this statement.

~~~lean
theorem Comparison.Normalize.k7 :
    2231 / 100000000000 ≤ Comparison.Catalogue.c7

theorem Comparison.Normalize.k7_limit :
    ∃ C : ℝ, Filter.Tendsto Comparison.Catalogue.minimum Filter.atTop (nhds C) ∧
      2231 / 100000000000 ≤ C
~~~

[Limit89.lean](Limit89.lean) identifies `Catalogue.c7` with the limit of the minimum fraction of monochromatic unordered seven-sets over symmetric Boolean edge colourings. The first theorem bounds the infimum of the finite iid models. The second includes the limit statement for the usual graph problem.

## Build and trust

From this directory with elan, a C++17 compiler and GNU Make, run

~~~sh
lake exe cache get
make
~~~

The build uses the pinned Lean and mathlib versions. The C++ program [host_hints.cpp](host_hints.cpp) creates `hosts11.txt` and `steps11.txt` locally, about 97 MB together. Lake needs these files at elaboration time. To generate them separately run `make hints`. For an incremental proof build after generation, run `lake build`. On machines with limited memory, set `LEAN_NUM_THREADS` to a smaller value before running Make.

Lean checks the supplied data as witnesses. The numerical parts use `native_decide`, so the result depends on Lean's native compiler and runtime in addition to the ordinary logical axioms. The build prints axiom reports. Run `lake env lean Statement.lean` after building to see the dependencies of the graph statement alone. They consist of `propext`, `Classical.choice`, `Quot.sound` and 28 generated native decision declarations. There are no admitted proofs, custom foreign evaluators or SAT certificates. The separate Python and C++ replay is not invoked by Lean.

## What is proved

| Files | Result |
|---|---|
| [Mass](Mass.lean), [Sampling](Sampling.lean), [Edge89](Edge89.lean), [Reports](Reports.lean), [Reduction](Reduction.lean) | Existence of a minimizing mass vector, stationarity on its support, exact sampling identities, zero-mass cases, odd moment cancellations and the comparison at a finite minimum. |
| [Catalogue](Catalogue.lean), [Limit89](Limit89.lean) | With-replacement sampling, the ordered-to-unordered count, collision error at most $21/n$ and convergence to the infimum of finite iid densities. |
| [Orthant](Orthant.lean), [Forms](Forms.lean), [Local89](Local89.lean), [Box89](Box89.lean) | Validated subdivision, all 14 local quartic cells, nonnegative weight and all 18 continuous choices. |
| [Flags](Flags.lean), [Gram89](Gram89.lean), [Cover89](Cover89.lean), [Orbit](Orbit.lean) | Conditional square averaging, exact integer Gram evaluation, permutation sums and graph coverage by one-vertex extensions. |
| [Check7](Check7.lean), [Check8](Check8.lean) | The two prices on 1,044 representatives and the six-clique inequality on 12,346 representatives. `Comparison.Eight.small` discharges all three input inequalities. |
| [Loss](Loss.lean), [Tests](Tests.lean), [Marked](Marked.lean), [Hosts](Hosts.lean), [Root5](Root5.lean) | The reciprocal bound, the eleven-position tests and the rooted correction. Lean checks the change of root on all 1,024 five-position graphs. |
| [Support](Support.lean), [Align](Align.lean), [Safe](Safe.lean), [Marks](Marks.lean) | Each charge is relabelled onto the same first seven positions. Diagonals can be erased. Each of the 330 markings receives exactly $7!4!$ orders and nonmonochromatic markings vanish. |
| [Extensions](Extensions.lean), [ExtensionData](ExtensionData.lean), [Record](Record.lean), [Enum11](Enum11.lean) | All 4,555,904 extension witnesses from an initial clique, a cover of size 396,944, both colours, and agreement of the selected marks with the numerical enumeration. Uniqueness of representatives is unnecessary. |
| [FastScore](FastScore.lean), [Integer11](Integer11.lean) | `Comparison.Numeric.nonnegative` proves the integer residual after subtracting the claimed margin is nonnegative on every representative in this cover. |
| [Bridge](Bridge.lean), [Witness](Witness.lean), [Normalize](Normalize.lean) | Explicit square rows, their support and Gram formulas, and the exact scaling from a single mark to the final bound. |

## How compression is proved

For one qualifying seven-set $Q$ in one of the verified hosts, write $A$ for the ordered score `Normalize.charge`. It includes the two colours, rooted correction and Gram products. Let $V$ be the integer returned by `Numeric.value` on that mark and $Z$ the integer scale in [FastScore.lean](FastScore.lean). The theorem `Comparison.Normalize.compression` proves the equality defined by `Normalize.Compression`

$$
 Z\sum_{p\in S_7}\sum_{q\in S_4} A(p,q)=5040 V.
$$

The factor $5040$ is $7!$. The integer score already **sums** the 24 outsider orders. [Bridge.lean](Bridge.lean) separately sums over the qualifying sets before testing the sign. A single marked score may be negative.

[Scene](Scene.lean) verifies the two lists for every selection. It constructs the permutations identifying them with the two sides of `Marks.arrangement`. Each outsider has a seven-bit miss mask and the six edges between outsiders remain available. All subsequent identities hold for arbitrary compatible host labels.

* [PairMoments](PairMoments.lean) proves the reduction from the 5,040 clique orders to 42 ordered choices of two distinct members, with multiplicity 120. It identifies the packed affine formula and centred products for all pairs of seven-bit masks.
* [Joint](Joint.lean) proves that the joint histogram identifies a relabelling orbit and that uniformly averaging a pair of reports over permutations preserving the prefix gives the uniform orbit average.
* [Canonical](Canonical.lean) checks the actual joint matrix lookup against an independent permutation sum for each canonical prefix, both link pairs and both report masks, including the sentinel. The proof in [DirectJoint](DirectJoint.lean) uses 224,366,592 matrix-entry evaluations.

* [MaskAction](MaskAction.lean), [SortMask](SortMask.lean) and [JointAverage](JointAverage.lean) transport the canonical calculation to arbitrary positions. For any initial order, conjugation carries the prefix stabilizer to the canonical one. A second sum over all orders removes the initial choice. This keeps one common labelling for both reports, including ties and sentinel masks.
* [Reading](Reading.lean), [JointReal](JointReal.lean), [FixedReal](FixedReal.lean) and [Outsiders](Outsiders.lean) identify the matrix entries, their denominators and the sum over the 24 outsider orders. The scalar, centred and pivot products move the unused outsider by a permutation.
* [CliqueRead](CliqueRead.lean), [TrackPoint](TrackPoint.lean) and [ToneRead](ToneRead.lean) evaluate the pins, clique edges and tracked hit count. [TransitionRead](TransitionRead.lean), [Transfer](Transfer.lean) and [TransferAverage](TransferAverage.lean) recover the triangular transition lookup for both edge colours and average over the seven roots.
* [AnchorRead](AnchorRead.lean) verifies invariance of the five-position table under colour reversal and all 24 outsider orders. It matches the packed root code and proves the root sum for every order.
* [CostRead](CostRead.lean), [CostScale](CostScale.lean) and [CostAverage](CostAverage.lean) evaluate the nested and common-neighbourhood tests, reindex the tangent and loss witnesses, and verify the exact integer divisions for every possible triple of counts and link bits.
* [Compression](Compression.lean) combines these identities in `Comparison.Relabel.charge_sum`, applies the result to each marked host and discharges the premise of `Normalize.bound`. After the build, `lake env lean Compression.lean` prints the dependencies of all three final theorems.

## Optional regeneration and independent audit

The small tables, input factors and cover through eight vertices are included. To regenerate them from the certificate and the cache described in the [parent README](../README.md), use

~~~sh
python3 -B hints.py
python3 -B root_data.py
python3 -B seven_data.py ../input-cache
python3 -B eight_data.py ../input-cache
python3 -B squares_data.py
mkdir -p .lake
g++ -std=c++17 -O3 cover_hints.cpp -o .lake/cover_hints
.lake/cover_hints
make
~~~

The optional [audit](../audit.py) uses [Dump.lean](Dump.lean) to export the integer residuals and compares them with the independent replay after sorting. The lists agree on all 396,944 values with exactly one zero. For a reproducible digest, write each sorted decimal integer followed by one newline. The SHA-256 is `d4fa936d75c6e9f38c3e62dcbab3b0d4387e9b42d88a4d48a959ad49cf5389cb`. This diagnostic is outside the theorem.
