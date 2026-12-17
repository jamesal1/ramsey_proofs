# Replaying the dense arithmetic

[Chapter 5](../diagonal.md) · [Reference output](reference.txt) · [Technical notes](../notes/README.md)

From this directory run

```sh
bash replay.sh
```

Use Bash, a C++17 compiler supporting signed 128-bit integers and the undefined behavior sanitizer, and Python 3 with its standard library. Set `CXX` or `PYTHON` to select executables. The script builds in a temporary directory, keeps assertions enabled, and exits on the first failure. It does not download inputs. The [reference run](reference.txt) used GCC 14.2 and Python 3.14.10 on 17 December 2026. The process exited with status zero. Compiler versions and the last digits of floating-point diagnostics can differ.

| Stage | What to check |
|---|---|
| [envelope.cpp](dense_ratio/envelope.cpp) and [last_row.py](dense_ratio/last_row.py) | The eighteen simultaneous planes, interval cover and last division. The output also prints a hypothetical replacement coefficient, explicitly marked conditional. |
| [joined.cpp](exchanges/ratio_hybrid/joined.cpp) | Quartic supports, outer coefficients and a half-density comparison |
| [uniform.cpp](exchanges/ratio_hybrid/uniform.cpp) and [uniform_near.cpp](exchanges/ratio_hybrid/uniform_near.cpp) | The compact ratio range through 250 and the small imbalance intervals |
| [cross_regimes.cpp](exchanges/ratio_hybrid/cross_regimes.cpp) | Intermediate inputs, the updated coefficient at 1.06 and the bounded-ratio comparisons |
| [cyclic_diagonal.cpp](exchanges/ratio_hybrid/cyclic_diagonal.cpp) | New coefficient at 1.056, last half-density row, log rate and directed base check |
| [uniform_constants.py](exchanges/ratio_hybrid/uniform_constants.py) and [cross_checks.py](exchanges/ratio_hybrid/cross_checks.py) | Rational comparison margins for the earlier uniform and sparse interpolations |

The integer scale is $10^{14}$. The density driver lists thirteen pairs by hand. For each first coefficient in the next table, compare the corresponding second coefficient in its initializer against the indicated line of the reference output. All thirteen matched in this release. The replay runs the stages separately and does not automatically propagate changes in these constants.

| Source line | First coefficients |
|---|---|
| `joined` outer | .96, 1, 1.04, 1.08 |
| `cross_regimes` outer | 1.06 |
| `cross_regimes` intermediate | .98, 1.02, 1.05, 1.07, .97, .99, 1.01, 1.03 |

The final integer rate is $122857336683692$. The downward bound for the log of $341635219/10^8$ is $122857337072870$ on the same scale. The latter must strictly exceed the former. The auxiliary programs `contraction.cpp` and `vary.cpp` document earlier calculations and are outside this replay.

The programs verify finite numerical inequalities under the assumptions in the notes. They cannot validate the graph implication, asymptotic limits, separate tensor shift, or subsequent Poisson transfer. The threshold near 1.548 printed by the older comparison is an intermediate result. See [Chapter 4](../sparse.md) for its successors.
