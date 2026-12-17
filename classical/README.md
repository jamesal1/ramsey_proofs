# Classical Ramsey numbers from fixed rows to the diagonal

**Research record · 17 December 2026 · jamesal1/ramsey_proofs · prepared with OpenAI Codex**

A graph on $R(k,t)$ vertices must contain a clique of size $k$ or an independent set of size $t$. We study this number for $3\le k\le t$, equivalently the red and blue clique targets in a two-colouring of a complete graph. All logarithms are natural unless a base is indicated. All asymptotic bounds are eventual. The two arguments of $R$ may grow together only where the hypotheses allow it.

The broadest two-sided conclusion proposed here is that for each fixed $0<\alpha<2/3$ and $k=t^{\alpha+o(1)}$,

$$
\log R(k,t)=\log\binom{t+k-2}{k-1}-(1+o(1))k\log\log t .
$$

The upper and lower arguments agree on this second term. Their log bounds are still separated by $k\log\log\log t+O_\alpha(k)$. At slow growth the dimension cost of the construction matters. At faster growth the loss of a diverging divisor in the upper bound matters. When the ratio stays bounded the leading exponential rate itself is open.

## Reading the record

| Chapter | Statements and proof outlines |
|---|---|
| [1. The two-sided comparison](comparison.md) | Uniform envelope, transitions, fixed rows and the scales on which the estimates agree |
| [2. Constructing the lower bounds](constructions.md) | Ordered incidence rules, moving fields, the slow-row crossover, binary counting, fixed-ratio rates and diagonal prefactors |
| [3. From the factorial bound to a bounded multiplier](deletion.md) | Two deletion arguments, fixed-row corrections, private observations, growing ranks and two successive link estimates |
| [4. Sparse upper bounds](sparse.md) | Weighted deletion, triangles and four-cycles, the square, the three-halves transition and the stopped Poisson calculation |
| [5. Bounded ratios and the diagonal](diagonal.md) | Two-colour rates, contraction, numerical inputs and conditional tensor refinements |
| [6. Structural results and limits](structure.md) | Tests for equality, inverse sampling, construction ceilings, conditional routes and unresolved cases |

The [technical archive](notes/README.md) contains 263 supporting notes, including intermediate estimates. The [arithmetic package](experiments/README.md) supplies the dense comparison programs. The [file manifest](SHA256SUMS) identifies this version of the mathematical text and supporting files. Run `shasum -a 256 -c SHA256SUMS` inside `classical/` to check the contents. Hashes identify a version. Public availability is established separately by the repository's publication history.

## Status of the main claims

Set $L=\log t$, $m=k-2$, $Q=\binom{t+k-2}{k-1}$ and

$$
 F=\frac{t^{m+1}}{m! L^m},\qquad
 b_0=L,\qquad b_{j+1}=b_j+L-\log b_j .
$$

The two baselines $F$ and $\exp(b_m)$ are close on the smallest rows. At polynomial growth they can differ exponentially in $k$. A multiplier below always names its baseline.

| Range | Result recorded | Status |
|---|---|---|
| Fixed $k\ge3$ and more generally $m=o(L/\log L)$ | $R\le(1+o(1))F$ | [Existing Lean project](../off-diagonal/README.md) |
| Fixed $k\ge5$ | From a preceding factorial-scale bound $D$, use $tD/(\log D-C_{\rm S}-o_k(1))$, with the same $C_{\rm S}<.85$ at every step | [Draft](notes/lemmas/round-higher.md) |
| $3\le k\le\sqrt L$ | $R\ge t(ct/(k^2 L\log L))^m$ | [Draft using external inputs](notes/lemmas/intermediate-refresh.md) |
| $k=t^{o(1)}$ | $R\le (1+o(1))\exp(b_m)$ | [Draft](notes/lemmas/constant-profile.md) |
| $m\le t^{.467}/L$ | $\log R\le b_m+O(\log(m+1)/L)$, covering $m=\lfloor t^{7/15}\rfloor$ | [New draft, Eq. (19)](notes/lemmas/round-bounded.md#a-second-signed-continuation-reaches-the-full-power) |
| $m=O(t^{9/19}/L^{20/19})$ | $R\le\exp(b_m)t^{O(1)}$ | [New draft, Eq. (6)](notes/lemmas/round-private.md#a-second-use-of-the-larger-ranks) |
| $m\le t^\alpha$, fixed $\alpha<1/2$ | Explicit discounted product, with an exponential improvement on the earlier product for fixed powers | [Existing Lean project](../off-diagonal/README.md#growing-cliques-and-the-exponential-saving) |
| $k\to\infty$, $Y=t/(k^{3/2}\sqrt L)\to\infty$ | $R\le\lceil Q(2/(\log Y-C_0))^m\rceil$ for a sufficiently large absolute $C_0$ | [Draft](notes/lemmas/cycle-drift.md) |
| $k\to\infty$, $t/k\to\infty$ | $R\le Q(1-1/e+o(1))^k$ and the [two-sided envelope](comparison.md#two-sided-envelope) | [Draft](notes/lemmas/powered-excess.md) |
| $k\to\infty$, all $t\ge k$ | $R\le Q\exp(-.157696k)$, with stronger rates depending on the ratio | [Computer-assisted draft](notes/lemmas/cross-density.md) |
| $t=k$ | $(1-o(1))(k/e)2^{k/2}\le R(k,k)\le 3.41635219^k$ | [Lower calculation](notes/lemmas/binary-ratio-prefactor.md) and [computer-assisted upper draft](notes/lemmas/cyclic-diagonal.md#changing-the-off-diagonal-input) |
| $t=k$ | Proposed stronger upper base $3.41628025$ | [Conditional refinement](notes/lemmas/diagonal-shift-refinement.md) |

A draft presents an argument for the stated conclusion with the inputs named in its proof. It is open to mathematical review. In particular, the two new multiplier estimates share substantial dependencies. A failure in the extra-rank argument would affect both. Their inclusion here records the arguments and parameters for scrutiny. The detailed notes retain earlier intermediate thresholds, including $3/7$, $4/9$, $7/15$ and $8/17$. The newest sections specify where each earlier limitation was used and what changed.

The numerical programs check finite inequalities. They do not establish the asymptotic graph implications. A conditional result is listed separately whenever an extra hypothesis or unclosed implication is central to its use. No new formal verification is claimed for this collection.

## Attribution and scope

Jie Ma and Fulin Yang have first discovery of the [fixed-row factorial coefficient](https://arxiv.org/abs/2612.22250v1). The [original discovery record](../off-diagonal/README.md#priority-and-independent-discovery) gives the independent proof history, with the initial commit after their submission and before the scheduled announcement. The present date refers to this collection. No earlier commit is claimed to contain the later extensions.

The lower constructions build on [Bradač's ordered constructions](https://arxiv.org/abs/2605.28793) and [Davis's fixed-row arguments](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/). The [preprint of Shangguan](https://arxiv.org/abs/2612.25127) is a separate external result at four. The dense argument uses [Chen, Fan and Wang](https://arxiv.org/abs/2612.04894) and [Gu's weight-change method](https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/cbbd4f87ad3630d1eeefce5c0a193b7f8664ca63/diagonal-ramsey/paper/diagonal_ramsey_bounds.tex). Specific inputs and comparisons appear in each chapter. No claim of priority over the literature for every extension or numerical value is implied.

This collection treats ordinary two-colour clique Ramsey numbers. It includes the auxiliary graph and information estimates used to derive or test these bounds. Separate projects cover [multiplicity](../c89d/README.md), finite graph catalogues, additional colours and other forbidden graphs.
