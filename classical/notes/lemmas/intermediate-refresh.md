# A common quotient for each open band

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. [Regime comparison](../../README.md).
For $3\le k\le\sqrt{\log t}$, with an absolute $c>0$,
$$
 \boxed{R(k,t)\ge t\left(\frac{ct}{k^2\log t\log\log t}\right)^{k-2}.} \tag{1}
$$
Compared with [short batches](short-batches.md) this improves the base
by a diverging factor when $k=o(\log\log t)$. It preserves the crossover
at $k\asymp\sqrt{\log t/\log\log t}$. For fixed $k$ the order already
follows from [Cinna Davis's fixed-row result](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/).
Here the dimension cost is explicit and uniform.

Use the notation of short batches. The extra term $dY^2$ in its
divisor comes from bisecting **all** the open-band bins through
$O(Y)$ levels in every refresh. Use two common projections instead.
The coarse domains make the dimension after both projections bounded.
Then the [ordered estimate of Davis, §§1–3](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/ordered/)
applies inside intervals away from exceptional sizes. We use it as
an external written input, including the
[short-row lemma](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/short-rows/).
All other fixed-dimensional inputs are as in [degree propagation](drop-path.md).

## Simultaneously projecting all bins

Put $\sigma=\log q$, $Y=\log\sigma$, $Y\le K\le\sigma/w^{12}$,
$P=Kw$, with $w\to\infty$ and $w\le\log Y$.
Fix an open band and one pass. Use the suffix maxima and bins of
[SI §3](slow-incident-geometry.md#3-from-the-donor-laws-to-new-domains).
There are $p=O(\sigma/K)$ nonempty bins after dropping bins with
at most two usable blocks. Keep in each bin the first point support
and the last form support as donors, dropping their own targets.
Intersect the supports with the two coarse domains, which retain
at least $.9$ of each by the preceding coarse argument. The retained
sets $S_i,T_i$ have nonincreasing labels $b_i$ with
$$
 \log|S_i|=(d+1)\sigma-b_i+O(K),\qquad
 \log|T_i|=b_i+O(K),\qquad \sigma\le b_i\le d\sigma.
$$
Take the maximum actual adjusted label in each bin. The labels span
at most $\sigma$ and the two common known domains have log gaps
$O(\sigma)$ from every corresponding support. For $i\le l$ all
points of $S_i$ have hit fraction $O(1/(qw^2))$ into $T_l$ and
conversely, by the open trim. The target forms in bin $l$ obey the
same bound into $S_i$, and the target points in bin $i$ into $T_l$.
The targets themselves need not be in the coarse domains.

At dimension $j$ let $U,V$ be the current known domains. Use the
[singleton projection](balanced-projections.md#reducing-one-side) with
one center for all bins. Choose its vector dimension as
$$
 m=\max\{0,\lfloor j-\log_q|U|-1/4\rfloor\}.
$$
For $m=0$ skip the step. Otherwise $|U|q^{m-j}\le q^{-1/4}$ and
$|T_l|q^{-m}\ge q^{5/4-o(1)}$ for every $l$, by the product sizes,
$U\supseteq S_l$ and $K=o(\sigma)$. Also $j-m\ge2$. Keep
singleton fibers of all of $U$ outside the center and cut $V,T_l$
by its annihilator. With a uniform center, for each fixed first point
the singleton loss probability is $O(q^{-1/4})$. Cut counts are
within $1\%$ of their predicted sizes simultaneously with probability
$1-o(1)$ by the variance estimate of degree propagation.

For fixed $s\in S_i$ and $l\ge i$, the hit count on the cut of
$T_l$ has mean at most $C|T_l|q^{-m}/(qw^2)$ and variance at most
its mean. Discard $s$ privately if any such count exceeds twice
this bound. By Chebyshev, the failure probability for one test
is $O(w^2 q^{-1/4+o(1)})$. Summing over $l$, averaging over $S_i$
and using Markov and a union bound over $i$ gives a center losing
at most $.01$ of any first support in total. Reverse hit counts
can only decrease. Thus ordered sparsity holds with a changed
absolute constant. The label becomes $b_i-m\sigma$ and remains
in $[\sigma,(j-m)\sigma]$ by the cut size estimate.
Send a basis of the center. Both log gaps increase by at most $O(1)$.

The resulting second log sizes in base $q$ are bounded by
$O(1)$ since $j-m\le \log_q|U|+5/4$ and the gaps were
$O(\sigma)$. This holds also for the skipped step. Reverse the
list and exchange sides, reflecting labels about $(j-m+1)\sigma/2$,
and repeat once. Both sizes in base-$q$ logs are now bounded.
The product relation forces the remaining dimension to lie
between two and an absolute constant. Reverse back.

## Bounded dimension and the two returns

Call the bounded dimension $j$. We need caps covering at least $.7$
of both supports in each bin, with sizes at most $e^{O(K)}$ times
the respective sizes. Start in the full two systems, bisect
$[\sigma,j\sigma]$ to widths between $K/2$ and $K$, and stop
earlier on intervals of width $G$ at distance at least $C_j(G+P)$
from $(\sigma/2)\mathbb Z$. Use Davis's ordered estimate there
with $\lambda=w$. More explicitly, for a stopped separated interval
$[a,a+G]$ with $p'$ bins, the two incoming domains have log sizes
at most $(j+1)\sigma-a+O(K)$ and $a+G+O(K)$. Intersect the supports
with them, requiring $.95$ retention. These inputs satisfy the
size, ordering and incidence hypotheses of the estimate with
$p'\le\sigma^2$, $P=o(\sigma)$ and relative incidence $O(1/w)$
in units of $1/q$. It gives $.8$ coverage at cost $O_j(qP(G+p'P))$.
At the minimum width use the incoming domains themselves.

To enforce the incoming sizes when passing to a nonempty child,
use the first bin's pair for the second cap and the last bin's
pair for the first cap. At these calls intersect with the parent
domains and apply [degree propagation](drop-path.md) in the bounded
dimension for $O_j(qP(G+K))$ at parent width $G$. This gives the
indicated size bounds independently of the parent slack. Equal-bin
tests are valid because the two supports already come from strictly
ordered donors. Each imposed test therefore has pointwise error at
most $\sigma^{-100}$ on the affected supports. Condition on previous
successes, sum the errors over the tests, and apply Markov and a
union bound over the supports as in SI. Along with the ordered
estimate's $O_j(\sigma^{-90})$ failure probabilities this costs at
most $O(\sigma^{-80})$ in failure per band, since there are
$O_j(\sigma/K)$ nodes even in the complete tree.

As in [Davis §4](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/ordered/),
only $O_j(1+P/G)$ intervals split at width $G$. Their total width
is $O_j(\sigma+P(1+\log w))=O_j(\sigma)$ since $K\le\sigma/w^{12}$.
The stopped intervals have disjoint interiors. Hence the whole cost is
$O(qP(\sigma+pP))=O(qKw^2\sigma)$, with an absolute constant
by the dimension bound.

Undo each nontrivial projection in reverse order in its own orientation.
Lift the first caps via the singleton fibers of the known domain.
Each lifted cap covers at least $.7\cdot .99$ of its original
first support and has size at most $e^{O(K)}$ times that size.
Recover the other side and refresh the first by the following
two traversals, using the parent supports.

* Visit the bins in forward order. Start with the parent second domain
  and validate into it from the lifted cap intersected with $S_i$.
  Save the new domain as second cap and use it as current domain
  for the next bin. Its log size is at most $b_i+O(K)$.
* Visit the bins backwards. Start with the parent first domain.
  Validate from the saved second cap intersected with $T_i$,
  shrinking the first domain to log size at most
  $(j_{\rm parent}+1)\sigma-b_i+O(K)$ at bin $i$.

Here labels refer to the parent in the current orientation. Use SI's
fresh validation with a fixed positive source fraction in place of
$.9$. Each test starts with at least $.95$ of the target support,
using the same pointwise error argument on the previous tests.
The source restriction changes the ordered sparsity by only a constant.
Thus coverage above $.7$ is restored and the size ratios are $e^{O(K)}$.
In either traversal the first log gap is $O(\sigma)$, subsequent gaps
are bounded by consecutive label differences plus $O(K)$, and
$Y\le K$. Hence the combined cost is $O(qK(\sigma+pK))$.
The argument also works if one or both projections were skipped.

Finally repeat these traversals in the original dimension, with the
same restricted supports but starting both receiving domains from
the **full spaces**. The first gap is now $O(d\sigma)$ and the cost
is $O(qKd\sigma)$ per band. The pointwise estimates apply to the
original targets since they are sparse into the corresponding ordered
supports, independently of whether they belong to any coarse domain.
All validation samples are sent by public proposals within known caps,
as in SI. Center costs and metadata are polynomial in $\sigma$ and
negligible. These traversals use the final caps on targets only,
so no projected target assumptions enter. Mixing gives the required
per-slot log bound $d\sigma+O(K)$.

## Revised refresh

Take $\kappa=d^2Yw^{20}$ throughout short batches. The only change in
the tests is the open-band procedure above. Middle integer bands have
one fine call each at gaps $O(\sigma)$, then full-space validation,
hence cost $O(qP d\sigma+qKd^2\sigma)$ in total. Together all fine
sparse tests cost $O(qKw^2 d^2\sigma)$. The message now satisfies
$$
 \Lambda'/n_*=
 O\left(d+\frac{Kw^2d^2+d^2(d+Y)(1+\log d)w^2}{\kappa}\right)
 =O(d)+O(C_0D/w^{18}),
$$
since $(d+Y)(1+\log d)=O(dY)$ for $2\le d\le\sqrt\sigma$.
We still have $d^2\sigma/\kappa=\sigma/(Y w^{20})$, and the
scan, block and exposure charges in short batches hold verbatim.
There are no extra block deletions. The number of representatives
per pass is at most $\sigma^4$ and the stated polynomial probability
losses sum to $o(1)$ over all bands and rounds. Thus the same
iteration and entropy contradiction apply. Take a prime between
$t/(4k^2Y_t w^{20}\log t)$ and $t/(2k^2Y_t w^{20}\log t)$,
where $Y_t=\log\log t$, and let $w$ diverge arbitrarily slowly
as in short batches. This proves (1).
