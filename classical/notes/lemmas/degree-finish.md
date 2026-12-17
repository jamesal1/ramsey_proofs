# Finishing the clock by tracking surviving degrees

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Shared clock](shared-clock.md) · [Weighted version](weighted-clock.md) · [Row comparison](degree-profile.md)

**Mathematical draft outside Lean.** Starting clean, a small increase
in deletion rate pays for degree fluctuations over the last interval.
Track a vertex under the law in which it survives random deletions.
This controls the relative order lost to trimming without a union
bound over vertices.

## Claim and proof flow

Let $L=\log t$, $\ell=\log L$, $H\ge L^{100}$, $p=H/t$,
$A=t/H^2\ge C_0L$ and $B=\min(A,\sqrt H/L^2)$. Use $B$ in
place of $A$ for active ranks in the weighted clock. Set
$$
 U=\min\{H,p^{-1/2}L^{-10},(A^2/p)^{1/3}L^{-10}\},
 \quad \sigma=L^{-5}\sqrt{U/H},\qquad
 f=\tfrac12\log(H/U)+400\ell .
$$
Use $q=(H-f)/t$ on the unswitched run. Under the
[local hypotheses](shared-clock.md#the-local-goal) with
$2\le D\le H-f$, an avoiding graph has no clean unswitched
state of future alarm risk at most $\rho_1$ with
$$
 U-q\le u_s\le U,\qquad \sigma\le y_s\le4 .
$$
Cleanliness means the closed degree cap at $q$. Include the
following option in the risk experiment. At this time, in
place of the usual downward switch, raise the rate to
$Q=q(1+1/U)$ until the terminal clock $L^9\le u\le L^9+1$.
No link changes are permitted on this branch. Use ordinary flags
and trim sequentially when a closed degree exceeds $QN$.
Control order first, then discarded mass, then the terminal budget.

### Adding the option

The clock decreases by the current rate at each selection and the
order references stay continuous. After the increase
$Q\alpha\le u-f+1$ since $(u_s-f)/U\le1$. At every active rank
$s$ we have $s/U\ll1/\sqrt{UL}$ and
$s|\log(p/Q)|\ll sL/H+s/U=o(1)$ on this branch.
Thus all link and upper-test comparisons persist. For the
[coarse restart](shared-clock.md#uniform-tests-and-the-cost-of-one-alarm)
we still have $Q\alpha\le u$ and $Q\asymp p$. The list reference
is $N_0e^{u-H}p^s$ on both sides. The
[predictable-rate calculation](one-rate-switch.md#one-permitted-change)
uses only that the rate is known before the move and comparable
with $p$. Its block sums change by at most absolute factors.
The ordinary flags are included in the weighted experiment.
The order and weight alarms retain the same bounds, increasing
$C_0$ if needed. This adds a choice within the proof for an
arbitrary policy, so no union over change times is needed.

The test error throughout this branch satisfies
$$
 e(u)\ll L/B+L^{3/2}/\sqrt u,\qquad
 Q^2\sum_{\rm steps} e(u)^2\ll Q(UL^2/B^2+L^4)
       =o(1/(U^2L^3)).                                      \tag{1}
$$
Use $pU^2\le L^{-20}$, $pU^3/A^2\le L^{-30}$ and $U\le H$
for the other branch of $B$. Also $U\le t^{1/3}$.

### Order and deterministic losses

Let $N_s$ denote order at the change, $R_j=N_s(1-Q)^j$ after
$j$ further selections. Stop at an alarm, when $N/R_j$ leaves
$[1/2,2]$, or when cumulative mass of high-degree trims, each
divided by the reference at removal, exceeds $t^{-.4}$.
Check also during sequential cleanup. Until stopping,
$R_j/(N_s e^{-jQ})=1+O(QU)$, so $y\ge\sigma/3\gg t^{-.27}$
and $y\le9$. All orders exceed every power of $t$. Charge
any simultaneous original floor exit to the order exit.

At a clean selection let $R_{\rm all}$ be the randomly deleted
fraction using virtual ordinary flags even for the low-degree
vertices about to be forced out. For closed fraction $a_z\le Q$
the flag probability on surviving the pivot is $(Q-a_z)/(1-a_z)$.
Thus $\mathbb E R_{\rm all}=Q$. Conditional on the pivot its
mean is at most $3Q$ by cleanliness. Independent flags and
the atom bound make $R_{\rm all}>4Q$ have probability smaller
than any power of $t$. Forced deletions cost $O(t^{-5})$ per
step by the two-sided test. Using the virtual flags and then
deleting any remaining forced vertices gives exactly the
prescribed outcome.

The centered truncated fractions $\min(R_{\rm all},4Q)$ have
accumulated variance $O(QU)$ with negligible truncation bias.
The stopped sum deviates by $.1$ with probability $o(1)$ by the
second moment bound. Expanding $\log(1-R_{\rm all})$ costs
$O(QU)$, and the log loss from trims through the stopping step
is at most $3t^{-.4}+o(1)$ since each normalized atom is
negligible. Hence an order exit has probability $o(1)$.

### One surviving vertex

Fix a vertex $x$ present at the change. Until it is trimmed,
forced out, or the run stops, use the law conditional at **each
selection** on $x$ surviving its pivot deletion and virtual flag.
Stop tracking before any selection forcing out $x$. This change
of law has normalization $1-Q$ at every selection. In these
steps $x$ has closed neighborhood $S$ of mass at least
$(1-Ce)QN\ge QN/2$. Let $R_x$ be the randomly deleted fraction
of $S$ under the virtual convention above. Under the original
single-step law,
$$
 \mathbb E R_x=Q,\qquad
 \mathbb E(R_x-Q)^2\ll Q^2 e^2+t^{-5}.                       \tag{2}
$$
The pivot hits $S$ in fraction $Q(1+O(e))$ outside
pivot mass $O(t^{-5})$ by the two-sided cross test on this
**fixed** set (its relative mass exceeds $t^{-2}$).
This uses the same equal-mass argument as for
[weighted codegrees](weighted-clock.md#static-tests).
The closed center adds a negligible atom. The expected extra
flags in $S$ conditional on the pivot cost $O(Qe+t^{-5})$.
Outside the exceptional low-degree vertices each costs $O(Qe)$,
and the others cost at most $2Q$ on relative mass $O(t^{-5}/Q)$
inside $S$. Conditional variance is negligible by independent
flags. The same proof with the full set gives (2) for $R_{\rm all}$.

Under the survival law the second moments about $Q$ grow by
at most $(1-Q)^{-1}$. The shift of either mean is $O(Q^2+t^{-5})$.
Indeed on failure for $x$, of probability $Q$, the expected
deleted fraction given the pivot and the flag of $x$ is $O(Q)$
off the same exceptional pivot mass, since fixing one flag
changes the fraction by at most a negligible atom. On exceptional
pivots use one. Subtract this contribution from the original
mean and divide by $1-Q$.

For the closed degree divided by total mass, the change of its
logarithm at random deletion, when $R_{\rm all}\le4Q$, is at most
$$
 X=\min(R_{\rm all},4Q)-R_x+20Q^2 .
$$
Use $\log(1-R_x)\le-R_x$. Forced removals and trims add at
most $O(t^{-4}+t^{-.4})$ in total to the upper bound for the
log ratio since they cannot increase its numerator.
Under the survival law any truncation is negligible by the
one-step probability bound divided by $1-Q$. The sum of
conditional means of $X$ is at most $O(QU+t^{-4})=o(1/U)$,
and the sum of conditional variances is $o(1/(U^2L^3))$ by
(1) and (2). The centered increments are bounded **above**
by $6Q$. For a centered increment $Z\le6Q$ use
$e^{\lambda Z}\le1+\lambda Z+2\lambda^2 Z^2$ when
$6\lambda Q\le1$. Taking $\lambda=100LU$ and stopping at
the first crossing of $1/(2U)$ gives probability at most
$\exp(-50L+o(1))$ by iterating conditional expectations.
Since $U\le t^{1/3}$ and $\log(Q/q)=\log(1+1/U)$, a high-degree
trim of $x$ requires this crossing, up to the negligible
truncation event. This applies to a trim during cleanup as well.

For each path trimmed at selection count $j$, its original
probability up to that trim is $(1-Q)^j$ times the probability
under the survival law. This cancels the factor in $1/R_j$.
Mass is unchanged while alive under ordinary flags. Thus the
expected total normalized trim charge is at most
$$
 \sum_{x\ {\rm initially\ present}}(b_x/N_s)t^{-30}=t^{-30}
$$
where $b_x$ is initial mass at the change. Markov's inequality
excludes the charge exit with probability $1-o(1)$.

### Terminal contradiction

The initial risk bound pays for alarms, so some path reaches
a clean terminal state with $y\ge\sigma/3$. Apply the
[terminal sampling argument](weighted-clock.md#extending-to-the-full-shared-clock)
with $K=\exp(d+10)$, $d=O(\ell)$ as in the profile proof,
$\widehat q=Q(1+t^{-1})$ and $a_*=-\log\sigma+\log K+4$.
We have $\log K\le20\ell$ eventually for the stated geometric
depth. Then $\log(\widehat q\widehat N)\ge u-a_*$ since
$qN_0\ge e^H$. The upper bound $u+2L$ follows from $D\ge2$.
The rank-two cap gives codegree ratio at most
$t^{-1/2+o(1)}/\sigma\le t^{-1/5}$, the triangle input follows
by the weighted test, and $t^{-1}\le\widehat q\le t^{-1/2}$.
Finally $\widehat q\alpha\le u-f+1+o(1)$ and
$f\ge a_*+24\log(u+2L)+3$. Hence
split_finish
excludes this state. This proves the claim.
