# The full iid window through the first field switch

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. [Comparison](../targets/growing-flags.md#beyond-the-full-first-moment).
Use the [matching count](saturation-window.md), abbreviated MC,
and the [explicit prefactor proof](explicit-prefactor.md), abbreviated EP.
Take a fixed prime power $q>2$ and $t/k\to r=u+\delta$,
$0<\delta\le .15$, with $\alpha=1-1/q$, $\lambda=-\log_q\alpha$
and $u=1/\lambda$. Logs are base $q$.

For the iid nonincident list the threshold is $(1+o(1))N_0$
with $N_0$ as in MC (1). Moreover if $\binom Nt P_*\to\theta$
for $0<\theta<\infty$ with $P_*$ from MC (2), the full count of
independent $t$-sets tends in law to $\mathrm{Poisson}(\theta)$.
This extends both directions of the multiplicative result through
the binary to ternary switch. The Ramsey consequence with deletion
is EP (1).

## The matching supports

EP proves absence below the threshold and gives the upper bound
$(1+o(1))P_*$ on the probability at specified positions after
excluding negligible events as stated there. To prove the other
direction take $N\asymp N_0$. Use the matching supports of MC (5),
writing $d=(t-uk)/3$ and imposing $|b_i-d|\le\sqrt d$.
Their weight is $(1-o(1))P_*$ by the series calculation there.
In each reading order all repetitions occur within the first
$3d<.168k$ positions and at rank at most $1.02d$.
Use $D=\lfloor .168k\rfloor$ at each end and let
$$
 n=t-b_1-b_2=uk+d+o(k),\qquad
 a=\lfloor 2n/3\rfloor,\qquad m=n-a.
$$

Use $a$ prefix and $m$ suffix representatives in the
[split-list law](suffix-enumerator.md#testing-many-sets-against-the-suffix)
and insert the repeats as in MC. The size assumptions hold strictly
since $a/k\to 2(u+\delta/3)/3<u$. The final prefix domain has
size at least $q^{.30k}$ eventually. Consequently we can require
the last $D-b_2$ suffix form representatives to be independent
at probability cost $o(1)$ by the sequential span bound. Likewise
the first $D-b_1$ prefix points are independent with high probability.
As in MC we require the subset estimates on canonical forms, and
rank independence on all subsets of at most $c_0 k$ forms for a
sufficiently small fixed $c_0>0$. Each support has iid probability
$(1+o(1))W$ for its own matching weight $W$ from MC (3), with
the constructed law uniformly within a factor $1+o(1)$ of iid
conditioned on that support. Indeed each inserted coordinate is
tested on an independent list. The supports are disjoint because
the equalities at each end recover the matching. Their union has
iid probability $P=(1+o(1))P_*$.

## Marginals

Fix $\ell$ positions with $1\le\ell<t$. In each matching use
$p,z$ touched prefix and suffix representatives, $e,f$ of them
fully prescribed pairs, $v=p-e$, $w=z-f$, $h=e+f$. Thus
$\ell=2h+v+w$. Put
$$
 B=t/2-3d^2/t,\qquad \log N_0=\lambda B+O(\log k).
$$
We bound density on these positions relative to the iid pair law.
For each touched pair keep a single prescribed copy as canonical,
using the first in reading order if both are present. If only the
second is present, its prescribed opposite coordinate can replace
the first as in MC. The extra cost in units of $\lambda$ is at
most $1.02d+O(1)$ per substitution.
 Indeed for a prefix
form ignore its constraints on hidden points, leaving only its
own sampling cost at rank at most $1.02d$ in place of a
nonnegative canonical charge. For a suffix point bound its
denominator the same way, leaving the form unchanged. For each
fully prescribed pair pay the exact additional density
$Q\alpha^{-(r_l-1)}$.

**When $p+z\le a$.** Use the [split-list marginal bound](suffix-enumerator.md#marginal-bounds-with-slack)
with all selected suffix form tests against hidden prefix points.
The log density for an individual matching is at most
$$
 kh+\lambda\left[
 \frac{p^2}{2}+pz+mw-\frac{w^2}{2}
 +1.02d(e+2f)+1.02d(v+w)
 \right]+O_q(\ell).                                           \tag{1}
$$
Indeed the selected canonical prefix forms cost at most $p^2/2$
after removing the hidden tests, and suffix forms cost $pz$.
The $w$ singleton suffix points have canonical charge bounded by
the largest $w$ indices, while both points at each fully selected
suffix pair have rank at most $1.02d$. The substitution allowance
above suffices even if all singleton copies were substituted.
The constant multiplier per hidden prefix point costs $O_q(k)$
only when $\ell>c_0k$, and otherwise small-subset independence
makes its total log cost $o(1)$.

The part of the bracket involving only pairs is at most
$2.55dh$, since $e,f\le1.01d$ and $ef\le1.01dh/2$. The other
terms, for $b=v+w\le a$, are at most
$$
 b^2/2-w^2+mw+3.04db
 \le (3n/8+3.04d+O(1))b.
$$
For $b\le m/2$ maximize at $w=b$. Otherwise divide by $b$
and bound by $b/2+m^2/(4b)$ before the linear term. This is
convex on $[m/2,a]$ so use the endpoints.

Since $d/k\to\delta/3\le.05$ and $u>2.7$,
$2B-uk=3d-6d^2/t>2.8d$ and $B\ge n/2-o(k)$.
Thus (1) is at most $(\log N_0-c k)\ell$ for a fixed $c>0$.
This bound is preserved by mixing over matchings.

**When $p+z>a$.** Put $j=t-\ell$, $j'=n-p-z$.
There are $j-j'$ incomplete pairs, including those with neither
position selected. Comparing the marginal log density of this
matching with $\log(1/W)$, the saving is at least
$$
 \lambda\left((n-1)/2+(a-m)/2\right)j'
 +(\log Q-1.02\lambda d)(j-j')-O_q(j)-o(1).                  \tag{2}
$$
Indeed the split-list slack in this case is at least
$(a-m)j'/2$. The hidden prefix multiplier costs $O_q(j')$
and each incomplete pair saves at least the factor $Q$ before
substitution costs. Both coefficients in (2) exceed
$\log N_0$ by $\Omega_q(k)$, since $B\le n/2+d+o(k)$,
$(a-m)/2=n/6+O(1)$ and $\lambda B/k\le .528+o(1)$.

For fixed prescribed labels the number of compatible matchings
is at most $(t+1)^j$. At either end two visible equal labels
must be matched and no other two visible positions there can
be matched. Each hidden position can specify its partner or
declare itself single. Thus multiplying by the weight
$(1+o(1))W/P$ of each matching in the mixture cancels $1/W$
in (2). The density contribution from this case is at most
$$
 P^{-1}q^{-(\log N_0+c k)j}
$$
after decreasing $c$ to absorb the choice count. This avoids a
loss depending on the total number of matchings when $j$ is small.

## Summation

Take two uniform $t$-sets of stream positions. For a given overlap
bound one normalized support marginal by the sum of the two bounds
above, and integrate the other to one. If $\binom Nt P$ stays
bounded below, the total normalized proper nonempty overlap
contribution is at most
$$
 \sum_{\ell\ge1}(t^2N_0q^{-ck}/N)^\ell+
 \frac1{\binom Nt P}\sum_{j\ge1}(tNq^{-ck}/N_0)^j=o(1).
$$
This follows from the overlap probabilities in MC and is valid
even when the two matchings use different cases of the estimate.
Thus existence follows when the mean diverges, and the support
count has the stated Poisson limit for finite positive limiting
mean by the [disjoint-set argument](suffix-enumerator.md#a-poisson-window).

To pass to the full count in that window, the supports already
satisfy the local rank estimates of EP for $m_i=0$, since their
independent representatives occur at most twice. No restriction
for positive minor counts is needed on them. EP's excluded middle
patterns have negligible expected count. Thus the upper estimate
$(1+o(1))P_*$ on local witnesses and $P\sim P_*$ leave an expected
$o(1)$ additional local witnesses. The remaining exceptions have
probability $o(1)$ by EP. This proves the full-count assertion.
