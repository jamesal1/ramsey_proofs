# A linear dimension factor in exposure and direct mutual tests

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft.
[Slow incident geometry](slow-incident-geometry.md) (SI) ·
[Projection cost](slow-projection-cost.md) (PC) ·
[Small domain projections](balanced-projections.md).

Use SI's incident graph, notation and two coupled passes. Suppose
$2\le d\le\sqrt{\sigma}$, $\sigma=\log q$, $Y=\log\sigma$,
$H=(d+1)\sigma$, $J=d\sigma$, $\kappa=d^2Y^{15}$ and
$n_*=\lceil q\sigma\kappa\rceil$. Take
$$
 Y^3\le K\le C\sigma Y^{-13},\qquad P=KY^3,\qquad
 T_0=\lceil qKdY^6\rceil,\qquad M=4T_0 .
$$
Work just after PC's cumulative scan and class assignment, grouping
high slots by forward rank only. Suppose the expected joint deficit
from $J+O(1)$ per remaining slot sums to $O(n_*D)$ with $D/K=O(Y^{-2})$.
Assume that domains covering $.9$ of the hidden supports with
log gaps $O(\sigma)$ are supplied for the fine roots as in PC §4
after any intermediate block deletions, before fresh tables.
The geometric calls retain the [fixed-dimensional inputs](sparse-pair-input.md).

Then, excluding the cost of supplying these domains and the scan,
the exposure and fine tests lose $O(n_*/Y^2)$ positions in expectation
and return slot domains of size at most $e^{J+O(K)}$ at cost
$$
 O\big(n_*\log(d+1)+q d^2\sigma(d+Y+K)+qP d\sigma Y\big)
 \tag{1}
$$
nats. The supplied domains are used only for the open bands and
middle integer sparse pairs.

## One power of the core threshold

Keep the SI trims for heavy flags and bad endpoints, including marginal
atom bounds. Use the original conditional laws given the current history
for all core tests. Put $\rho=.01/(d+1)$ as in SI. For an earlier good
point $a$ and a later good form $y$, let $b,c$ be the respective
partners, independent conditional on $a,y$ in the product test.
Let $V=V_i(a)$ and $U=U_j(y)$ be SI's cores. If
$$
 \Pr(c\not\perp b\mid a,y)\le .01\rho,                         \tag{2}
$$
at least $.99$ of the conditional $b$-mass has
$\Pr(c\not\perp b\mid y,b)\le\rho$, so lies in $U^\perp$ by definition
of $U$. The same argument places at least $.99$ of the conditional
$c$-mass in $V^\perp$. Each core contains at least $.99$ of its own
mass by the basis argument. Each conditional heavy mass is at most
$.02$. Thus $V\cap U^\perp$ and $U\cap V^\perp$ each contain at
least $.96$ of the respective laws on nonheavy flags.

In the band about $r\sigma$ these intersections must have dimensions
at least $r$ and $d+1-r$ by the same counts as in SI. For example
the first needs at least $c e^{-2K}e^{u_i}/q$ partners, while an
$(r-1)$-space contains at most $2q^{r-2}$ points (none for rank zero).
The dual count uses $H-u_j$ in place of $u_i$. The bounds force
$V=U^\perp$ and $\dim V=r$. In the open band immediately below
$r\sigma$ the bounds become $r,d+2-r$, contradicting orthogonality.
Thus the open exclusion and integer color test hold at threshold
$.01\rho$ in place of $\rho^2$.

## Exposure

Use SI §2's deterministic round from averaging with the new $T_0,M$.
In open bands trim at incidence $Y^{-6}/q$ into each applicable good
marginal in the band. As in SI the expected maximum of conditional
conflicts against the representatives is bounded by $I_v$. For each
good first point choose the later representative maximizing good hit
mass. Conditional on that first point and any good hit, (2) fails.
Integrating yields loss $O(qdY^6 I_v)$, and the dual argument is
identical. For integer and high targets require individual conflict
at most $1/(qdY^4)$ against each applicable original representative
law, costing $O(qdY^4 I_v)$ by the union probability.

Require retained probability at least $.9$ in each pass and
$qI_i\le d^{-1}Y^{-4}$ for a usable representative in each pass.
The SI information sum with the $1/M$ factor on representatives
before block selection pays $O(n_*D/K)$ for trimming and unusable
blocks, including both passes. The number of representatives
is at most $\sigma^3$. Even dropping $O((d+d\sigma/K)Y)$ blocks
for incomplete classes, endpoints, grid boundaries and intermediate
choices costs a fraction
$$
 O\left(\frac{M(d+d\sigma/K)Y}{n_*}\right)=O(Y^{-8}).
$$

## Direct mutual test

In each high group take the earliest usable donor. In middle integer
bands take the earliest and latest, reversing order and exchanging
endpoints for the latter. At $r=1$ use only the earliest and at
$r=d$ only the latest. Drop the selected blocks. In each relevant
pass write $P$ temporarily for the normalized retained donor law.
Write $p(y)=\Pr_P(a\perp y)$, $r_0(x)=\Pr_P(x\perp b)$ and
$m(x,y)=\Pr_P(a\perp y,x\perp b)$ for target $(x,y)$.
Use a small fixed $c_0>0$ as in SI. The individual conflict test
implies $m\ge c_0/(2q)$ whenever $p\ge c_0/q$.

Let $\tau=q^{-4/5}$. Apart from negligible mass we can demand
$p,r_0\le\tau$. Indeed if $B_1,B_2$ denote the donor point and
target form atom bounds, then $B_1 B_2\le e^{-H+O(K)}$ for an
integer band by $|u_i-u_j|\le20K$. For high groups we have
$B_1 B_2\le e^{-H-\sigma+O(K)}$ since the donor reverse rank
plus the common forward rank is at least $d+2$. Both bounds hold
also with endpoint roles interchanged, using the target's own
reverse rank for high groups. Variance gives exceptional target
mass $O(q^{d-1}B_1B_2/\tau^2)$ for the large rate, using the
unnormalized retained target law. For high groups it gives
$O(q^{d+1}B_1B_2)$ for $p<c_0/q$, also exponentially small in
$\sigma$. Sum these estimates over all potential representatives
in both passes before any selection using both histories. This
costs only a polynomial factor in $\sigma$.

Send $h=\lceil C q(d+Y)\rceil$ raw independent samples from $P$.
Pass a flag if both empirical marginal rates are at most $2\tau$
and the empirical mutual rate is at least $c_0/(4q)$. For each
indicated target Chernoff gives failure $O(\sigma^{-100})$ by
choosing $C$ large. Except with probability $O(q^{-4})$, no flag
passes with $p$ or $r_0$ above $3\tau$, or with $m<q^{-3/2}$.
For the latter use the upper tail $e^{-\Omega(C(d+Y)\sigma)}$
over all flags.

To bound the cap more tightly, for $z\ge q^{-1/2}$ the number of
flags with $p,r_0\le3\tau$ and $m\ge z/q$ is at most
$$
 C' e^{J+K} z^{-2}.
$$
Indeed the centering terms in the [tensor bound](incident-law-compression.md#1-covariance-and-the-last-scan)
are $O(q^{-9/5})$, and the donor maximum flag atom is
$O(e^{-J+K})$. Count $qm\ge z_0$ directly for a small fixed
$z_0>0$. In dyads $z\le qm<2z$ below this, the passing probability
is at most $(8ez/c_0)^{h c_0/(4q)}$. Choose $z_0<c_0/(16e)$.
Multiplying the size bounds by these probabilities and summing
gives expected count $O(e^{J+K})$ over these eligible true rates.
Return empty on exceeding $e^{J+2K}$ flags, charging also the
previous exceptional event. Markov gives overflow probability
$O(e^{-K}+q^{-4})$. All raw rows cost $O(q d^2\sigma(d+Y))$
nats. This settles high groups and all integer targets with a
large enough hit in at least one tested direction.

## Sparse tests

For each middle integer band use SI §3's two colors of core
labels on the first point marginal of the earlier donor and the
last form marginal of the later donor. Every label has mass at
most $O(e^K/q)$, since a core and its annihilator give at most
$4q^{d-1}$ flags and the conditional nonheavy mass in that
rectangle is at least $.97$ at a good endpoint. Random colors
therefore allow both restrictions to have mass at least a third.
Every incidence across the two selected colors violates (2).
The product incidence rate of the resulting normalized marginals
is $O(I_i/\rho)=O(Y^{-4}/q)$ by SI's vector information bound for
the two original donors. Sample the SI supports at scales
$q^{d+1-r}e^{-30K},q^r e^{-30K}$, using the original atom and
Chernoff estimates. Markov gives incidence fraction $O(Y^{-4}/q)$
with high constant probability. Every low-hit target in both
directions simultaneously has hit fraction at most $10c_0/q$
on both supports, as each mean support size is at least
$q^{2-o(1)}$. Apply the sparse-pair test and full-space revalidation
of PC §4 to these supports. Choose $c_0$ sufficiently small for
these pointwise guarantees. In the extreme integer bands use SI's
one-sided raw validation from uniform proposals for $O(qd\sigma K)$
nats.

Open bands follow SI §3, with incidence cutoffs $Y^{-6}/q$ and
bisection as there. In both applications use the
[small-domain estimate](balanced-projections.md) at the roots and
descendants. The root log gaps are $O(\sigma)$ by hypothesis.
After fresh full-space revalidation at all roots for $O(q d^2\sigma K)$
nats, descendants have gaps $O(G+K)$ within bands of width
$G\le O(\sigma)$. Thus all sparse calls cost $O(qP d\sigma Y)$
by summing widths over $O(Y)$ levels, with $O(d\sigma/K+d)$
calls. All support losses and pointwise failures are covered by
the same PC union bounds, since the numbers of calls and
representatives remain polynomial of degree at most four in
$\sigma$. The resulting flags have domains of size $e^{J+O(K)}$
by mixing. Class, pass, survival and test choices cost
$O(n_*\log(d+1))$ nats as in SI §4. Fix fresh public tables by
averaging the expected losses. This proves (1).

## A dimension-free alternative

One can further replace $.01\rho$ in (2) by a small absolute
constant, changing the integer color labels. This refinement is
independent of (1).

At good $a,y$ use the conditional partner laws normalized separately
on nonheavy flags. Denote their product coordinates by $b,c$.
Their maximum atoms are at most
$$
 C e^{2K}q\, e^{-u_i},\qquad C e^{2K}q\, e^{u_j-H},
$$
respectively, by the marginal lower thresholds. Take a fixed small
$\delta$, say $.001$. Suppose $\Pr(b\not\perp c)\le\delta$.
It suffices that the original conditional conflict be at most
$\delta/2$, since both normalizations retain at least $.98$.
We show that this is impossible in an open band and forces a
unique complementary pair carrying at least $.9$ of each law in
the integer band.

Write $m_V=\Pr(b\in V)$ and $n_V=\Pr(c\in V^\perp)$ for vector
$r$-spaces $V$, with $r$ as in (2). The atom bounds imply

* any $(r-1)$-space has $b$-mass $O(e^{-8K})$ and any
  $(d-r)$-space has $c$-mass $O(q^{-1}e^{12K})$,
* in the open band $n_V=O(e^{-8K})$ for every $V$.

Indeed in that band $(r-1)\sigma+10K<u_i,u_j<r\sigma-10K$,
and in the integer band $|u_i-r\sigma|,|u_j-r\sigma|\le10K$.

Draw $r$ iid copies of $b$, independently of $c$. The expected
common annihilating mass after $s$ draws is
$$
 F_s=\mathbb E_c \Pr_b(b\perp c)^s,\qquad F_0=1.
$$
By log-convexity $F_s/F_{s-1}\ge F_1\ge1-\delta$. The contribution
to $F_r$ from linearly dependent draws is $o(F_r)$. In fact at
draw $j$ the probability of landing in the previous span is at
most $C e^{-8K}q^{j-r}$ by the same atom bound. Drop the remaining
tests after this happens and charge at most
$$
 \sum_{j=1}^r C e^{-8K}q^{j-r} F_{j-1}
 \le C e^{-8K} F_r\sum_{h=0}^{r-1} q^{-h}(1-\delta)^{-h-1}
 =o(F_r).
$$
This relative estimate matters when $r$ is much larger than $K$.

For the independent draws let $V$ be their span. Discard outcomes
with $n_V<\delta F_r$, losing at most $\delta F_r$. The sum of
$n_V$ over all remaining candidate spaces is at most $1+o(1)$.
Indeed distinct annihilators have intersection mass at most
$\xi=Cq^{-1}e^{12K}$. If there are $h$ candidates and their masses
sum to $S$, the second moment of multiplicity gives
$$
 S^2\le S+h^2\xi\le S+S^2\xi/(\delta F_r)^2.
$$
Here $\xi=o(F_r^2)$ since $F_r\ge(1-\delta)^r$, $r\le\sqrt{\sigma}$
and $K=o(\sigma)$. Consequently
$$
 (1-\delta-o(1))F_r\le\sum_{V:\ n_V\ge\delta F_r}m_V^r n_V
 \le (1+o(1))\max_V m_V^r .
$$
Some $V$ therefore satisfies $m_V\ge1-3\delta$. For every
$c\notin V^\perp$, the compatible $b$ in $V$ lie in an
$(r-1)$-space of mass $o(1)$. Hence
$(1-n_V)(m_V-o(1))\le\delta$ and $n_V\ge1-2\delta$.
This excludes the open band. In the integer case both spaces
are individually unique at mass $.9$ by the intersection bounds.

In the integer color argument label each $a$ by its unique such
$V$ if one exists, and each $y$ by the annihilator of its unique
$(d+1-r)$-space of conditional mass at least $.9$ if one exists.
Give unmatched endpoints separate private labels. A labeled $a$
must annihilate its $V$, since otherwise compatibility would force
the mass there into an $(r-1)$-space. Dually a labeled $y$ belongs
to its $V$. Thus each space label has mass $O(e^K/q)$ by the
same rectangle count as before, with conditional nonheavy mass
at least $.9\cdot .98$. Private labels have mass
$O(e^{16K}/q)$ by the marginal atom caps. These bounds suffice
for the two-color argument, and a hit across different colors
now forces original conditional conflict above $\delta/2$.

For example, one may take $T_0=\lceil qK Y^6\rceil$,
$M=4T_0$, $qI_i\le Y^{-4}$ and individual conflict cutoffs
$1/(qY^4)$ in the fine tests. The open trimming then costs
$O(qY^6 I_v)$, and the two colored marginals have incidence rate
$O(I_i)=O(Y^{-4}/q)$. The representative count is still at most
$\sigma^3$ for the parameters here. Any separate intermediate
test using a stronger bound on $qI_i$ must still be checked
before changing the schedule.
