# The threshold and its prefactor across saturation

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. [Regime comparison](../targets/growing-flags.md#beyond-the-full-first-moment).
All logs use base $q$. Use the iid [nonincident list](nonbinary-threshold.md)
with fixed prime power $q>2$, $Q=(q^{k-1}-1)/(q-1)$,
$\alpha=1-1/q$, $\lambda=-\log\alpha$, $u=1/\lambda$.
At each position choose a uniform projective point and form pair
in dimension $k-2$ conditioned on nonzero evaluation. Join $i<j$
when the form at $j$ vanishes on the point at $i$. Put
$$
 \Delta=t-uk,\quad x=\max(\Delta,0),\quad
 w_j=(j+1)\alpha^j,\quad w_*=\lim_{b\to\infty}G_b^{1/b},\quad
 c_q'=1+\log((q-1)w_*).
$$
For some sufficiently small constant $\delta_q>0$ and
$|\Delta|\le\delta_q k$ the threshold for an independent $t$-set is
$$
 \boxed{N_0=\frac te\,\alpha^{-(t-1)/2+x^2/(3t)}
                    q^{-2c_q' x/(3t)}.} \tag{1}
$$
For every fixed $\epsilon>0$ absence holds with high probability below
$(1-\epsilon)N_0$ and existence above $(1+\epsilon)N_0$. Thus
$R(k,t)\ge(1-o(1))N_0$. For $\Delta/\sqrt k\to a$ the multiplier
on the ordinary threshold tends to $\alpha^{(\max(a,0))^2/(3u)}$.
Here $G_b$ is defined below. The exponent for positive fixed $\Delta/k$ agrees with
[rank and avoidance](post-saturation.md), here abbreviated RA.
The list thresholds concern the graph before deletions.

For the finer centering let
$$
 G_b=\sum_{\substack{j_1,\ldots,j_b\ge0\\ j_{i+1}\ge j_i-1}}\prod_{i=1}^b w_{j_i},
 \qquad G_0=1,
$$
$$
 P_*=\sum_{b_1,b_2\ge0} Q^{-b}
 \alpha^{\binom{t-b}2+\binom{b_1}2+\binom{b_2}2}
 G_{b_1}G_{b_2},\qquad b=b_1+b_2,                       \tag{2}
$$
using the polynomial definition of the binomial coefficient. If
$|\Delta|\to\infty$ and $\binom Nt P_*\to\theta\in(0,\infty)$,
the **full** count converges in law to $\operatorname{Poisson}(\theta)$.
This includes $\Delta\to+\infty$ arbitrarily slowly. We make no Poisson
claim for bounded $\Delta$. The quantity $P_*$ measures typical
witnesses. The unconditional first moment can include rare lists
with many witnesses.

## Weights of pairs

Fix the first and last $D=\lfloor Hk\rfloor$ positions, with small
fixed $H>0$ as in RA. Read the first points forward and the last forms
backward. Suppose each list consists of independent representatives
and repeated entries, with multiplicity at most two. In one end let
$b_i$ be the number of repeats, and $r_l$ the number of representatives
already seen when the $l$th repeat occurs. At that step there are
$r_l-l+1$ open representatives to repeat. The sequence of $r_l$ is
nondecreasing, with $l\le r_l\le D-b_i$.

For a fixed pair of such matchings define its weight
$$
 W=Q^{-b}\alpha^{\binom{t-b}2+\sum_{\rm repeats}(r_l-1)}.       \tag{3}
$$
Writing $j_l=r_l-l$, the constraint becomes $j_{l+1}\ge j_l-1$.
Summing (3) over matchings gives (2) with the end-length cutoffs
$r_l\le D-b_i$, which we omit for now.

The limit defining $w_*$ exists, since $G_{b+c}\le G_bG_c$ by
dropping the joining constraint and $1\le G_b\le(\sum_j w_j)^b$.
Indeed divide $b$ into blocks of any fixed length and a remainder
to get $w_*=\inf_{b\ge1}G_b^{1/b}$.
In particular the same definition determines a constant from finite
bounds. Restricting the sequences to end in state zero gives lower
bounds by concatenation. To see convergence of these lower bounds,
choose $J$ with $\sum_{j>J}w_j<1/2$. The weight of paths ending
above $J$ is at most $G_{b-1}/2\le G_b/2$ since prepending a zero
is always allowed. Append a decreasing path from
each remaining final state to zero and pad with zeros to length
$b+J$. This costs only a constant factor.

Dividing (2) by $\alpha^{\binom t2}$, the log of each summand becomes
$$
 (\lambda\Delta+c_q'+O(q^{-k}))b
 -\lambda(b_1^2+b_1b_2+b_2^2)+o(b)+O(1).                  \tag{4}
$$
The error here is uniform as $b\to\infty$. Completing the square
and summing the Gaussian tails gives
$$
 \log(P_*/\alpha^{\binom t2})
 =\lambda x^2/3+2c_q'x/3+o(1+x)+O(1).
$$
Indeed for $\Delta\to+\infty$ the maximizer before the error is at
$b_1=b_2=(\Delta+c_q'/\lambda)/3+o(1)$. Terms outside any fixed
relative neighborhood have negligible mass, using the linear bound
on $\log G_b$. Inside it the log errors are $o(x)$. For bounded
$x$ the sum is bounded, and for $\Delta\to-\infty$ the empty term
alone has relative mass $1-o(1)$. Thus $(t!/P_*)^{1/t}\sim N_0$.

For $\Delta\to+\infty$ write $d=\Delta/3$. We can restrict to
$$
 |b_i-d|\le .01d,\qquad \max j_l\le .01d,\qquad
 \sum j_l\le C_q d                                             \tag{5}
$$
at relative loss $o(1)$. For the maximum, prescribing a delay
$j_l$ costs at most $G_{l-1}w_{j_l}G_{b_i-l}$, so the exponential
tail of $w_j$ beats the $q^{o(d)}$ ratio overhead and all choices
of index. For the sum use $\sum_j w_j\alpha^{-j/2}<\infty$ and
take $C_q$ large. All repeats now occur in the first or last
$3d$ positions, fitting the end lengths for small enough $\delta_q$.
On this family $P_*/W\le q^{O_q(d^2)}$ by (4). For a sharper bound
$P_*/W\le q^{O_q(d)}$, impose also $|b_i-d|\le\sqrt d$.
The quadratic tail at this distance dominates the $o(d)$ log errors
in (4), so the further restriction costs $o(1)$ relative mass.

## Upper bound on the probability of typical witnesses

Throughout take $N\asymp N_0$. We discard the global exceptional
event of [RA's triples lemma](post-saturation.md#ranks-along-the-list),
since $N\le q^{.55k}$ for small enough $\delta_q$. In particular
for every quotient by a space of dimension $w\le D$, there are
at most $5w$ disjoint triples spanning at most one dimension in the
quotient, separately for points and forms. Only this condition
within each end list will be used.

We also discard paths violating [RA (4)](post-saturation.md#an-interior-estimate-independent-of-the-ends),
with expected number of such witnesses $q^{-\Omega_q(k^2)}$.
Use the finer regular threshold $\alpha+k^{-4}$ in place of
$\alpha+1/k$. This changes $O(k^2)$ variance factors to $O(k^8)$,
and the fourth-power Fourier denominator from $k^4$ to $k^{16}$.
Both changes affect only the $O(k\log k)$ remainder. To see the
uniform margin, the log cost per $k^2$ of a prescribed pattern
with $G$ regular steps is at least
$$
 t/k-u/2+\lambda(G/k-u)^2/2-o(1).
$$
At $G<(u-\gamma)k$ this saves $\lambda\gamma^2/2-o(1)$ over the
baseline $t/k-u/2$. Otherwise there are at most
$(\delta_q+\gamma)k$ stalls. Take $\delta_q,\gamma<H/8$, so each
middle step has at least $Hk/2$ regular steps on each side.
At a failure of the second condition of RA (4), take $a_0=\lambda H/3$.
The [quadruple estimate](ternary-improvement.md#an-energy-witness-for-any-fixed-field)
directly saves at least
$$
 (a_0/4)\big[(\nu u-2)a_0-\nu\gamma-\eta\big]-o(1),
 \qquad \nu=-\log((q^2-3q+3)/q^2).
$$
Fix $\gamma,\eta$ small enough that this is positive since $\nu u>2$.
The cost of summing over all positions and masks in these units is
$(t/k)\log N/k+o(1)=t/k-u/2+O_q(\delta_q^2)+o(1)$,
so both savings suffice after decreasing $\delta_q$.

For a prescribed index set, count only witnesses satisfying the
local consequences of these restrictions, without conditioning
on the rest of the stream. Use $h_i=D-b_i$ and $m_i,T_i$ from RA
for the two end lists. We sharpen the enumeration of a single end
of deficiency $b_i$ and minor parameter $m_i=m$.

Choose the chronological greedy basis, so that at each dependent
entry the rank $r_l$ is the number of preceding basis entries.
Each prescribed linear dependence on those entries costs $1/Q$
in probability. The internal tests at that end cost at most
$\alpha^{\binom{h_i}2+\sum_l(r_l-1)}$ in probability, using the
basis in each prefix and conditioning on the own evaluation.
For $m=0$ the coefficient choices and the sum of the repeat
weights are bounded exactly by $\alpha^{\binom{b_i}2}G_{b_i}$
as above. For $m>0$ the sum of the factors
$\alpha^{\sum_l(r_l-1)}$ over coefficient descriptions and rank
sequences is at most
$$
 \alpha^{\binom{b_i}2}q^{O_q(Dm)}.                             \tag{6}
$$
Here is the counting detail needed to avoid a $D\log D$ error.
Describe the two minors and the selected coefficient rows as in
RA, determining the subspace $W'$ of dimension at most $3m$
in greedy coordinates. This costs $q^{O_q(Dm)}$ choices.
Take a greedy basis of the projected coordinate axes modulo $W'$
in chronological order. All projected entries are zero or lie
in projected axis directions. At most $3m$ axes were rejected.
The triples bound applies since $\dim W'\le h_i\le D$.
Consequently the zero class, the directions arising only from
rejected axes, and the entries beyond two per direction together
cost $O(m)$ exceptional entries. Include the rejected basis entries
themselves among the exceptions, and retain at most one dependent
entry per accepted direction. This still costs $O(m)$ exceptions
since the corresponding basis entry is itself in that direction.
Mark the exceptional dependent indices and specify an arbitrary
row for each in $q^{O_q(Dm)}$ ways.

A nonexceptional dependent entry can only use an accepted direction
already introduced, since preceding projected axes span just the
preceding accepted axes. Hence $r_l\ge l-O(m)$ at all dependent
entries. At a nonexceptional entry at most $r_l-l+1+O(m)$ directions
are still available and each gives $q^{O_q(m)}$ coefficient choices
after lifting. For fixed exceptional data sum now over the ranks,
even dropping their monotonicity. At the $l$th entry,
$\sum_{r\ge l-Cm}(r-l+1+Cm)\alpha^{r-1}\le
\alpha^{l-1}q^{O_q(m)}$ for a suitable constant $C$.
This also bounds the cost with a prescribed exceptional row
up to the same factors. This proves (6).

For both ends jointly the remaining basis cross tests contribute
at most $(1+o(1))\alpha^{h_1h_2}$, as in RA. In fact for each fixed
coefficient description, expose both sets of basis entries first.
Retain independence of the first basis. Each fresh form of the
second basis must avoid it, a factor $\alpha^{h_1}/(1-q^{1-k})$.
Drop the second basis independence test for this bound alone.
Each remaining specified entry then costs at most $1/Q$. No sum
over avoidance fractions is needed, as their extra log costs
$T_i\ge c_q m_i$ from [RA (1)](post-saturation.md#two-disjoint-minors)
are uniform for each choice of $m_i$. Let $S$ be the number
of middle stalls and $L=t-2D-S$ the number of middle regular steps.
The middle contributes at most
$$
 (1+o(1))\alpha^{L(h_1+h_2)+\binom L2}
 q^{-L(T_1+T_2)} (C_q q^{-\eta k}/Q)^S.                     \tag{7}
$$
Indeed on a regular step after $g$ regular middle steps the point
avoids the last list with probability $\alpha^{h_2}q^{-T_2}/(1-q^{1-k})$.
The available form fraction before the step is at most
$\alpha^{h_1}q^{-T_1}(\alpha+k^{-4})^g/(1-q^{1-k})$.
On the step itself this drops by a further factor at most
$\alpha+k^{-4}$, canceled up to $1+O_q(k^{-4})$ by the own test.
The stall estimate is RA (4) times the bound on successful form
choice. All $o(1)$ factors here are uniform.

Since $L\ge uk/2$ and $T_i\ge c_q m_i$, the loss in (6) is absorbed
with $q^{-\Omega_q(k)(m_1+m_2)}$ to spare for sufficiently small $H$.
Relative to the summand in (2), the extra cost factor from $S$
stalls is at most
$$
 \binom tS (C_q q^{-\eta k}/Q)^S
 \alpha^{\binom{t-b-S}2-\binom{t-b}2}
 \le q^{-\eta k S/2}
$$
for small $\delta_q$, since the exponent gain from shortening the
binomial term is at most $\lambda t S$. Here we used
$h_1+h_2+L=t-b-S$ when combining the internal, cross and middle
tests. Thus summing over all $S,m_1,m_2,b_1,b_2$
gives at most $(1+o(1))P_*$ per prescribed set. The only leading
cases have $S=m_1=m_2=0$. This gives the absence half of (1) by
a union bound. In a bounded-mean window the same calculation will
control witnesses outside our second moment family in probability.

## Full densities and nearly full overlaps

For $\Delta\to-\infty$ the empty matching accounts for
$(1-o(1))P_*$ and the [split-list proof](suffix-enumerator.md)
already gives the required support probability and its Poisson
law. In this case also impose the representative independence
conditions below on the ends, which changes the support by a
relative $o(1)$ and ensures the local triples condition. For bounded
$\Delta$ the empty matching suffices for the
existence half of (1). Suppose henceforth $\Delta\to+\infty$.

Take any matching pair in (5) with the further restriction there.
Use the [split-list law](suffix-enumerator.md#testing-many-sets-against-the-suffix)
on $n'=t-b$ positions with prefix length $a=\lfloor 2n'/3\rfloor$
and suffix length $m=n'-a$. Keep the first occurrence of each
matched point or form in its end's reading order. To restore a
second occurrence, duplicate the matched point or form and draw
the other endpoint uniformly among those avoiding the $r_l$
representatives seen so far in that reading order. These extra
draws are conditionally independent. This makes an independent
sequence, because each added endpoint is tested only against
these representatives and the matched endpoint is already tested
against every required later entry in that order.

Require the first $D-b_1$ point and last $D-b_2$ form representatives
to be linearly independent on their respective sides, which costs
$1-o(1)$ by the prefix construction and the small-subset rank
property of the suffix proof, choosing $H$ smaller than its
small-subset constant. Thus supports of different matchings
are disjoint. Require also that all small subsets of the prefix
forms including extra draws, together with suffix form representatives,
up to size $c_0 k$, are independent. Indeed conditional on prefix
points before global tests, these forms are independent draws
on domains of size $q^{\Omega(k)}$ or larger, so the small-subset
union bound in the split-list proof still works. The original
canonical representative law retains its subset avoidance property
(5) there. All constants can be chosen uniformly for small $\delta_q$
because $a/k,m/k$ stay near $2u/3,u/3$, strictly inside the
required inequalities. Equivalently the split-list estimates hold
along every convergent subsequence in this compact range.

Against the iid nonincident pair law the density on this support
is uniformly $(1+o(1))/W$. Indeed the representative density is
$(1+o(1))\alpha^{-\binom{n'}2}$, and each extra entry contributes
exactly $Q\alpha^{-(r_l-1)}$ by the rank test on the end.
Thus the union of the supports has probability
$P=(1+o(1))P_*$. In what follows we bound marginal densities of
the iid law conditional on this union. It suffices to bound the
marginal of each constructed law, up to a uniform $1+o(1)$ factor,
by mixing. The union obeys the local end restrictions used in the
upper bound because all directions at either end occur at most
twice and $m_i=0$. Indeed $l$ disjoint triples of projected rank
at most one per triple have joint rank at most $l+w$ before
projection by a $w$-space, but at least $3l/2$ by independence
of the representatives. Any failure of the middle restrictions contributes
$o(1)$ in expected witness count by the discarded-pattern estimates.

Fix an overlap of size $\ell$ with $j=t-\ell\ge1$.
For any constant $\xi>0$ sufficiently small, if $\ell\ge\xi k$,
we claim the marginal density is at most
$$
 P_*^{-1} q^{-j(\log N_0+c k)}                                \tag{8}
$$
for some $c>0$, choosing $\delta_q$ sufficiently small after $\xi$.
Retain the canonical first occurrence for every touched repeated
pair. If only its second position is prescribed, use the prescribed
other endpoint at the canonical position. Its density costs an
extra factor at most $q^{O_q(d)}$ over the canonical bound since
both indices are within $3d$ of the respective end. For a fully
prescribed pair pay the exact extra factor $Q\alpha^{-(r_l-1)}$.

Here are details on integrating hidden positions with these substitutions.
Let $p,z$ count prescribed representatives in prefix and suffix,
$A=a-p$, $M=m-z$, $j'=A+M$. Then $j-j'$ counts pairs not fully
prescribed. Repeat [the marginal calculation (6)](suffix-enumerator.md#marginal-bounds-with-slack)
on the $n'$ canonical positions. A substituted prefix form has
at most $3d$ extra tests in its sampling denominator. Ignore its
constraints on hidden prefix points. This loses at most $3d$ more
tests, since only earlier positions are affected. The canonical
subset bound still applies to all remaining tests. A substituted
suffix point costs at most $3d$ extra tests in its denominator
and the suffix form is unchanged. Unused other endpoints integrate
out with probability one after dropping conditioning indicators,
or at most one on histories where a denominator vanishes.
Thus besides $q^{O_q(d(j-j'))}$ and the fully prescribed pair factors,
we have at most
$$
 (1+o(1))C_1^{A}\alpha^{-F},
 \qquad
 F\le(p+z)(n'-1)/2-c_1 k j'
$$
by the split-list slack bounds, since $p+z\ge\ell/2\ge \xi k/2$.
Compared with $1/W$, missing pair factors each save at least $Q$.
Also $\log N_0=\lambda(n'-1)/2+O_q(d+\log k)$ and
$\log Q-\log N_0\ge k/3$. Since $P_*/W\le q^{O_q(d)}$ and $j\ge1$,
these estimates prove (8) after reducing $\delta_q$.

## Small overlaps and the limit law

Suppose $\ell<\xi k$ with $\xi<c_0$. Use $p,z$ as above and let
$e,f$ count fully prescribed pairs in prefix and suffix. Set
$h=e+f$, $v=p-e$, $w=z-f$, so $\ell=2h+v+w$.
The marginal density is at most
$$
 (1+o(1))Q^h
 \alpha^{-[p(p+e)+pz+2.04df+mw]}.                            \tag{9}
$$
Indeed integrate all hidden prefix point representatives, retaining
the tests from every prescribed prefix form whenever applicable
and all $z$ prescribed suffix form representatives. The small-subset
rank condition makes the fractions exact up to negligible projective
normalizations. Thus each of the $p+e$ prefix forms charges at most
$p$ surviving tests, as does each prescribed suffix form. The $2f$
suffix points in fully prescribed pairs each test at most $1.02d$
form representatives by (5). The other $w$ suffix points each test
at most $m$. This proves (9), with own-test discounts dropped.

By $e,f\le1.01d$, the part of the exponent independent of $v,w$ is
$$
 2e^2+ef+2.04df\le2.55d h,
$$
using $ef\le1.01d(e+f)/2$. All other terms sum to at most
$(m+O(\xi k))(v+w)$. For sufficiently small $\xi$ and then
sufficiently small $\delta_q$, the density in (9) is therefore at most
$$
 (N_0/t)^\ell q^{-c_2(dh+k(v+w))}                              \tag{10}
$$
for some $c_2>0$. Indeed $2\log(N_0/t)-\log Q=
3\lambda d-O_q(1+d^2/k)$, and $\log(N_0/t)-\lambda m$ is
at least $k/8$ for small $\delta_q$ and large $k$.

To sum overlaps use two independent uniform increasing $t$-subsets
of an $N$-stream. Evaluate the product of two normalized support
indicators by integrating the two marginal densities on the common
labels. Bound one by its supremum for the prescribed positions,
integrating the other to one. For (10) we can average the bounds
over matchings on the first side **after** summation, since the
marginal is a mixture. For each such matching there are at most
$(C_q d)^h t^{v+w}$ choices of positions of this type, counting
the fully prescribed pairs and then the remaining individual positions.
The chance the second subset contains those positions is at most
$(t/N)^\ell$. Thus for $N/N_0\asymp1$ these small nonempty overlaps
sum to $o(1)$ by geometric summation, even if $d$ grows very slowly.

For (8) the overlap probability is
$\binom tj\binom{N-t}j/\binom Nt$. Hence when $\binom Nt P_*$
is bounded below the large proper overlaps sum to at most
$$
 \frac{1}{\binom Nt P_*}
 \sum_{j\ge1}(tN/N_0)^j q^{-c k j}=o(1).
$$
Equal index sets contribute $1/(\binom Nt P)$ to the normalized
second moment, proving existence when the mean diverges.
At finite limiting mean $\theta>0$ the same bounds for proper
overlaps imply the Poisson law by the
[generating function argument](suffix-enumerator.md#a-poisson-window).
The typical witness upper bound together with $P\sim P_*$
implies the expected number of additional locally admissible
witnesses is $o(1)$ in that window. All other witnesses disappear
in probability by the global exclusions. The same transfer applies
on the negative side using the empty matching. This proves (1)
and the asserted limit law.
