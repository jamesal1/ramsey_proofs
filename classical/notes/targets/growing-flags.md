# Growing dimensions in projective Ramsey constructions

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Full two-sided frontier](../../README.md) · [Growing ratios](#approaching-the-construction-ceiling) · [Fixed ratios](#beyond-the-full-first-moment) · [Slow rows](#slow-row-refinements)

## An independent graph added to a primary list

**Proof flow.** At the factorial target test each consecutive block
for sparse additions using the nested subspace result. If every
block has many additions, condition on the entire auxiliary graph.
In fresh primary labels count its edges with common projection
modulo the span of earlier choices. Check the variance even for
overlapping edges, then continue with single positions. Compare
this obstruction with the earlier iid layer tests. Leave adaptive
changes depending on the primary labels separate.

**Result.** The [independent overlay obstruction](../lemmas/independent-overlay.md)
gives a clique of size $(2-o(1))d$ with high probability when
every interval has $N^{2-o(1)}$ predetermined additions. Even a
pairwise restriction on the product of the two cross values leaves
a three-vertex extension using two dimensions. Sparse intervals
instead admit the nested subspace argument. This rules out the
specified overlay model at the factorial target.

**Adaptive additions.** The [four-vertex argument](adaptive-flag-repairs.md)
allows the extra edges to depend on the full sample. With high
probability no supergraph of the independently thinned iid nonincident
list succeeds at the stated target. At $d=k-2$ the obstruction retains
the $\min(\log k,\log\log r)$ loss over the stated field window.
The [next argument](coordinated-flag-edits.md) permits $N^{2-\delta}$
coordinated deletions for any fixed $\delta>0$. The symmetric rule
reaches the target independence scale in its range but admits large
cliques. Deleting enough edges while retaining that independence
estimate remains open.

17 December 2026. Research draft. Use natural logs and $3\le k\le t$.
The [upper comparison](../../README.md) gives the benchmark
$F=t^{k-1}/((k-2)!(\log t)^{k-2})$ up to $e^{O_\epsilon(k)}$ for
$k\le t^{2/3-\epsilon}$. Write $r=t/k$, $L=\log r$, $b=r/L$ and
$Y=\min(\log k,\log L)$. Throughout this range Stirling gives
$F=t b^{k-2}e^{O_\epsilon(k)}$. At $k=t^{\alpha+o(1)}$ with fixed
$0<\alpha<2/3$ this also equals $b^k e^{O_\alpha(k)}$.
The question is whether ordered projective lists can reach this order
with independence number less than $t$.

**Current comparison.** Use the [regime table](#approaching-the-construction-ceiling)
for growing ratios, the [incident compression](#slow-row-refinements)
for the slow rows and the [finite product](#a-field-choice-for-fixed-ratios)
at bounded ratios. The [new comparisons](#beyond-the-full-first-moment)
locate the first iid field switch near $2.8141$, improve on the
product for every larger fixed ratio and refine the binary prefactor
near the diagonal.

## Proof flow

1. Use the two constructions in [Bradač, §§2.4–2.5](https://arxiv.org/pdf/2605.28793).
   In projective dimension $k-1$ take incident pairs with the reverse
   incidence veto. In dimension $k-2$ take nonincident pairs and use
   just the forward incidence. Both exclude $K_k$ for every ordering.
   Track the cost of the nonincident construction's exceptional steps
   before choosing the field.
2. Test the proposed order against repeated point or hyperplane labels.
   With multiplicity below $t$, large subsets admit uniform incidence
   estimates if the field is sufficiently small relative to the order.
3. In the range close to $b$, restrict successive intervals to nested
   subspaces. Collect positions with identical hyperplane restrictions
   to the preceding space. Test whether backward selection keeps large
   pools at every earlier scale. This test must allow arbitrary lists,
   including distinct labels.
4. For larger fields compare the whole list with the mixing threshold.
   Beyond it, test independent uniform sampling separately. Keep any
   residual family of deterministic lists separate from the random model.

## Result

The [nested subspace argument](../lemmas/growing-flag-obstruction.md)
rules out the proposed match for both standard rules over fields
$q\le b^{2-\delta}$ for any fixed $0<\delta<1$. It applies to every
ordered list and every subgraph. For independent uniform sampling it
rules out the match with high probability over **every** field size.
Specifically for $k,r\to\infty$ the maximum order in the deterministic
range is at most $t(C_\delta b/Y)^{k-2}$. At polynomial powers this is at most
$$
 \left(\frac{C_{\alpha,\delta} t}{k\log t\log\log t}\right)^k.
$$
Relative to the factorial benchmark the log loss for growing
$k\le t^{2/3-\epsilon}$ is at least
$(k-2)\log Y-O_{\epsilon,\delta}(k)$. This limits only these
constructions. The general Ramsey question remains open here.

The argument works even when the point and hyperplane labels are
all distinct. The forced repetitions are **restrictions** of
hyperplanes to earlier subspaces. A group of $j$ positions costs
$O(j^2/q)$ of the remaining groups in its own interval, but only
$O(s/q)$ of an earlier pool of groups of size $s$. Taking
$\Theta(qk\log q/j^2)$ groups in each interval gains a harmonic sum.
The [fixed-dimensional predecessor](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/flag-obstruction/)
uses repeated line labels in one plane. Its fixed-dimensional constants
are not used here.

**Changing the rule.** At the target order $N=t b^{k-2}e^{O(k)}$
and $q\ge c_0 b$, the [sparse edit extension](../lemmas/growing-flag-obstruction.md#sparse-edits-at-the-proposed-scale)
also rules out any $K_k$-free repair with at most $N^{2-\xi}$ forward
incidence violations for fixed $\xi>0$, with high probability on an
independent uniform list. It allows arbitrary deletions. The deterministic
version needs label multiplicities $N^{o(1)}$ and $q\le b^{2-\delta}$.

## A uniform lower bound from the original count

Here is a quantitative consequence of [Bradač's nonincident construction,
Lemma 2.9](https://arxiv.org/pdf/2605.28793#page=8), with the loss
made explicit. Put $r=t/k$, $L=\log r$. For $k,r\to\infty$,
$$
 R(k,t)\ge c t\left(\frac{c r}{L^2}\right)^{k-3}
 \tag{1}
$$
with an absolute $c>0$. For polynomial powers this gives
$\log R(k,t)\ge k\log b-k\log\log t-O_\alpha(k)$.

For completeness, use $d=k-2$ and a power of two $q$ between
$r/(256L^2)$ and $r/(128L^2)$. Sample independent uniform nonincident
pairs. While exposing a fixed subsequence of length $t$, keep the set
$U$ of hyperplanes missing all points already seen. For independence
the next hyperplane must lie in $U$. Call a point cheap if it lies
on at most $|U|/(2q)$ members of $U$. When $U$ is nonempty at most
$16q^{d+1}/|U|$ points are cheap, by the same squared-deviation
identity as in the [incidence estimate](../lemmas/growing-flag-obstruction.md#keeping-all-earlier-pools-large),
since the mean is at least $3|U|/(4q)$.
There are at least $q^{2d}$ possible pairs, so a cheap valid step
has conditional probability at most $16q^{1-d}$. Every other step
shrinks $U$ by a factor at most $1-1/(2q)$, and the new hyperplane
is still in $U$ after that step. There are at most
$w=4qd\log q$ such steps along a successful sequence. Therefore the
probability of independence is at most
$2^t(16q^{1-d})^{t-w}$, by summing over the masks.
Since $w/t\le1/(32L)$, the $t$-th root is at most
$32q^{1-d}e^{d/32}$. At length
$\lfloor t q^{d-1}e^{-d/32}/(64e)\rfloor$ the expected number
of independent $t$-sets is at most $2^{-t}$ by the binomial bound.
Absorb the exponential and the power-of-two rounding into $c$.

## Keeping the extra power for slowly growing rows

The incident construction gives the following additional draft bound
when $k\to\infty$ and $u=t/k^2\to\infty$.
$$
 R(k,t)\ge c t\left(\frac{c u}{(\log u)^2}\right)^{k-2}.
 \tag{2}
$$
The [weighted scan](#slow-rows-and-the-incident-rank-scan) improves (2)
in the slow range. Already (2) keeps the power
$k-1$ of $t$ when $k\log k=o(\log t)$, where losing a whole power
of the field size is expensive. The argument adapts
[Bradač, Claim 2.13](https://arxiv.org/pdf/2605.28793#page=11).
Test all ranks up to the current one together and sum their relative
drops.

Put $d=k-1$ and let $q$ be a large prime power. Write an incident
pair as $(a,b)$ with $b$ the dual point. For each dual point $y$,
let $W_y$ be the vector span of the previous $b_i$ for which
$a_i\perp y$, and put $U_j=\{y:\dim W_y\le j\}$.
For a valid next pair, $a$ must annihilate $W_b$ by independence.
Thus $j=\dim W_b\le d$ and there are at most $2q^{d-j}$ possible
points $a$ for that $b$.

For each $j$ with $U_j$ nonempty charge two kinds of cheap choices.

* If $b$ belongs to at least $|U_j|/(4q)$ of the spans indexed by
  $U_j$, there are at most $8q^j$ such $b$ by counting memberships.
  This gives at most $16q^d$ pairs.
* If $a$ annihilates at most $|U_j|/(2q)$ members of $U_j$, the set
  $P$ of such points has $|P||U_j|\le16q^{d+1}$ by the same variance
  estimate as before. The number of incident pairs in $P\times U_j$
  is at most $|P||U_j|/q+q^{(d-1)/2}\sqrt{|P||U_j|}\le20q^d$.

Otherwise at least $|U_j|/(4q)$ spans indexed by $U_j$ gain one
dimension. Each moves out of $U_i$ at its old rank $i\le j$.
The nonnegative potential $\sum_{i=0}^d\log(1+|U_i|)$ drops by at
least $|U_j|/(4q(1+|U_j|))\ge1/(8q)$ since $U_i\subseteq U_j$.
Its initial value is at most $4d^2\log q$. Hence at most
$32qd^2\log q$ steps are expensive, uniformly in the dimension.

Choose a power of two $q$ between $u/(256\log^2 u)$ and
$u/(128\log^2 u)$. The expensive fraction is at most $1/(4\log u)$.
Of at least $q^{2d-1}$ flags, at most $36(d+1)q^d$ are cheap at a
given step. Summing masks again, the $t$-th root of the probability
of independence is at most $72(d+1)q^{1-d}e^{d/4}$.
Thus length $\lfloor t q^{d-1}e^{-d/4}/(144e(d+1))\rfloor$
suffices for (2).

## Remaining questions

* Charging exceptional choices their full ambient cost gives (1).
  The [binary compression argument](#approaching-the-construction-ceiling)
  closes the resulting gap to the construction ceiling at polynomial
  powers. The [incident argument](#slow-row-refinements) recovers
  the extra power and reaches the joint ceiling down to $k\asymp L/\log L$.
* For a deterministic escape at the factorial scale, field sizes must
  satisfy $q\ge b^{2-o(1)}$. The squared-deviation estimate alone
  allows the used labels to be exceptional at that scale. A large
  field containing a smaller subfield also permits exact copies of
  smaller geometries. Simply changing the ambient field of an existing
  list preserves all its incidences.
* A dense change of the rule needs its own clique exclusion argument.
  A useful first test is whether later groups can still be made to
  agree on all earlier subspaces for the new adjacency relation.

## Changing the adjacency rule

**Question.** Can a rule on projective data retain order $N=q^d$,
force independence $O(qd\log q)$ and give a useful clique cap?
For the original factorial target at polynomial powers the cap needs
to be $d+O(d/\log q)$, allowing the constant factors in the base.
The single ordered test has the right cap but fails the independence
test.

**Proof flow.** First combine independent nonincident tests by taking
their union in a common order. Check the deterministic clique bound
by tensoring, including whether equality can occur. For the random
list use disjoint batches of layers to estimate the probability of
independence. Next thin the union to restore edge density of order
$1/q$. For mixed cliques expose the common hyperplanes and distinguish
steps that shrink their mass from exceptional ones. Test whether the
resulting linear clique bound can be improved by counting balanced
assignments of the clique edges to layers. This last diagnostic is
needed to separate a poor upper estimate from a defect in the rule.

**Outcome.** The [mixed rule](../lemmas/mixed-flag-rule.md) joins
$i<j$ if at least one layer has $b_{jh}(a_{ih})=0$ and an independent
edge coin succeeds. All layers have nonincident pairs. At $N=q^d$
the following bounds hold with high probability as $q,d\to\infty$.
The two-layer tensor cap is deterministic.

| Layers | Retention | Independence upper bound | Clique number |
|---|---|---|---|
| Two | $1$ | $O(qd\log q)$ | Between $\Omega(d^{3/2})$ and $(d+1)^2$ |
| Two | $1/2$ | $O(qd\log q)$ | $\Theta(d\sqrt{\log q})$ for $\log q=O(d)$ |
| $\lfloor\sqrt q\rfloor$ | Reciprocal of layer count | $O(qd\log q)$ | $(2+o(1))d$ |

This removes the extra iterated logarithm at the same order and
field. The linear version recovers only the random leading exponent
when used for a Ramsey lower bound. Indeed $t\asymp qd\log q$ and
$k\sim2d$ give $\log N\sim (k/2)\log(t/k)$.
With independent layers, adding tests lets small cliques use one
layer internally and another across groups. With many layers,
balanced certificates already support cliques near $2d$.
The next rule would need to correlate which tests can coexist on
a clique. Merely optimizing the number of layers between two and
$\sqrt q$ with retention at least the reciprocal cannot reach the
required clique cap.

**Deterministic rule test.** The [first-difference construction](../lemmas/mixed-flag-rule.md#a-deterministic-limitation-on-rules-that-only-see-forward-hits)
rules out a universal linear clique bound together with escape from
the obstruction for any fixed Boolean rule on forward hits in a
bounded number of layers. It also covers up to $\sqrt q$ layers
at edge probability $\Omega(1/q)$ under uniform labeling. A common
mandatory layer inherits the obstruction. Otherwise one can prescribe
accepted patterns by the first differing coordinate of two words,
realizing the tests by low rank matrices with diagonal one. This
leaves rules depending on more than the forward zero pattern, and
restrictions coupling the available labels across layers, as separate
directions.

## Approaching the construction ceiling

**Goal.** Work within the single-list limits above. In the nonincident
rule put $D=(d+1)\log q$ and try for independence
$O(qD(1+\log\min(d,\log q)))$ at order $q^d e^{-O(d+\log q)}$.
This would suffice for a match to the construction ceiling within
$e^{O(k)}$ when $k\gtrsim\log(t/k)$.

**Proof flow.** Use the original forward scan to produce reciprocal
domain sizes. Its log sizes change monotonically in time. Use exposure
in consecutive blocks to obtain sparse pairs of marginal laws. Over
fields of characteristic two, test whether additive energy yields
pieces of these laws that can be sampled using a short description.
Validate later hyperplanes from earlier point laws, then apply the
dual test in reverse time. Charge the costs to the total change of
the log sizes and iterate until field and dimension costs dominate.
Check both the total number of dropped positions and the cost of
specifying the binary subspaces. The independent-set selection must
be allowed to depend on the entire list.

**Outcome.** The [binary compression argument](../lemmas/binary-flag-compression.md)
gives the following draft bound for $k,r=t/k\to\infty$. Put
$L=\log r$, $Y_*=1+\log\min(k,L)$ and $Z_*=Y_*+L/k$. Then
$$
 R(k,t)\ge t\left(\frac{c r}{L Z_*}\right)^{k-3}.
$$
The proof uses nonincident pairs over fields of characteristic two.
It applies a binary additive-energy estimate to a sparse pair of
endpoint laws. A small structured piece alone could be unrepresentative.
Sampling several pieces by mass and taking a majority of their tests
protects a typical target. The test descriptions replace the temporary
scan at each scale. A final scan charges the remaining excess only on
the recorded positions.

At a [prescribed field](growing-frontier.md) $q=2^j$ with
$\sigma=\log q$, $d=k-2\ge\sigma$, the last scan can run at
smaller scales. For fixed $a\ge1$ and
$t\ge C(a+1)q(d+1)\sigma\log\sigma$ it gives
$$
 R(k,t)\ge t q^{k-3}
 \exp\left(-O\left(\frac{\max(\sigma,d/\sigma^a)}
                          {(a+1)\log\sigma}\right)\right).
$$
This improves the subexponential loss for $d\gg\sigma$ at
the same admissible field. The threshold for choosing $q$ still
contains $\log\sigma$.

A [two-sided estimate for a prescribed order](lower-extend.md)
covers every $N\ge q^{.6d}$ when $q^b\le d\le\sqrt{q/\sigma}$,
for fixed $0<b<1/2$. Set $D=(d+1)\sigma$, $H=(d\sigma-\log N)_+$
and $Z=1+\log(D/(\sigma+H))$. The smallest independence number
of an ordered nonincident list of length $N$ is
$\Theta_b(\max\{qDZ,Nq^{1-d}\})$. This describes how much
order must be given up to reduce the logarithmic loss.

For $k\asymp\sigma$ a [variable discount on surviving partners](degree-growing.md)
in the incident construction gives, for $t\ge Cq k\sigma\log\sigma$,
$$
 R(k,t)\ge t q^{k-2}\exp(-O(\sigma/\sqrt{\log\sigma})).
$$
At common admissible dyadic fields this recovers a factor
$q^{1-o(1)}$ over the nonincident estimate. This comparison keeps
the field fixed because its choice enters to a growing power.
The iterated logarithm remains in the threshold.

**Uniform improvement.** Combining the binary estimate with the
[single-log incident estimate](../lemmas/single-log-incident.md)
recovers the extra power for all $k,r\to\infty$. For an absolute $c>0$,
$$
 \boxed{R(k,t)\ge t\left(\frac{c r}{L Z_*}\right)^{k-2}.}
$$
Indeed, failure of a uniform constant would give a sequence with
$k,r\to\infty$ on which
$\big(\log(t(r/(LZ_*))^{k-2})-\log R(k,t)\big)/k\to\infty$.
The binary estimate bounds this quotient by $O(1)+L/k$.
Thus $k=o(L)$ on that sequence, where the incident estimate
bounds the quotient by an absolute constant.

**Frontiers.** The [nonincident line argument](../lemmas/binary-flag-compression.md#7-the-exact-power-for-nonincident-lists)
also improves the ceiling for that rule by one power of the field size.
Throughout the comparison fix $0<\delta<1$ and restrict the deterministic
ceiling to fields $q\le (r/L)^{2-\delta}$. The lower bound needs no such
hypothesis on Ramsey numbers. Constants in comparisons may depend on
the fixed margins. Write $B=r/(L Y_*)$, $H_*=\log k+L/k$ and
$B_i=r/(L H_*)=t/[L(L+k\log k)]$. The
[projection estimate](#slow-row-refinements) improves the base
over $B_i$ for $k=o(\sqrt{\log t/\log\log t})$.

| Range | Achieved order up to $e^{O(k)}$ | Comparison |
|---|---|---|
| $k\gtrsim L$ | $t B^{k-2}$ | Matches the joint ceiling of both standard ordered rules. |
| $k\gtrsim L/\log L$ and $k=o(L)$ | $t B^{k-2}$ | Incident flags reach the joint ceiling. The binary term reaches the nonincident ceiling. |
| $\sqrt{L/\log L}\lesssim k=o(L/\log L)$ | $t B_i^{k-2}$ | The incident base gains a factor of order $k$ over the weighted scan. |
| $k=o(\sqrt{L/\log L})$, $k\to\infty$ | $t[t/(L B_t)]^{k-2}$, $B_t=k^2\log L$ | The [common quotient](../lemmas/intermediate-refresh.md) gains a further factor of order $L/B_t$ in the base. |

In particular, for $k=t^{\alpha+o(1)}$ throughout $0<\alpha<1$,
the achieved base is $t/(k\log t\log\log t)$ up to a constant
depending on $\alpha$. The same comparison with $B$ holds when
$r$ grows subpolynomially in $k$, where replacing $\log r$ by
$\log t$ could lose an unbounded factor. At $r=(\log k)^a$ for
fixed $a>0$, the base is of order
$(\log k)^a/(\log\log k\,\log\log\log k)$.
For the polynomial range below $2/3$ the gap to the factorial upper
benchmark in log order is now $k\log\log\log t+O_\alpha(k)$.

**Remaining slow rows.** When $k=o(L)$, the extra power available
to incident flags can matter. The binary test uses that every earlier
point misses every later hyperplane in an independent sequence.
For an incident sequence it may instead be a mutual hit. A direct
substitution in the information estimate for the representative
vector would therefore be unjustified. The [one-round argument](#slow-row-refinements)
uses separate tests for mutual hits and for high individual incidence
rates.

## Slow rows and the incident rank scan

**Goal.** For $k=o(\log(t/k))$, preserve the incident rule's extra
power while reducing the dimension cost of (2). Keep both projective
ceilings fixed.

**Proof flow.** Use all incident lists, including those with mutual
incidences. At each extension test point scarcity and form popularity
at every rank cutoff above the current rank. Bound the number of
choices at the first successful cutoff. Weight low ranks geometrically
so that every rank rise reduces every failed test's potential, even
when it crosses no cutoff. Compare the sum of the failed tests to the
entropy budget, then optimize the field and the row crossover against
binary compression. Test separately whether the same accounting
suffices for a smaller log divisor.

**Outcome.** The [weighted rank bound](../lemmas/weighted-incident-ranks.md)
gives $t(cr/L^2)^{k-2}$ for all sufficiently large $r$ with an
absolute $c>0$. For $k\to\infty$, $k=o(L)$ it gives $c=2/e-o(1)$.
Only the failures of an initial unweighted test need the extra
description cost of the geometric weights. Summing over cutoffs
charges $O(qk^2\log q)$ units of $\log q$ in total.

**Crossover before compression.** For $k\gtrsim L/\log L$ and $k=o(L)$ subtract the
log of the binary guarantee from that of the weighted incident one.
Up to $O(k)$ the difference is
$$
 L-2\log L-(k-3)\log(L/Y_*).
$$
Since $Y_*\sim\log L$ there, the two estimates meet in the window
$k=L/(\log L-\log\log L+O(1))$. Below that range take incident
flags and above it take nonincident pairs. At $k\sim L/\log L$
the leading ratio alone does not decide the winner. In particular
for $k=\lfloor L/\log L\rfloor$ the incident gain in log order is
$(1+o(1))k\log\log L$. For $k=o(L/\log L)$ the log gain over the
binary estimate is $(1+o(1))L$ by direct comparison with
$t(t/L^2)^{k-3}$.

**Loss before compression.** Measured against $t B^{k-2}$, the better
of these two guarantees for $k=o(L)$ is short in log order by
$\min\{(k-2)\log(L/Y_*),\log B\}+O(k)$.
The first term is the cost of the scan and the second is the
missing power for nonincident pairs. Changing a constant weight
alone does not remove either. The next estimate uses the reverse-hit
information explicitly and [removes this crossover](#slow-row-refinements).

## A field choice for fixed ratios

**Goal and proof flow.** At $t/k$ bounded the previous growing-row
counts hide the exponential constant. Keep the exact number of allowed
forms after each point and price the whole remaining sequence by a
product along geometric decay, stopping at the line scale. Use the
second moment to bound the expected increase of that product.
Evaluate the resulting sum on both sides of saturation, recover the
binary rate and compare different field sizes. Use only a short
arithmetic comparison to locate the switches.

**Outcome.** The [available-form product](../lemmas/flag-ratio-profile.md)
gives a finite lower bound for each prime power and an explicit
exponential base at fixed $r$. Within this product estimate the first switch is from two to three
at $r=2.81597007\ldots$. The table gives rounded values of
$\exp(f_q(r))$, not rigorous rounding directions. The comparison
column uses $2^{1-1/(2r)}$ from [Bradač, Theorem 1.4](https://arxiv.org/pdf/2605.28793#page=3).

| $r$ | Field size $q$ | Selected base | Binary base |
|---:|---:|---:|---:|
| 2 | 2 | 1.681793 | 1.681793 |
| 3 | 3 | 1.826671 | 1.781797 |
| 4 | 3 | 2.067881 | 1.834008 |
| 6 | 3 | 2.340943 | 1.887749 |
| 10 | 4 | 2.864167 | 1.931873 |
| 20 | 7 | 3.787888 | 1.965641 |
| 50 | 11 | 6.017141 | 1.986185 |
| 100 | 16 | 8.820104 | 1.993081 |
| 1000 | 73 | 37.456434 | 1.999307 |

The arithmetic check evaluated (3) of that note at prime
powers from 2 through 2048. Larger fields cannot win for these rows
since $f_q(r)\le r/(2(q-1))$. This is an internal comparison
of the field choices, without a claim of optimality among Ramsey
lower bounds.

The [reverse estimate](../lemmas/flag-ratio-profile.md#how-much-the-first-moment-can-give)
gives the same exponential rate for the first moment at every fixed
field and ratio. Improving it requires more information than the
expectation of the full count of independent sets. A rare suffix
that repeats the same form suffices for the reverse estimate.

## Beyond the full first moment

**Proof flow.** Separate the threshold for the expected number of
independent sets from the probability that a list contains one.
For the former, reserve a pencil of forms and force an independent
prefix that leaves the pencil available. For the latter, classify
the steps at which the available set decays unusually slowly. Count
short prefixes separately and use rank for the last positions. In the
interior look for a large affine piece in the surviving forms and
charge the earlier point choices needed to preserve it. At the binary
endpoint evaluate the rank histories exactly and allow deletions.

**Fixed ratios.** Let $f(r)=\max_q f_q(r)$ over prime powers in
the [product estimate](../lemmas/flag-ratio-profile.md#fixed-ratios).
Write $r_0$ for the iid switch derived below. For every compact
interval $I\subseteq (r_0,\infty)$ there is
$\epsilon_I>0$ such that for sufficiently large $k$ and $t/k\in I$,
$$
 \boxed{\log R(k,t)\ge k(f(t/k)+\epsilon_I).}
$$
This draft result uses the [overlap argument](../lemmas/fixed-ratio-overlap.md).
For fixed $q=p^h>2$ it improves $f_q(r)$ strictly whenever
$r>u_q=\log q/a_q$, with $a_q=\log(q/(q-1))$. Preserving the
affine piece costs more than specifying it because $u_q>h$.
At $q=2$ these coefficients agree. A shorter
[additive quadruple argument](../lemmas/ternary-improvement.md#an-energy-witness-for-any-fixed-field)
counts many quadruples sharing an anchor directly, removing the
need for affine extraction in this fixed-ratio result.

The [explicit field bound](../lemmas/field-envelope.md) now gives
a formula for a positive gain at every fixed $r>u_q$, $q>2$.
The proof first enforces fractional rank bounds throughout both
short ends of the list. This leaves a quadratic cost on rank
losses even at high sampling rates. A uniform extra cost for
middle stalls then gives the stated gain by completing squares.

The [refined two-minor count](../lemmas/ratio-exponent.md)
encodes the remaining rows by the rank outside the selected columns.
Retaining the dependence of the stall cost on the last rank gives
$\liminf k^{-1}\log_3 R(k,3k)\ge1-u_3/6+.00118$.
[Integrating the prefix ranks](../lemmas/cross-suffix.md)
raises the last gain to $.00132$. For $.15\le r-u_3\le3-u_3$
use the gain $.1275(r-u_3)^2/(u_3 r)$ over $1-u_3/(2r)$ in
base-three logs.
For larger fixed ratios, [integrate all suffix ranks](../lemmas/integrated-suffix.md)
after excluding stall-heavy prefixes. In base $q$ this gains
at least $.041/r^2$ over the product when $r\ge10$, $u_q\le.55r$,
and $.105/r^2$ for $r\ge100$ with the same restriction.

To apply it after optimizing, we check that every maximizer $q>2$
is strictly past $u_q$. For $q=3$ use the first switch
$r_{23}>u_3$. For $q=4$ take $w=3$, and for $q\ge5$ take the
largest power of two strictly below $q$. Then $3\le w<q\le2w$.
Since $x\log(x/(x-1))$ decreases on $x>1$,
$$
 \left(\frac{\log(q/w)}{\log w}\right)^2
 \le \frac{(q-w)^2}{qw(\log w)^2}
 <\frac{q-w}{q}\le 1-\frac{a_q}{a_w}.
$$
The first inequality follows from $2\sinh(z/2)\ge z$ at
$z=\log(q/w)$. Rearranging gives
$f_w(u_q)>\frac12\log q=f_q(u_q)$. Since $f_w$ is concave
from zero and $f_q$ linear up to $u_q$, the strict inequality
also holds at every smaller positive ratio. This proves the check.
At the tie take $q=3$, and above it some maximizing field exceeds
two. Only finitely many fields compete on $I$ by
$f_q(r)\le r/(2(q-1))$, so $f$ is continuous there. If the uniform
gain failed, a countersequence with vanishing gain would have a
subsequence converging to some $r\in I$. Apply the overlap argument
for a maximizing $q>2$ at this limit along that subsequence if
$r\ge r_{23}$. For limits in $(r_0,r_{23})$ the ternary rate below
is strictly larger than the binary optimum of the product, giving
the same contradiction.

**Binary threshold.** For fixed $r\ge1$, the
[second moment over complete flags](../lemmas/fixed-ratio-overlap.md#7-the-binary-iid-threshold-is-sharp)
shows that an iid binary list of length $\exp(k(f_2(r)+\epsilon))$
contains an independent $t$-set with probability tending to one for
every fixed $\epsilon>0$ when $t/k\to r$. Here the probability of
existence and the expected count have the same exponential threshold.
The [uniform binary estimate](../lemmas/binary-threshold-window.md)
places the threshold within absolute factors of
$t\,2^{k-k^2/(2t)}$ for **all** $t\ge k\to\infty$.

For $t=k+o(k)$ the [binary overlap count](../lemmas/binary-clusters.md)
sharpens this to a Poisson window. With $P_t$ the independence
probability at prescribed positions and $A=(t!/P_t)^{1/t}$,
the count at $N=\lfloor A\exp(c/t)\rfloor$ tends in law to
$\mathrm{Poisson}(e^c)$ for each fixed real $c$.

For $t/k\to r\in(1,\infty)$ the [linear-ratio proof](../lemmas/binary-linear-window.md)
gives bounded threshold width in $t\ln(N/A)$ at the same center.
At irrational $r$ the full count at $N=\lfloor A\exp(c/t)\rfloor$
tends in law to $\mathrm{Poisson}(e^c C_{1/r}^2)$, where $C_{1/r}$
is the probability of passing every finite rank test in that note.
The limit at exact rational ties remains open. Its
[deletion argument](../lemmas/binary-linear-window.md#an-alteration-gain-at-order-1t)
also increases the random-priority multiplier by at least
$(2\ln r+o(1))/t$ for each such fixed ratio, including rational ones.

**Other fixed fields.** For fixed $q>2$ put $\alpha=1-1/q$,
$u=u_q$ and $\lambda=1/u$. The [split-list estimate](../lemmas/suffix-enumerator.md)
gives existence with high probability above
$(1+\epsilon)(t/e)\alpha^{-(t-1)/2}$ for $t/k\to r<2u$.
Absence holds below the corresponding $1-\epsilon$ bound if
$(t-uk)_+=o(\sqrt k)$. For $(uk-t)/\log k\to\infty$ there is
also a Poisson window for the full count. This sharpens the
[regular prefix estimate](../lemmas/nonbinary-threshold.md).

**Just above saturation.** For each fixed $q>2$ and fixed
$0<\delta=r-u\le .15$, the iid threshold in base $q$ is
$$
 N=q^{(s_*(r)+o(1))k},\qquad
 s_*(r)=\frac{\lambda r}{2}-\frac{\lambda\delta^2}{3r}
       =1-\frac{u}{2r}+\frac{\lambda\delta^2}{6r}.
$$
The [end-list count](../lemmas/ternary-ends.md) and
[variable stall costs](../lemmas/ternary-middle.md) extend
[rank and avoidance](../lemmas/post-saturation.md) to prove absence below this exponent, improving the Ramsey lower
rate by $\lambda\delta^2/(6r)$ in base $q$ over the full first moment
for this field. The [matching second moment](../lemmas/adjacent-witnesses.md)
uses $\delta k/3+o(k)$ adjacent repeated point pairs at the start
and as many repeated form pairs at the end. Combining its
overlap calculation with the split-list estimate gives the
existence direction at $s_*(r)$ for all $u<r\le2u$.
Adjusting the number of repetitions keeps the existence exponent
strictly below one through $r=4u/\sqrt3$.

The [longer end estimates](../lemmas/scaled-saturation.md) give
the following ranges. Here $u=\log q/\log(q/(q-1))$ and the
logarithm in the exponent has base $q$.

| Field | Range of $\delta=t/k-u$ | iid threshold exponent |
|---|---|---|
| Fixed $q=3$ | $[0,.15]$ | $s_*+o(1)$ |
| Fixed $4\le q<8$ | $[0,.20]$ | $s_*+o(1)$ |
| Fixed $8\le q<32$ | $[0,.30]$ | $s_*+o(1)$ |
| Fixed $q\ge32$ | $[0,.45]$ | $s_*+o(1)$ |
| $q\to\infty$, $u^2=o(k)$ | $[0,.45]$ | $s_*+o(u^{-2})$ |

For a moving field, use the current $r=t/k$ in $s_*$. The error
is smaller than the gain $\delta^2/(6ru)$ over that field's
full count whenever $\delta$ stays bounded away from zero.
The absence results give Ramsey lower bounds for each field.

**Beyond saturation.** The [addition law](../lemmas/additive-witnesses.md)
combines two witnesses through a shared subspace. For every fixed
$q>2$, fixed $r\ge u$ and $\epsilon>0$, an independent $t$-set
appears with high probability by
$$
 N=\left\lceil q^{(1-1/(2(r-u+1))+\epsilon)k}\right\rceil .
$$
The [variable repetition counts](../lemmas/extended-witnesses.md)
give exponents $13/16$ at $r=2u$ and $9/10$ at $r=2.56u$.
The [recursive subspace argument](../lemmas/moving-ratio.md) gives
existence at $N=\lceil Ct q^{k-k/(2(r-c))}\rceil$ for fixed
$q>2$, $r\to\infty$ and any fixed $0<c<G_q$ as defined there.
The log saving over $t q^{k-k/(2r)}$ diverges for $r=o(\sqrt k)$.
These existence bounds constrain the sampling scheme only.

**First switch for iid lists.** Put $u_3=\log3/\log(3/2)$.
The optimized exponential rate for nonincident iid lists before
deletion switches from binary to ternary at
$$
 r_0=u_3+3\left(\sqrt{1+2(r_{23}-u_3)/3}-1\right)
 \simeq 2.8141 .
$$
Indeed for $u_3\le r\le u_3+.15$ the natural log rate for the
ternary threshold minus the binary one is
$$
 \frac{\log(3/2)}{r}\left[r-r_{23}+\frac{(r-u_3)^2}{6}\right].
$$
It vanishes at $r_0$ and changes sign there. Below $u_3$ the two
rates are the old ones. All fixed $q\ge4$ have rate at most
$r\log(4/3)/2$ by the split-list estimate, strictly below $f_2(r)$
through $u_3+.15$ by concavity of the difference and the two
endpoint checks at $1$ and $u_3+.15$.

Growing fields cannot displace this switch. For $q\to\infty$ and
$t=O(k)$ any $\exp(\epsilon k)$ positions suffice with high probability.
Split them into $t$ consecutive blocks. With $M$ forms avoiding the
chosen prefix and $\rho=q^{k-2}/Q$ for $Q=(q^{k-1}-1)/(q-1)$,
accept the first pair in the next block whose point leaves
$M'\ge(\rho-1/k)M$ forms and whose form is among them.
The point test fails with probability at most $k^2/(qM)$ by
[incidence variance](../lemmas/flag-ratio-profile.md#product-estimate).
Here $M\ge Q(\rho-1/k)^t=Q\exp(-o(k))$.
The conditional form test succeeds with probability $M'/q^{k-2}$
at least $\exp(-o(k))$. A union bound over blocks proves the claim.
Every sequence of fields has a constant or diverging subsequence,
which suffices for the optimization.

**The saturation window.** For each fixed $q>2$ and
$\Delta=t-uk$ with $|\Delta|\le\delta_q k$ for sufficiently
small $\delta_q>0$, the [matching count](../lemmas/saturation-window.md)
gives the threshold up to a $1+o(1)$ factor. In particular, if
$\Delta/\sqrt{k}\to a$, its ratio to $(t/e)\alpha^{-(t-1)/2}$
tends to $\alpha^{\max(a,0)^2/(3u)}$. When $|\Delta|\to\infty$
the same count gives a Poisson window with the centering there.
The [explicit count](../lemmas/explicit-prefactor.md) and
[overlap argument](../lemmas/explicit-window.md) extend the
multiplicatively sharp threshold and the Poisson limit to each
fixed $0<r-u\le .15$. They use the same matching weights, with
a separate overlap bound that counts completions of a partially
observed matching. This covers the first field switch.

**Deleting repeats first.** In the range $\Delta=t-uk=o(k)$
let $x=\max(\Delta,0)$ and
$$
 M=\max\left\{0,\frac{x^2}{4u}-(u-1)k,\frac{x^2}{3u}-2(u-1)k\right\}.
$$
The [distinct-label bound](../lemmas/distinct-alteration.md) is
$$
 R(k,t)\ge (1-o(1))\frac te\,\alpha^{-t/2}q^{-M/(t-1)}.
$$
Delete one position for each repeated point or form before
counting the remaining witnesses. Many distinct dependent labels
at an end force a shared linear constraint that costs a factor
approaching at least $q-1$ per regular middle step. If
$\sqrt k\ll\Delta\ll k$, the new guaranteed order divided by the
iid threshold tends to $\alpha^{-1/2}(q-1)^2$.
For fixed $0<r-u\le .15$ the
[explicit alteration](../lemmas/explicit-prefactor.md#summing-and-deleting)
gives $(1-o(1))N_0 q^{(s_*+2\nu)/r}$, with $N_0$ the corresponding
iid threshold and $\nu>0$ given there. The $2\nu$ term is the
contribution of the two ends alone.
The [stronger deletion estimate](../lemmas/pruned-flags.md)
replaces $\nu$ here by
$(r-2p)\log_q(q-1)+p/u$, where $p=(r-u)/3$.
It deletes sparse clusters in one-dimensional quotients and
tests each frequent shift both inside its end and across the two ends.

All these thresholds concern random lists before deletion. Their
existence directions give no general Ramsey upper bound.

**Near the diagonal.** For $0\le a=o(k)$ the
[binary rank count with deletion](../lemmas/binary-ratio-prefactor.md)
gives
$$
 R(k,k+a)\ge(1-o(1))\frac{k}{e}
 2^{(k+a)/2-a(a+1)/(2(k+a-1))}.
$$
This gains at least $\sqrt2-o(1)$ over the expression in
[Bradač, Theorem 1.5](https://arxiv.org/pdf/2605.28793#page=3).
For fixed $a\ge3$ it also improves on equation (5) there.
The [random-priority deletion argument](../lemmas/binary-clusters.md#a-finite-improvement-by-random-priorities)
further replaces the elementary multiplier $1-1/t$ on
$((t-1)!/P_t)^{1/(t-1)}$ by $\Gamma(1+1/(t-1))$.

For every $k\le t=O(k)$, including the diagonal, the
[greedy deletion proof](../lemmas/direct-binary.md) gives
$$
 R(k,t)-1\ge ((t-1)!/P_t)^{1/(t-1)}
 \left(1+\frac{\ln\ln\ln t-o(1)}t\right).
$$
First hit small sets of deficient rank and atypical witnesses.
Trim the two ends of the remaining witnesses when defining the
hypergraph edges, keeping their full supports in the overlap
calculation. This permits removing short cycles and capping
degrees at negligible cost. Greedy selection on the resulting
tree neighborhoods gives the multiplier even at rational ties.

**Limits of the count.** The [pencil argument](../lemmas/ratio-pencil.md)
determines the nonincident full first-moment threshold within an
absolute factor at every field and order. For $k,r\to\infty$ both
rules have a full first-moment threshold of at most
$t[(2/e+o(1))r/L^2]^{d-1}$, with $d=k-2$ for nonincident pairs
and $d=k-1$ for incident flags. Attainment requires $q\sim2r/L^2$.
The nonincident count attains this base throughout, and the incident
scan does so for $k=o(L)$. The [incident suffix examples](../lemmas/incident-rank-frontier.md)
survive distinct labels and limits on all rank-two alternating
families. A stronger filter can impose occupancy limits for every
alternating form on every subspace simultaneously. The
[exclusive-line example](../lemmas/incident-domain-scan.md)
shows why even these caps leave the last common-domain count
sharp. The full-list conditioning problem remains separate.

At bounded ratios the [general incidence comparison](../lemmas/ratio-geometry.md)
gives an analogous limitation under a variance hypothesis. It also
shows why two bracketing prime powers suffice to optimize the table.
These limitations concern counting every independent set in expectation.
They allow the strict improvement above by bounding existence directly.

## Slow-row refinements

**Proof flow.** At $k=o(L)$ distinguish two losses. In the
nonincident construction, test how small a structured piece can
still be sampled economically. In the incident construction,
separate a forward hit from a mutual hit before applying a
sparse-pair estimate. Test whether projection to smaller dimension
followed by a second projection to isolate lifts keeps the total
cost polynomial. Track the hypothesis needed at the bottom of
that recursion separately.

**Nonincident pairs.** The [compression audit](../lemmas/binary-compression-audit.md)
extends the argument to any fixed odd characteristic, with constants
depending on the characteristic. The [plane examples](../lemmas/slow-nonincident-pieces.md)
have balanced domains, zero incidences and largest binary piece of
mass only $q^{-1+o(1)}$ on one side. A test using several samples
from a common piece can still filter these examples directly.
The remaining issue is to obtain a description for general sparse
laws at deficits $o(\log q)$. For [random blocks and nested lifts](../lemmas/small-support-mixtures.md)
the weaker decomposition holds with high probability under the
stated assumptions on the sampling laws. This leaves arbitrary
sparse pairs open.

**Incident flags.** For $k\to\infty$ and $k=o(L)$ the
[one-round proof](../lemmas/incident-law-compression.md) gives
$$
 \boxed{R(k,t)\ge t\left(\frac{c t}{L(L+k^2)}\right)^{k-2}.}
$$
The initial rank scans control the information needed to choose
representative slots. A centered incidence matrix on each coordinate
controls mutual hits. For each bin choose the earliest donor whose
sparse forms are rare at any applicable cutoff. This covers all
later targets of that bin. For the remaining slots, one structured
donor per cutoff suffices. Their costs telescope as the domain
shrinks. Finally a rank scan with capped degrees counts subwords
in the union of the decoded domains. The two costs in the divisor
are equal at $k=\sqrt L$, where the base improves on the weighted
count by a factor of order $\sqrt L$.

**Joint compression.** The [three-round argument](../lemmas/incident-iteration.md)
retains earlier domains for sampling and replaces the divisor
$L+k^2$ above by $L+k\sqrt L$. The [joint energy argument](../lemmas/joint-flag-compression.md)
improves the draft result for $k\to\infty$, $k=o(L)$ to
$$
 \boxed{R(k,t)\ge t\left(\frac{c t}{L(L+k\log^2 k)}\right)^{k-2}.}
$$
At each scale a large collection of targets with mutual hits
forces additive structure in the law on whole flags. Sampling
from those pieces transmits a new domain without retaining the
old descriptions. The argument uses separate tests on the point
marginal, nested cutoffs for large incidence rates, and adaptive
exposure to bound the total number of lost positions. It improves
the one-round base by an unbounded factor for $\sqrt L\ll k\ll L$.

**A single logarithm.** The [revised proof](../lemmas/single-log-incident.md)
gives, for $k\to\infty$ and $k=o(L)$,
$$
 \boxed{R(k,t)\ge t\left(\frac{c t}{L(L+k\log k)}\right)^{k-2}.}
$$
The [reverse scan](../lemmas/reverse-potential.md) passes forms
with high reverse hit rates to the next degree level. A single
bound on their union over the whole scan controls the new domain.
Before exposing donors, [empirical tests](../lemmas/entropy-recycling.md#fixing-low-forms-before-exposure)
fix which forms still need validation. A donor then has conditional
probability bounded below by a constant at every applicable cutoff.
One random stopping time suffices. These two changes leave only the
logarithm counting the compression scales.

For $L/\log L\lesssim k=o(L)$, $H_*\asymp Y_*$, so incident flags
reach $tB^{k-2}$ within $e^{O(k)}$. For $k\gtrsim L$ the binary
estimate already does so since $B\le e^{O(k)}$. Together these
give the joint construction ceiling throughout $k\gtrsim L/\log L$
with the field restriction in the [table](#approaching-the-construction-ceiling).
The uniform inequality there also covers sequences alternating
between the two ranges.

In fact over all $k=o(L)$ with $k\to\infty$, the log advantage
of the incident bound over the nonincident ceiling $tB^{k-3}$ is
$$
 \log B-(k-2)\log(H_*/Y_*)+O(k)=(1+o(1))L.
$$
Indeed $k\log(1+L/k)=o(L)$. This removes the earlier crossover
inside that range. The remaining log gap for this proof to the
joint ceiling is
$(k-2)\log(1+L/(k\log k))+O(k)$.
At $k=o(L/\log L)$ a further gain requires more than a bound
on the final domain size in this argument. The
[common-domain obstruction](../lemmas/incident-domain-scan.md)
attains the $qd(\log q)^2$ excess even for distinct labels and
all alternating-family caps at the stated lengths.

**Slowest rows.** The prime-field proof now gives, for $3\le k\le\sqrt{\log t}$,
$$
 \boxed{R(k,t)\ge t\left(\frac{ct}{B_t\log t}\right)^{k-2},\qquad
 B_t=k^2\log\log t.}
$$
The [two projections](../lemmas/slow-incident-geometry.md) first
cover most hidden points by a controlled collection of lifts,
then isolate points within it. [Splitting by side sizes](../lemmas/slow-projection-cost.md)
and [sharing domains across bands](../lemmas/hybrid-slow-rows.md)
gave a cubic dimension cost. The revised
[projection tree](../lemmas/balanced-projections.md) uses the known
domain to isolate points directly and charges each node at its
current dimension. [Shorter blocks](../lemmas/cheap-blocks.md)
reduce the exposure cost. The [quadratic estimate](../lemmas/quadratic-rows.md)
combines these changes by encoding the expensive positions of the
first scan as a consistent subword. A
[mesh varying with depth](../lemmas/thin-scales.md) permits a
coarser grid where the projection calls are cheaper, reducing
the logarithmic losses. The [short-batch refinement](../lemmas/short-batches.md)
then saves one further factor of $\log\log t$. It controls
maximum degrees through each projection and uses the stronger
open-band exclusion before conditioning on a rare donor.

The [common quotient argument](../lemmas/intermediate-refresh.md)
projects all bins of an open band into a single bounded dimension.
Use the [ordered estimate of Davis](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/ordered/)
there and lift the two sides in opposite time orders, paying
successive differences of the labels. This removes the term
$k(\log\log t)^2$ in the short-batch divisor. The gain in the
base diverges for $k=o(\log\log t)$ relative to that draft.

This argument still uses the external geometry and moment proofs
in dimensions two through five. The [input note](../lemmas/sparse-pair-input.md)
and [degree propagation](../lemmas/drop-path.md) check their scales. For growing
$k=o(\sqrt{\log t/\log\log t})$ we have $B_t=o(\log t)$, a
diverging base gain over the single-log bound.
The gap in log order to the joint ceiling in this range is
$(k-2)\log(B_t/(kY_*))+O(k)$.
From $k\asymp\sqrt{\log t/\log\log t}$ up to $k=o(L/\log L)$
the single-log bound still leaves the gap displayed above.
The first coarse projection can still cost $O(qP\sigma d^2)$
even for a single central band. The common quotient requires
the small domains already supplied by that coarse step. With
full domains the same singleton argument does not yet reduce the
dimension. Varying the exposure schedule alone also leaves the
initial scan charge $d^2\sigma/\kappa$ in place.

**Other adjacency tests.** Allowing cyclic triples locally still
left ordered sublists subject to the nested obstruction in the
approach tried here. The block-matrix proposal retained a scalar
incidence test, while the real bilinear constructions lost edge
density when enforcing the clique cap. These attempts gave no
competitive bound or general exclusion of other rules.
