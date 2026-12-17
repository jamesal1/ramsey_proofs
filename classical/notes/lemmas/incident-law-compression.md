# One round of binary compression for incident flags

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft for independent checking. See the
[slow-row target](../targets/growing-flags.md#slow-row-refinements),
[weighted scan](weighted-incident-ranks.md) and
[binary piece and validation lemmas](binary-flag-compression.md).
We use the two orientations and endpoint classification of the
[Davis foundations](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/foundations/).
All constants below are absolute. Logs are natural.

For powers of two $q$, let $\sigma=\log q$, $d\to\infty$, $d\le\sigma$,
$D=(d+1)\sigma$, $J=d\sigma$. Set
$$
 t=\lceil C q\sigma(\sigma+d^2)\rceil,\qquad
 N=\lfloor t q^{d-1}\exp(-A d)\rfloor .
$$
For sufficiently large fixed $C,A$, the iid incident list of length $N$
in $\mathrm{PG}(d,q)$ has probability below $e^{-t}$ of containing a
consistent $t$-tuple. As usual a conflict between $(a,b)$ and a later
$(x,y)$ means $a\perp y$ and $x\not\perp b$. All flags have incident
endpoints. The clique bound is $d$ by the span argument.

The proof uses three observations. Mutual hits at rate comparable to
$1/q$ are detectable with only $O(qd)$ samples if both individual hit
rates are at most $q^{-4/5}$. Large individual rates can be handled
with fewer samples. To prevent a large rate on the wrong endpoint,
we condition donors against a mixture of all target laws. Finally a
degree scan of a single common domain makes a log error $O(\sigma)$
in that domain affordable.

## 1. Covariance and the last scan

Let $L$ be the incidence matrix, $\rho=Q_{d-1}/Q_d$ where
$Q_j=\sum_{i=0}^j q^i$, and $B=L-\rho\mathbf1\mathbf1^\top$.
Then $\|B\|=q^{(d-1)/2}$ in Euclidean operator norm. For a donor law
$P$ on flags define
$$
 p(y)=P(a\perp y),\quad r(x)=P(x\perp b),\quad
 m(x,y)=P(a\perp y,\ x\perp b).
$$
Applying $B$ on each coordinate gives
$$
 \sum_{x,y}|m-\rho(p+r)+\rho^2|^2\le q^{2d-2}\|P\|_\infty . \tag{1}
$$
The sum even includes nonincident pairs. We also use
$\sum_y(p(y)-\rho)^2\le q^{d-1}\|P_a\|_\infty$ and its dual.

**Common domain scan.** Given any fixed set $S$ of flags of size
$\le q^d e^\Delta$, $\Delta\ge\sigma$, the number of consistent
words of length $n$ in $S$ is at most
$$
 \exp\{(J+O(d))n+O(qd\Delta^2)\}. \tag{2}
$$
Keep all flags in $S$ consistent with the prefix, and at each form
$y$ maintain the span of previous $b$ with $a\perp y$, of rank $s_y$.
Write $n_y$ for the remaining degree of $y$. Live points at $y$
annihilate that span. For a proposed next flag $(a,b)$ choose
$w=q^j\le n_b<qw$. There are at most $d+1$ such levels.
Use the potential
$$
 M(v)=\sum_{n_y\ge w}2^{-s_y}\min(n_y,v),\qquad w\le v\le qw .
$$
Choose the least $v$ with $M(v)\ge q^d$. If none exists there are
at most $2^d M(qw)$ choices since live ranks are at most $d$.
If $n_b<v$, then $v>w$, $M(v)=q^d$, and the count is at most
$2^d M(v)$. Both cases are cheap.

Otherwise draw $y$ proportionally to the summands of $M=M(v)$
and then $x$ uniformly among its live partners. The form, point
and joint maximum atoms are at most $v/M,1/w,1/M$. Price as cheap
any $(a,b)$ conflicting with probability below $1/(8q)$ into this
law. Indeed the possibilities are covered as follows.

* If $\Pr(a\perp y)<1/(2q)$, the number of such $a$ is
  $O(q^{d+1}v/M)$. There are at most $2^d M/v$ eligible $b$.
  Incidence mixing bounds the flag count by $O(2^d q^d)$.
* If $\Pr(x\perp b)>1/4$, variance gives $O(q^{d-1}/w)$ such
  $b$ with fewer than $qw$ partners each.
* Otherwise the centered term of (1) with roles interchanged has
  magnitude $\gg1/q$ for cheap flags. The count is
  $O(q^{2d}/M)=O(q^d)$.

At an expensive step at least $1/(8q)$ of the form weight gains rank
since a conflict certifies that $b$ is outside the previous span.
Thus $M(v)$ falls proportionally by at least $1/(16q)$.
All potentials at fixed arguments are nonincreasing. While $v=w$
this gives $O(q\Delta)$ failures since $M(w)$ starts at most $|S|$.
Once $v>w$ each failure forces the next feasible threshold to
increase by a factor at least $(1-1/(16q))^{-1}$, because
$M(v')\le(v'/v)M(v)$ for $v'\ge v$. This adds $O(q\sigma)$ failures
per level. Paying $J+\Delta$ for expensive choices and $J+O(d)$
for cheap ones, including level and type, proves (2).

## 2. Initial information budget

Suppose the claimed probability bound fails. Condition on existence
and select a consistent word of length $t$. For every further random
subword $F$ of length $n$ the union bound of the binary note gives
$$
 H(F)\ge (J+Ad)\mathbb E n-3t . \tag{3}
$$
Indeed at least $q^{2d-1}$ flags are possible per draw and any
specific word occurs with conditional probability at most
$e^t\binom Nn q^{-(2d-1)n}$.

Make the initial unweighted test of the weighted scan in each
orientation, updating spans **only on its failures**. Use the reverse
scan on the survivors of the first, reversing time and swapping sides.
Record masks, ranks and failed values. There are $O(qd^2\sigma)$
failures by the unweighted potential there. Their total price beyond
$J$ each is $O(qD^2)$ by the weighted offset estimate (2)–(3) there,
using the same updated spans on just the failure subsequence.
All masks and ranks cost $O(t\log(d+1))=o(qD^2)$ for fixed $C$.
Remaining slot domains are determined by this temporary history.
They have size $O(q^d)$, and are of two types.

* A scarcity success gives reciprocal endpoint bounds
  $O(e^{D-u}),O(e^u)$ for $\sigma\le u\le d\sigma$, using
  $u=\log |U_j|$ clamped to this interval and restoring orientation.
* Two popularity successes at ranks $r,s$ give endpoint bounds
  $O(q^s),O(q^r)$, and at most $2q^{d-s}$ partners per point
  and $2q^{d-r}$ per form. Put $u=r\sigma$.

Round $u$ up to a multiple of $\sigma$. Group into at most $d$ bins
per type. Include in the reciprocal type all cases $r+s\le d+100$,
allowing a factor $q^{100}$ in both bounds. Call the rest high.
Popularity cannot occur at rank zero. In a scarcity success the
variance estimate bounds the number of points by $O(q^{d+1}/|U_j|)$
and the number of forms by $|U_j|$. The ambient size $Q_d$ justifies
clamping. Rounding can enlarge a bound by at most a factor $q$.

Let $J_0=J+O(1)$ be the uniform log flag bound. For the remaining
word the expected deficit from $J_0$ per slot, summed jointly, is
$B_0=O(qD^2)$ by (3) and cancellation of $J$ on recorded slots.
This still holds after any adaptive exposures, by the chain rule.
At fixed history let $\delta_i=J_0-H(F_i)$ for unexposed slots.
The expected sum of these deficits and the expected total correlation
are each bounded by $B_0$.

At each round choose a vector $E$ of at most $O(d)$ unexposed
donors by the rules below using only the current laws. Expose their
values and repeat for $T=\lceil qd\sigma\rceil$ rounds. Stop just
before a uniformly random round, omitting from the target word
all previously exposed slots and that round's donors. The cost is
$O(qd^2\sigma)$ slots. At this history
$$
 \mathbb E\sum_{i\notin E} I(F_i;F_E)\le B_0/T. \tag{4}
$$
Here the sum is over still unexposed slots and information is at the
fixed history. Exposing a vector drops total correlation in expectation
by at least the displayed sum, which proves (4) by telescoping.

## 3. Trimming and cheap tests

At each history first trim each slot to joint atoms at most
$q^{-d+1}$, and endpoints of mass at most $q^{110}$ divided by
$e^{D-u},e^u$ respectively for reciprocal slots. For high slots
use $q^2$ divided by $q^s,q^r$. The removed mass is
$O((1+\delta_i)/\sigma)$. Indeed the joint bound follows by the
positive log likelihood estimate in the binary note. For high slots
the partner counts give marginal entropy deficits $\delta_i+O(1)$.
For reciprocal slots the too-heavy endpoint set times the opposite
domain has size $O(q^{d+1-10})$, hence at most $O(q^{d-5})$ flags
by mixing. Apply the joint cutoff. Ignore slots losing more than
half their mass. The total expected loss in slots and realized values
is $O((t+B_0)/\sigma)$.

For each target require conflict probability at most $\epsilon/(qd)$
against **every** appropriately ordered donor's original law, with
$\epsilon>0$ a sufficiently small absolute constant. The expected
number of failures is $O_\epsilon(qd B_0/T)$. Indeed conditional on a
target value the donor vector avoids all conflicts. Its divergence
from the vector marginal is at least the largest individual conflict
probability. Apply (4) and Markov. Thus any donor conditioned on a
set of mass $\ge c/d$ for fixed $c>0$ gives conflict at most
$\epsilon/(cq)$.

We use these public sample tests, with fresh randomness conditional
on all inputs. Put $\tau=q^{-4/5}$.

1. For any point law with maximum atom $\mu$, all forms with hit rate
   $\ge\tau$ can be covered up to pointwise error $q^{-5}$ by a set
   of size $O(q^{d-1}\mu/\tau^2)$. Use $O(D/\tau)$ raw samples,
   keeping empirical rates at least $\tau/2$. Chernoff and a union
   bound over all forms ensure all retained rates exceed $\tau/4$
   except with probability $q^{-6}$. Apply variance, returning the
   empty set on overflow. The dual test works too.
2. For any conditioned donor as above with joint maximum atom
   $\le q^{-d+2}$, targets with $p,r\le\tau$ and $m\ge10^{-8}/q$
   can be covered with pointwise error $e^{-10d}$ by $O(q^{d+3})$
   flags. Use $C_1qd$ raw samples and retain empirical mutual rates
   above $10^{-9}/q$. The miss probability is $e^{-\Omega(C_1d)}$,
   so choose $C_1$ sufficiently large. For true rates below
   $q^{-3/2}$ the upper tail
   is $e^{-\Omega(C_1 d\sigma)}$, allowing a union over all flags.
   Restrict the empirical set to low endpoint rates by additional
   empirical tests as in item 1, allowing true rates up to $3\tau$
   and accepting all rates at most $\tau$ with error below $e^{-20D}$
   by increasing the sample constant.
   Then (1) bounds the retained set by $O(q^{d+3})$ since the
   centering terms are $o(q^{-3/2})$. Return empty on overflow.

## 4. Choosing donors and decoding

For high slots in each bin take its first nonignored slot as donor
conditioned on trimming. For any later trimmed target in that bin,
$p<1/(2q)$ has probability $O(q^{d+1+4-r-s})$ by variance and
the target atom bound, where $s$ is the donor point exponent.
Both $p>\tau$ and $r(x)>\tau$ have negligible probability by the
same calculation using the appropriate point exponent. Here the
form exponent $r$ is common in the bin. Thus except for these events
and conflict failures, item 2 encodes the full flag.

For reciprocal slots use nested sets of bins $u\le v$ for
$v=d\sigma,(d-1)\sigma,\ldots,\sigma$. Skip empty sets.
At each cutoff use the equally weighted mixture of normalized
trimmed point laws of all nonignored slots in those bins.
Its maximum atom is $\le 2q^{110}e^{-D+v}$.
By item 1 with threshold $q^{-9/10}$ instead of $\tau$, encode
all forms hitting this mixture at least that often in a set of
size $e^{v+O(\sigma)}$. Call the other forms low at this cutoff.
A slot with trimmed low mass below $.001/d$ in its original law
can use that set, losing at most $.001/d$ probability beyond trims.
Otherwise it is eligible at $v$. Define all mixtures and eligibility
tests before selecting any donors.

For **each** eligible slot and cutoff pair, condition the slot
law on trimmed low flags. The following dichotomy provides a
further conditioning of mass at least $1/3$ within that law, writing
$a_0=e^{D-u}$ for its point scale.

* The point law is supported on binary pieces as in Section 1 of
  the binary note, each of mass $q^{-O(1)}$ or greater, with
  space size $O(q^{100} a_0)$ and conditional atom $q^{O(1)}/a_0$.
* Its set of forms with hit rate below $10^{-6}/q$ has size
  less than $e^u q^{-120}$.

Indeed extract disjoint pieces until half the mass is covered,
or stop on a residual of mass at least half if its normalized law
has the second property. If that property fails, use the uniform
law on its sparse forms (or a subset of size
$\lceil e^u q^{-120}\rceil$) as the opposite law in the binary
piece lemma. The size product is within $e^{O(\sigma)}$ of $e^D$,
including rounding, and the point support and atom bounds meet
that lemma with $K=C_2\sigma$ for an absolute constant. One piece
then has mass at least $q^{-O(1)}$ in the original conditioned law.
This proves the dichotomy, with all selected donor events having
original mass at least $.0003/d$.

**One donor per bin and one per cutoff.** In each bin $u$ take the
earliest slot of the second kind at **any** cutoff $v\ge u$, if
there is one. Fix one such cutoff for this donor. Use it for every
later slot of the bin, regardless of eligibility. These later slots
need no inherited form domain. The remaining slots in that bin,
strictly before the donor or the entire bin if none exists, are
of the first kind whenever eligible. At each cutoff take the earliest
eligible slot among all these remaining slots in its bins, if any.
It serves all their eligible slots at that cutoff. Omit all selected
donor positions from the final targets. Every applicable donor
therefore precedes its targets. Classifying the slot and cutoff
pairs uses only the conditional laws. Expose just the union of
selected indices in the information estimate.

For either kind the average $r(x)$ over the mixture at the chosen
cutoff is at most $q^{-9/10}$ by the low conditioning. Hence the
loss from $r(x)>\tau$ is at most $q^{-1/10}$ times the number
of slots at that cutoff per donor in expectation. This bounds
the loss on every subset, including the later part of a single bin.
Item 1 covers $p>\tau$ in a form set of size $e^{u+O(\sigma)}$
using the donor point atom bound $O(d q^{110} e^{-D+u})$.
Item 2 covers large mutual rates on the remaining targets as full
flags. Outside these tests, conflict control implies $p<10^{-6}/q$.
For a second-kind donor this costs at most $q^{-10}$ probability
per trimmed target of its own bin by the atom bound. Hence for
this later part of the bin we already have a final form cap at
the bin's own scale, or a full-flag success.

For the single first-kind donor at a cutoff apply the binary note's Section 2
filter to the inherited form domain. In that proof take the desired
scale $b=e^v$ and $K=C_2\sigma$. The only size inequality needed
is $q^{d+1}/a_0\le b$, true since $u\le v$. All sampled pieces are
already available. The result has size $e^{v+O(\sigma)}$ with
pointwise error $\sigma^{-8}$ and description cost
$$
 O(D^2\log\sigma+q\sigma(g+\sigma)),
$$
where $g$ is the preceding cutoff minus $v$ plus a fixed
$O(\sigma)$ allowance, starting at $D$ for the initial domain.
For the slots still requiring inheritance, take the union of the
mixture test, the first-kind donor's large-rate test and its binary
filter, omitting the last two if there is no such donor. Save this
domain for bin $v$ and pass it to the next cutoff. The constant
in its size bound is uniform since the binary filter's output
cap is independent of $g$. Set full-flag successes aside immediately.
Repeat with time reversed and endpoints interchanged, using labels
$D-u$. In each original bin unite its two possible final caps per
orientation. The two endpoint caps multiply to $e^{D+O(\sigma)}$.

## 5. Accounting

There are $O(d)$ donor choices and raw tests. The sum of $g+\sigma$
over cutoffs is $O(D)$ by telescoping.
Thus total description cost is
$$
 O(d\cdot qdD+q\sigma D+dD^2\log\sigma)=O(td).
$$
This includes counts and test labels. Each raw sample costs $O(D)$,
and $Dq^{9/10}=o(qd)$. Intersect all bin products with the incident
flags and unite these and all full-flag caps into one common domain
of size $q^d e^{O(\sigma)}$, since $d\le\sigma$.
The decoder needs only test descriptions and public randomness.
Use one extra bit per test to indicate an empty result on overflow
or truncation. No private atom bounds need to be transmitted.
As in the binary note fix the public tables by averaging expected
losses. Union bounds over the $O(d)$ tests cost $o(t)$ slots since
$d\le\sigma$ and $d e^{-10d}=o(1)$. The low-mass losses cost at
most $.002t$ across the two orientations. The other losses total
$$
 O_\epsilon(qd^2\sigma)+o(t),
$$
including exposures, ignored slots, conflict failures and the
initial scans. For sufficiently large $C$ the retained subword has
expected length at least $t/2$.

By (2) with $\Delta=O(\sigma)$ and the description cost, this
subword has entropy at most $J\mathbb E n+O(td)$, including its
length, since $qd\sigma^2\le td/C$. This contradicts (3) for
sufficiently large $A$. In the loss estimates choose $\epsilon$
first, then $C$ large enough for the retained length, then $A$.
The initial deficit bound used only the lower bound (3) with
the positive $Ad$ term dropped.

For $k=d+1$, $L=\log(t/k)$ and $k\to\infty$, $k=o(L)$, choosing
a dyadic field of order a small constant times
$t/[L(L+k^2)]$ gives
$$
 R(k,t)\ge t\left(\frac{c t}{L(L+k^2)}\right)^{k-2}.
$$
Here $\sigma\sim L$ and the constructed threshold is a constant
fraction of the requested one. The base improves on the weighted
scan by an unbounded factor for $k=o(L)$. The two terms
in the new denominator reflect the binary filtering and the
raw validation plus exposure costs. No optimality is claimed.
