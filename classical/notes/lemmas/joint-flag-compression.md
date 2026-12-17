# Refreshing the incident domain using additive energy on pairs

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. Natural logarithms.
[Regime comparison](../targets/growing-flags.md#slow-row-refinements) ·
[One round](incident-law-compression.md) · [Three rounds](incident-iteration.md).

Let $L=\log(t/k)$, $k\to\infty$, $k=o(L)$. This argument gives
$$
 \boxed{R(k,t)\ge t\left(\frac{c t}{L(L+k\log^2 k)}\right)^{k-2}.} \tag{1}
$$
The gain over three rounds is unbounded for $\sqrt L\ll k\ll L$.
The proof replaces each message completely. To do this we need a
short description of the samples that detect mutual hits. A large
set of targets with mutual hits forces additive energy on the
**joint** law of a donor flag. We use a separate additive argument
on its point marginal for the ordinary forward test.

Use the ordered incident construction of the one-round note. Take
$q$ a power of two, $\sigma=\log q$, $d\to\infty$, $d=o(\sigma)$,
$J=d\sigma$, $D=(d+1)\sigma$, $h=\lceil\log_2(2d+2)\rceil$ and
$$
 t=\lceil CqD(h^2+\sigma/d)\rceil,\qquad
 N=\lfloor t q^{d-1}e^{-Ad}\rfloor .
$$
Here $t$ temporarily means the construction threshold. We show that
the probability of an independent $t$-set is less than $e^{-t}$.
If this fails, choose a consistent word as in [§2 of the one-round
proof](incident-law-compression.md#2-initial-information-budget).
Every further subsequence $F$ of random length $n$ satisfies
$$
 H(F)\ge (J+Ad)\mathbb E n-3t. \tag{2}
$$
All test failures below are charged by number of lost slots in
expectation. All constants in the estimates preceding the choice
of $C,A$ are independent of them.

## 1. Joint pieces

Write $(a,b)$ for a donor and $(x,y)$ for the target. Put
$p(y)=\Pr(a\perp y)$, $r(x)=\Pr(x\perp b)$,
$m(x,y)=\Pr(a\perp y,x\perp b)$ under the donor law.
Use $\tau=q^{-4/5}$. Suppose $K\ge\sigma$ and a donor distribution
has at most $e^{J+O(K)}$ flags in its support and maximum atom
$e^{-J+O(K)}$. The constants here are fixed. There is either

* a disjoint collection of pieces of total mass at least $1/2$,
  each of mass at least $e^{-O(K)}$, with vector representatives
  of the flags of each piece in a binary affine space of size
  $\le e^{J+O(K)}$ in $\mathbb F_q^{2(d+1)}$, or
* a residual law of mass at least $1/2$ before normalization, for
  which fewer than $e^{J-10K}$ targets satisfy
  $p,r\le\tau$ and $m\ge 10^{-10}/q$.

For the proof work with the normalized residual while its original
mass is at least half. If the second alternative fails take all the
displayed targets, fixing vector representatives. For each of them,
summing the character expectations
$\mathbb E(-1)^{\operatorname{Tr}(s a\cdot y+z b\cdot x)}$
over $s,z\ne0$ gives
$$
 q^2m-q(p+r)+1\ge c_1q
$$
for an absolute $c_1>0$ eventually. Thus some frequency $(sy,zx)$
has expectation at least $c_1/q$. The frequencies for different
projective pairs are distinct. Discard atoms smaller than
$e^{-J-C_1K}$, with $C_1$ sufficiently large so that the total
discarded mass is $o(1/q)$. Split the remaining atoms into $O(K)$
dyadic groups. For each frequency some group contributes at least
$c_2/(qK)$ to the original expectation. A common group does so
for at least a fraction $1/O(K)$ of the frequencies. Let $X$ be
its set of vector representatives and $w$ its weights. Then
$|X|=e^{J+O(K)}$ since its mass is at least $c_2/(qK)$, and
$\max w\le 2/|X|$. With the unnormalized Fourier transform,
the additive energy of $X$ is at least
$$
 (|X|/2)^4 e^{-2D}\sum_\xi |\widehat w(\xi)|^4
 \ \ge\ e^{-O(K)}|X|^3.
$$
The first inequality follows by expanding weighted additive
quadruples. For the second use $D-J=\sigma\le K$.
The same [polynomial BSG and binary covering theorems](binary-flag-compression.md#1-describing-samples-from-a-sparse-pair)
as in the binary piece lemma give a subset of size
$\ge e^{-O(K)}|X|$ in one binary affine space of size at most $|X|$.
Dyadic comparability gives the required mass. Remove that piece
and repeat. No provisional discards are removed in later iterations.

## 2. Scales and histories

Maintain a word and a message of at most $qD\Delta$ nats giving
its length and one common domain of size $\le e^{J+\Delta}$.
Start with $\Delta=D$ and no message. Halve $\Delta$ while
$K=\eta\Delta\ge\sigma$, with $\eta$ sufficiently small and fixed.
There are at most $h$ rounds. Take a second small constant $\beta$
and let $\kappa=\max(\sigma,\beta K/h)$.

Use the [common-domain scan](incident-law-compression.md#1-covariance-and-the-last-scan)
on this domain, updating only on expensive slots. As in the
[coarse scan](incident-iteration.md#1-scales-and-temporary-scans),
use degree levels $e^{j\kappa}$ and allow the moving threshold to
range across one level. The reverse-heavy case contributes
$O(q^{d-1} e^\kappa)$, so every cheap domain has log size at most
$$
 J_* = J+O(d+(\kappa-\sigma)).
$$
The number of expensive slots is $O(qD\Delta/\kappa)$.
Only these are recorded in full, costing at most $\Delta$ extra
nats each over $J$, then omitted. This scan works also in the
initial round with the full domain.

Use the [degree labels](incident-iteration.md#2-endpoint-bounds-from-arbitrary-domains)
on the cheap domain at each slot. For both endpoints round
$J-\log(\text{degree})$ up on a grid of mesh at most $K$ in
$[\sigma,J]$, clamping first. Take a grid symmetric under
$u\mapsto D-u$ with $O(D/K)$ levels. For form label $u$ and
point label $s$ we get endpoint counts at most $e^{u+O(\kappa)}$
and $e^{s+O(\kappa)}$, and partner counts at most
$e^{J-u+K+O(1)}$ and $e^{J-s+K+O(1)}$ respectively. Include these
labels, masks and the old message in the temporary history. As in
the coarse scan, by (2) the expected joint deficit relative to
$J_*$ per remaining slot, summed over the word, is at most
$$
 B=O(qD\Delta^2/\kappa+t(d+\kappa-\sigma)). \tag{3}
$$
Here masks and labels cost $O(t\log(d+1))$. The bound also holds
for the sum of marginal deficits and the total correlation after
adaptive exposures, in expectation.

Trim flags with probability above $e^{-J+4K}$. At each slot
this costs $O((1+\delta_i)/K)$ in probability for marginal deficit
$\delta_i=J_*-H(F_i)$, since $d=o(\sigma)$ and $\kappa-\sigma\le\beta K/h$.
Use a large fixed $M$ below. If $s+u>D+MK$ call the slot high
and trim the endpoint atoms above $e^{7K}$ divided by $e^s,e^u$
respectively. The partner counts make the additional loss $O(e^{-K})$.
For the remaining reciprocal slots trim above $e^{(M+30)K}$
divided by $e^{D-u},e^u$. Here the product of a heavy endpoint
set size and the opposite support size is at most $e^{D-20K}$.
Incidence mixing followed by the joint cutoff gives additional
loss $O(e^{-K})$. Ignore slots losing more than half. The total
expected loss is $O((B+t)/K)$.

## 3. Donor events

Use the [nested tests](incident-iteration.md) in both orientations
for reciprocal slots. In each exact bin $u$ form the mixture of
normalized trimmed point laws over nonignored slots, with equal
weights. At cutoff $v$ call a form low if it has hit rate below
$q^{-9/10}$ in **every** bin $u\le v$. The complementary set has a
public cover of size $e^{v+O(K)}$ by testing each bin once with
$O(Dq^{9/10})$ raw samples and taking unions. This uses the first
test of [§3 of the one-round proof](incident-law-compression.md#3-trimming-and-cheap-tests),
since the point atom bound in bin $u$ is $e^{O(K)+u-D}$.
A slot in that prefix is eligible if the original mass on trimmed
low flags is at least $.001/h$. Ineligible slots use the cover.
The cost beyond trims at a given slot across **all** ineligible
cutoffs is at most $.001/h$ since the low sets are nested.

For each eligible slot and cutoff pair start with its law conditioned
on trimmed low flags. For each high slot use just its trimmed law.
All have atom bound $e^{-J+5K}$ and support size $\le e^{J+K}$
eventually. Apply §1. If it gives pieces, take their union. If
it gives a residual take that residual as a single component.
For high slots use these components as they stand. In particular
the constants in the joint lemma and the atom inflation $e^{C_3K}$
in conditioning on one component are independent of $M$. Choose
$M>2C_3+100$.

For reciprocal slots classify each component separately by its point
marginal. If there are fewer than $e^{u-(M+50)K}$ forms with hit
rate below $10^{-6}/q$ call it type II. Otherwise use the uniform
law on $\lceil e^{u-(M+50)K}\rceil$ such forms. Apply the binary point
piece lemma to this opposite law and the component point law,
with point support bound $e^{D-u+O_M(K)}$. The size product is
$e^{D+O_M(K)}$ even with rounding, both atom bounds hold with
parameter $C_4K$ for a sufficiently large constant, and their
incidence probability is at most $10^{-6}/q$. Here $K\ge \sigma$
and $d=o(\sigma)$ suffice for the lemma's scale requirement.
Call this component type I. Keep the component unchanged
for the joint test. For its separate point test use the binary
pieces of total point mass at least $.8$.

Keep the heavier type by total probability. This defines an event
of original mass at least $.0002/h$ for each eligible slot and
cutoff. The corresponding law is a mixture over retained components,
weighted by mass. When §1 returns the residual, no subsequent
conditioning changes its joint law.

Apply the [earliest donor rule](incident-law-compression.md#4-choosing-donors-and-decoding).
For each reciprocal bin take the first type II slot at any eligible
cutoff. All later positions of that bin use this donor. Among slots
remaining before these donors, or all positions of a bin without one,
take the first eligible type I donor per cutoff over its prefix of
bins. Every other eligible slot there follows this donor. Reverse
time and exchange the coordinates using labels $D-u$ for the
opposite orientation. For each high bin take the earliest nonignored
slot as donor.

Expose the union of chosen indices, $O(D/K)$ per exposure, only
after all choices at the current history. Repeat for $T=\lceil qKh\rceil$
exposures and stop just before a uniformly random one, omitting
earlier and current donors. By the total correlation identity in
the one-round proof this costs $O(qDh)$ positions and leaves
expected summed information against the selected vector at most
$B/T$. Require each realized target to have conflict probability
at most $\epsilon/(qh)$ against each appropriately ordered donor's
original law. Because conditional on a target the whole vector
avoids conflicts, the maximum of the separate probabilities is
bounded by the conditional divergence to the vector marginal.
The expected loss is $O_\epsilon(qhB/T)=O_\epsilon(B/K)$.
Choose $\epsilon$ so small that against the conditioned mixture
the conflict probability is at most $10^{-12}/q$.

## 4. Batches for a single selected donor

Draw $\ell=\lceil C_5\log(d+1)\rceil$ components independently
by mixture mass. Use fresh components and independent public sample
tables at every cutoff and orientation, even if an index is used
again. The exposure in §3 counts that index once. Conditional on
the history and the inherited domain the new test still has its
specified sampling law. In a batch write $p,r,m$
for the rates in its component. For a fixed target passing conflict
control, with probability at least $.999$ a batch has
$p-m\le10^{-8}/q$, by Markov. We first account for exceptions.

* For reciprocal donors the mixture average of $r(x)$ over the
  normalized trimmed point laws of **each** participating bin is
  at most $q^{-9/10}$ by the low condition. Hence for each batch,
  averaging over the batch and target values, $r(x)>\tau$ costs
  at most $q^{-1/10}$ times the bin size. This bounds the loss on
  any subset that the donor serves. In a type II batch the target
  is in the donor's bin. The probability of a trimmed target with
  $p<10^{-6}/q$ is at most $e^{-20K}$.
* For a high donor in bin $u$ with point label $s$, each component's
  point atom bound is $e^{(7+C_3)K-s}$ up to a factor two. Variance
  gives at most $O(e^{D+(7+C_3)K-s})$ forms with $p<1/(2q)$ or
  $p>\tau$. Multiplying by the trimmed target form atom cap gives
  negligible probability by $s+u>D+MK$. Interchanging the endpoints
  gives the same for $r>\tau$ using the target's point label.
* In a residual batch the probability of a trimmed target in the
  exceptional set from §1 is at most $e^{-6K}$.

Sum over donors, batches and both orientations before assigning
tests. The loss is $o(t/h)$ per round. Empirical tests using
$O(Dq^{9/10})$ raw samples can be taken to pass all rates above
$\tau$ and reject all rates below $\tau/4$, with error at most
$q^{-5}$ uniformly. Also make upper cutoff tests accepting rates
at most $\tau$ and rejecting rates above $3\tau$. This follows by
Chernoff and a union bound. For a reciprocal donor save the
large-$p$ form sets from every batch. Each has size $e^{u+O(K)}$
by variance. Return empty on overflow for each test.

**Joint validation.** For a batch from a joint piece draw
$\lceil C_6 qd/\ell\rceil$ independent flags conditional on that
piece. Pass a target if both upper cutoff tests accept and its
empirical mutual rate is at least $10^{-9}/q$. A residual batch
never passes this test. At $p,r\le\tau$ and $m\ge10^{-8}/q$
the failure probability on a piece is at most
$\exp(-\Omega(C_6d/\ell))$ apart from endpoint test errors.
Keep flags passing at least a quarter of the batches.

Condition on all batch components. For each piece the centered
tensor estimate (1) of the one-round proof gives at most
$e^{J+O(K)}$ flags with $p,r\le3\tau$ and $m\ge q^{-3/2}$,
since the centering terms are $O(q^{-9/5})$ and the joint atom
bound is $e^{-J+O(K)}$. Outside the union of these sets a passing
batch needs a binomial upper tail of probability at most
$\exp(-\Omega(C_6d\sigma/\ell))$ on the event of correct upper
cutoffs. Use independent samples for the upper cutoffs and the
mutual tests. A union bound over batch masks and all flags gives
overflow probability at most $q^{-4}$ for $C_6$ sufficiently large.
Thus the full-flag cap is $e^{J+O(K)}$.

**Forward validation.** For a type I donor at cutoff $v$ draw
one binary point piece per batch, by normalized mass within
its component. Draw $\lceil C_7 q(g+K)/\ell\rceil$ points on
that piece. Here $g$ is the gap from the preceding cutoff to
$v$ plus a fixed $O(K)$ allowance, starting at $D$.
The inherited form set has size at most $e^{v+g}$.
Pass a form in a batch at empirical incidence at most $1/(4q)$.
When $p<10^{-6}/q$, the probability of failure is at most
$5\cdot10^{-6}$ by Markov and the $.8$ coverage. Keep forms
passing at least a quarter of batches. Conditional on all selected
point pieces, variance gives at most $e^{v+O(K)}$
forms of incidence below $1/(2q)$ in any piece, using $u\le v$
and the conditional atom bound $e^{u-D+O(K)}$. Outside that union
a pass costs $\exp(-\Omega(C_7(g+K)/\ell))$ per batch. The expected
number of extra forms passing a quarter of batches is at most
$e^{v-10K}$ for sufficiently large $C_7$, since $\ell=o(K)$.
Markov permits a cap $e^{v+O(K)}$ with overflow probability $e^{-10K}$.

**Combining the tests.** Apart from the exceptional events already
charged, a batch with small conflict either has $p>\tau$, has
$p<10^{-6}/q$ in type I, or has $m\ge10^{-8}/q$ on a joint piece.
The first alternative is covered by the union of large-rate form
sets. Otherwise if at least half of the batches succeed in the two
validations collectively, at least a quarter succeed in the same
validation. For a fixed target the probability of at least half
the batches having excessive conflict or missing their applicable
test is at most $d^{-10}$ by independence and the individual error
bounds for sufficiently large $C_5$. Count only these failures,
without conditioning on absence of the separately charged exceptions.

Inherit the union of the mixture cover, large-rate sets and forward
cap at each cutoff, saving the result for its bin. Later slots served
by a type II donor use their own large-rate sets or a full-flag
success. Full-flag successes at any level require no further tests.
The inherited size bound is uniform because the output constant
in the forward cap is independent of $g$. Combine point and form
caps in each bin, intersect with incidence and take the union with
all full-flag caps. This gives one domain of size $e^{J+O(K)}$.
All errors summed over $O(d)$ tests and $h$ rounds are $o(t)$
apart from the explicit information, exposure, trim and ineligibility
losses.

## 5. Replacing the message

Send each batch's affine spaces by bases and translates in
$O(D^2)$ nats. Each joint or point sample then costs $O(K)$ by
public rejection sampling on its indicated space. Indeed maximum
atom times space size is at most $e^{C_8 K}$ in both cases.
Use independent public tables of length $\lceil e^{2C_8K}\rceil$
and send the first accepted index with acceptance probability
$e^{-C_8K}$, declaring failure by a bit on exhaustion. The
aggregate exhaustion probability is negligible since $K\ge\sigma$
and $d\le\sigma$. Samples for empirical large-rate and upper
cutoff tests are sent explicitly at $O(D)$ each. No private
probabilities or old domains are needed to decode the tests.
Fix public tables by averaging expected losses after the round.

There are $O(D/K)$ donors, with $\sum(g+K)=O(D)$ for the
forward tests by telescoping. Including masks for test types,
bin references, overflow bits and the word length, the new cost is
$$
 O\left(\frac{D}{K}\ell D^2(1+q^{9/10})
       +\frac{D}{K}qdK + qDK\right)=O(qDK).
$$
The first term is negligible by $D=O(\sigma^2)$ and the second
uses $d\le K$. These constants and the domain constant do not
depend on $\eta,\beta$. With $\eta$ sufficiently small both
bounds meet the invariant at $\Delta/2$. The old message can
now be discarded.

## 6. Losses and conclusion

By (3), expected losses per round besides $.002t/h+o(t/h)$ are
bounded by a constant depending only on $\epsilon,\eta$ times
$$
 qDh+qD K/\kappa+t(d+\kappa-\sigma)/K .
$$
The first term pays for exposure. The second includes the scan
deletions. The information and trim terms use $B/K$.
Summing gives
$$
 O_{\epsilon,\eta}(qDh^2/\beta+t\beta+t d/\sigma)
$$
since $K/\kappa\le h/\beta$ and the $K$ decrease geometrically.
Choose $\epsilon$ first, then $\eta$, then $\beta$ small, then $C$
large. As $d=o(\sigma)$, the final expected length is at least $t/2$.

At termination $\Delta<\sigma/\eta$. The last message and the
[common-domain count](incident-law-compression.md#1-covariance-and-the-last-scan)
give an entropy upper bound
$$
 J\mathbb E n+O_\eta(td+qD\sigma+qd\sigma^2)=J\mathbb E n+O_\eta(td).
$$
This contradicts (2) for sufficiently large $A$.
Finally take $d=k-1$ and dyadic $q$ within a factor two of a
sufficiently small constant times $t/[L(L+k\log^2 k)]$ in the
requested parameters. Then $\sigma\sim L$ and the constructed
threshold is a constant fraction of the requested one, proving (1).

The two logarithms above come from repeating the exposure and
from limiting the reverse-heavy part of the temporary scan. A
[single stopping time and a revised scan](single-log-incident.md)
remove one logarithm. The
[common-domain obstruction](incident-domain-scan.md) applies
to the last counting step at excess $\sigma$.
