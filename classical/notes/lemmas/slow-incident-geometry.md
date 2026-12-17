# A polynomial dimension cost for slow incident rows

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Growing flags](../targets/growing-flags.md).
Research draft. All logarithms use base $e$.

**Status and dependency.** The [fixed-dimensional input](sparse-pair-input.md)
uses the [OpenAI sparse-pair proof, §§3–4](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/paper.pdf)
only for projective dimensions $2,3,4,5$. The companion note checks
the scale hypotheses for this use. The preprint's geometric and
moment arguments remain external inputs. The extra factors of $Y$
in the cost let us keep the original growing batch count, removing
the dependency on the [Davis constant-batch modification](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/sparse-pairs/).
The scan, exposure,
core, integer-band and high-rank arguments follow the Davis project
[foundations](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/foundations/)
and [proof](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/proof/).
The changes here are a pair of projections dropping a fixed fraction
of the dimension at each recursion, a simpler bisection allowed to
lose a logarithm, and explicit control of the dimension in the
remaining estimates. No growing-dimensional version of the project's
ordered projection or short-row estimates is assumed.

Let $q$ tend to infinity through primes, $2\le d\le (\log q)^{1/20}$,
and put
$$
 \sigma=\log q,\quad Y=\log\sigma,\quad W=d+Y+2,\quad
 \kappa=W^{20},\quad n_*=\lceil q\sigma\kappa\rceil,\qquad
 N=\lfloor q^d\sigma\rfloor.
$$
Sample $N$ independent uniform incident point and dual point pairs
$(a_i,b_i)$ of $\mathrm{PG}(d,q)$. Join $i<j$ when $a_i\perp b_j$
and $a_j\not\perp b_i$. In a clique each new point escapes the span
of its predecessors by the preceding form, and the final form
annihilates them all. Thus the graph excludes $K_{d+1}$.

**Claim.** Uniformly in this range,
$\Pr(\alpha\ge n_*)<e^{-n_*}$ for all sufficiently large $q$.
Consequently for $3\le k\le (\log t)^{1/20}$, $B=k+\log\log t+2$,
$$
 R(k,t)\ \ge\ \frac{t}{C B^{20}}
 \left(\frac{t}{C\log t\, B^{20}}\right)^{k-2}. \tag{1}
$$
Indeed take $d=k-1$ and by Bertrand choose a prime between
$t/(4\log t\,B^{20})$ and $t/(2\log t\, B^{20})$. Then
$\log q=\log t-O(\log\log t)$, $d\le (\log q)^{1/20}$ even at
the upper endpoint by the unit slack, and $n_*\le t$. This keeps
the incident exponent and saves over the [weighted scan](weighted-incident-ranks.md)
for growing $k$ in this range, since $B^{20}=o(k\log t)$. The
exponent 20 is chosen for slack. For each fixed $k$ there are
stronger bounds.

## 1. The static geometric lemma

Let $W^3\le K\le C\sigma W^{-13}$
and $P=K Y^3$. For known point and dual point domains $U,V$
in projective dimension $d$ let hidden nonempty $S\subseteq U$,
$T\subseteq V$ satisfy
$$
 |S||T|\ge q^{d+1}e^{-C K},\qquad
 e(S,T)\le C W^{-10}|S||T|/q. \tag{2}
$$
Here $e$ counts incidences and $C$ is fixed. Put
$x=\log(|U|/|S|)$, $y=\log(|V|/|T|)$. Using public random tables,
one can describe subdomains (caps) of $U,V$ of sizes at most
$C' q^{d+1}/|T|,C' q^{d+1}/|S|$, each covering at least $.99$
of the corresponding hidden set, for
$$
 O\big(W^7 qP(x+y+Y)\big) \tag{3}
$$
nats. Failure has probability at most $e^{-\Omega(q)}$. A fixed
point of either domain incident to at most $c_*/q$ of the opposite
hidden set, for a sufficiently small absolute $c_*>0$, is rejected
by a produced test with probability at most $\sigma^{-100}$.
This last property is needed even for points outside the hidden sets.

In dimension $j$, put $Q_j=1+q+\cdots+q^j$. The incidence matrix
times its transpose is $q^{j-1}I+Q_{j-2}\mathbf 1\mathbf 1^t$.
Thus mixing has error at most $q^{(j-1)/2}\sqrt{|S||T|}$ about
density $Q_{j-1}/Q_j$. In particular sparse pairs have product at
most $C q^{j+1}$. Also the squared deviations of a point law's
hyperplane masses from that density sum to at most
$q^{j-1}$ times its largest atom.

We first detail validation. Given a known set $A$ covering at
least $.9$ of $S$ with $|A|\le |S|e^{O(K)}$, sample
$h=\lceil C_1 q(y+Y)\rceil$ times uniformly from $A\cap S$ and
retain points of $V$ having fewer than $h/(5q)$ hits. Variance
leaves at most $O(q^{j+1}/|S|)$ points with true hit probability
below $1/(2q)$. The expected number of others retained is at most
$|V|e^{-\Omega(h/q)}=o(|T|)$. The expected fraction of $T$ lost
is $o(1)$ by Markov provided the incident fraction is $o(1/q)$.
Thus with probability at least $.9$ both cap size and $.99$ coverage
hold. Send the index of the first row from public independent uniform
proposals on $A$ lying in $A\cap S$ and meeting both criteria.
$\lceil e^{C_2 hK}\rceil$ proposals give failure $e^{-\Omega(q)}$.
The accepted law is the ideal one conditioned on the two tests.
Binomial tails with $C_1$ large therefore give the pointwise bound
above. Starting from this second cap, validate the other direction
with $x$ in place of $y$. Its size ratio is $e^{O(K)}$ by the
product bound from below. All pointwise bounds apply conditionally
on readiness, with fresh tables. Only the two final tests are used
to restrict targets.

**Fixed input.** At a leaf $2\le j\le5$ use just the $.99$ coverage
and size conclusions of the [leaf estimate](sparse-pair-input.md) at cost
$O(qP(x+y+Y))$ for product $\ge q^{j+1}e^{-O(K)}$ and incidence
fraction $O(W^{-3}/q)$. Apply fresh validation to its first
cap as above, so no pointwise conclusion is imported.

**Two projections.** At a node of dimension $j\ge6$, interchange
sides if needed so $|S|\le |T|$, and put
$m=\lfloor(j-2)/4\rfloor$. Project the first space to the quotient
by a uniform vector $m$-subspace $H$ (discard points in $H$), and
cut the second space by $H^\perp$. Incidence with the cut is
preserved. Each point on the second side survives with probability
$(1+o(1))q^{-m}$, with nonpositive covariance for distinct points
by counting ordered pairs in a random subspace. Both $T,V$ have
cut sizes within factors $.99,1.01$ of their sizes times $q^{-m}$
with probability $1-o(1)$ since
$|T|\ge q^{(j+1)/2}e^{-O(K)}$. A first point is in the center
with probability $O(q^{m-j-1})$. Two distinct points can collide
only if their joining line meets the center, with probability
$O(q^{m-j})$ by a union bound. Since $|S|=O(q^{(j+1)/2})$,
the expected fraction of $S$ lost by projection is $o(1)$.
Also the expected remaining incidence count is at most
$(1+o(1))q^{-m}e(S,T)$. By Markov choose a center losing at most
$.01$ of $S$, meeting the cut estimates and having incidence count
at most $1.5 q^{-m}e(S,T)$. This argument includes zero incidences.

Apply the recursion in dimension $j-m$ with the projected and cut
domains. Lift the first cap to its preimage in $U$, giving a known
$A_1$ covering at least $.97$ of $S$ (count at least one preimage
per covered projected point), with
$$
 |A_1|\le C' q^m q^{j+1}/|T|\le q^m |S| e^{O(K)}.
$$
Here and below fixed cap constants may be enlarged. Choose a
**fresh** center of the same dimension. For any $s\in S\cap A_1$
its chance of being discarded or sharing a fiber with any other
point of $A_1$ is at most
$$
 O(q^{m-j-1}+|A_1|q^{m-j})\le q^{2m+(1-j)/2+o(1)}
 \le q^{-1/2+o(1)}.
$$
Choose the center with the same cut and incidence-count bounds
against the original sets, losing at most $.01|S|$ from
$S\cap A_1$ by this isolation test. Use the images of the singleton
fibers of $A_1$ as the known first domain, and the images of the
surviving points of $S\cap A_1$ as the hidden first set. Recurse
again. The lifted first cap now uses **one** point per fiber,
covers at least $.9$ of $S$, and has size $O(q^{j+1}/|T|)$.
Validate in both directions from it. This refreshes the cap
constants independently of depth.

Each child increases $x+y$ by $O(1)$ at most. The product deficit
in logs increases by $O(1)$ and the incidence fraction relative
to $1/q$ grows by at most a factor two. Since $m\ge j/9$, the
depth is at most $9\log d+1$ and the number of nodes $O(d^7)$.
Thus (2) suffices throughout, the relative incidence staying
$O(W^{-3})$, and the additive $O(\log d)$ in the gaps is $O(Y)$.
Centers, side choices and sizes take $O(d^2\sigma)$ nats per node,
absorbed in (3). All center choices may be transmitted by bases,
with quotient coordinates fixed canonically. Union bounds over
the recursive calls prove the failure estimate.

## 2. Entropy budget and exposure

Suppose the tail claim fails and condition on the event
$\alpha\ge n_*$. Choose a consistent tuple of length $n_*$.
For any further random subsequence $F$ of length $n$, a prescribed
tuple has probability at most
$e^{n_*}\binom Nn (Q_d Q_{d-1})^{-n}$. Therefore
$$
 H(F)\ge d\sigma\,\mathbb E n+
 \mathbb E[n\log(n/(e q\sigma))]-n_* . \tag{4}
$$
Maintain a context of entropy at most $\Lambda$ giving the length
and a domain of at most $q^d e^\Delta$ flags per slot. Start with
$\Lambda=0,\Delta=d\sigma$. Let
$$
 D=1+\log W+\Lambda/n_*+W^3\Delta/\kappa,\quad
 K=DW^3,\quad P=K Y^3,\quad
 T_0=\lceil qK W^{14}\rceil,\quad M=4T_0 .
$$
A deterministic upper bound for $D$ can always be used. We will
achieve $D'\le4\log W+D/W$, stopping at $D\le6\log W$.
Consequently $K\ge W^3$ and $K\le O(W^3\log W+\sigma W^{-13})$
throughout, within the static range since
$W^{16}\log W=o(\sigma)$. Here $M$ denotes block size,
and $n_*/M\le\sigma^2$ for large $q$.

**Marking.** Apply the two scans in the cited foundations §2.
In forward order each dual point $y$ stores the span of earlier
expensive forms whose points annihilate $y$. At $(a,b)$ this
span at $b$ is annihilated by $a$. Among levels of rank at most
the current rank $r$ at $b$ use a largest level $Z_l$. If $b$
belongs to at least $|Z_l|/(16q)$ stored spans there, call the
flag popular. Otherwise if $a$ hits at most $|Z_l|/(8q)$ members
of $Z_l$ call it poor. Mark all others expensive and update
spans. For each expensive step the cumulative count through $l$
drops by a factor at most $1-1/(16(d+1)q)$, and never increases.
Summing the log costs through the $d+1$ levels of initial size
$Q_d$ gives $O(q\sigma W^3)$ expensive positions including
the reversed scan with the systems exchanged.

Popular $b$ have at most $32q^r$ choices by membership counting,
with at most $2q^{d-r}$ partners each. Poor flags have at most
$Cq^{d+1}/|Z_l|$ first points by variance and $|Z_l|$ possible
second points. Mixing bounds every remaining slot by
$e^J$ flags with $J=d\sigma+O(1)$. The temporary history includes
the old context, two rank and type masks in
$(2\log W+O(1))n_*$ nats and the $h$ expensive flags at cost
$(d\sigma+\Delta)h$. Thus
$$
 H(F)\le d\sigma\mathbb E n+
 (2\log W+O(1))n_*+\Lambda+O(q\sigma W^3\Delta). \tag{5}
$$
By subtracting (4), the expected deficit of the remaining joint
law from $(n-h)J$ given that history is $O(n_*D)$. The same holds
on any history-determined subset by subadditivity.

Drop the expensive slots. As in the foundations, each poor
orientation gives marginal domain bounds
$A_i=C e^{(d+1)\sigma-u_i}$, $B_i=C e^{u_i}$, using
$u_i=\log|Z_l|$ clamped to $[\sigma,d\sigma]$, reflected about
$(d+1)\sigma/2$ for the reverse scan. When both scans are popular
of ranks $r,r'$ use $u_i=r\sigma$ if $r+r'\le d+1$.
Otherwise keep a separate high class per pair. Such slots have
at most $Cq^{r'},Cq^r$ endpoint choices and at most
$2q^{d-r'},2q^{d-r}$ partners respectively. Split the reciprocal
slots into classes by $|u_i-r\sigma|\le 10K$ and the intervening
open intervals.

**Exposure.** Divide each class in order into blocks of size $M$,
dropping incomplete blocks. For $T_0$ rounds draw one unused index
uniformly from each full block, revealing the fresh vector after
each draw. Before revealing it write $E$ for these indices,
$\delta_v=J-H(F_v)$ and $I_v=I(F_v;F_{E\setminus\{v\}})$ at
the current conditional law for each unexposed $v$. For one
deterministic round the expected sum of
$1+\delta_v+T_0 I_v$ is $O(n_*D)$, and the sum on $E$ is
$O(n_*D/M)$. Indeed exposure decreases expected joint deficit,
and the decrease in total correlation pays $\sum_{v\notin E}I_v$
by the chain rule. Omitting the representative of $v$'s own block
makes its information independent of the choice there, equal
to $I_v$ when selected and at most $I_v$ otherwise. Selection
costs a factor $O(1/M)$, also for $1+\delta_v$. Average over
rounds, using the same round for both estimates. Couple two
passes with disjoint previous choices and the same fresh index
in each block by uniform sampling without replacement. Every
target has an unexposed pass. All laws below are evaluated within
one pass before any selection involving both histories.

**Trimming.** Use good endpoints and nonheavy flags from the
foundations §4. Remove atoms above $e^K q^{-d}$, endpoints of mass
below $e^{-K}$ divided by their domain bound or conditional heavy
mass above $.02$, and marginals above $e^{6K}$ divided by $A_i,B_i$
in reciprocal classes or above $e^K/q^{r'},e^K/q^r$ in high classes.
The cost per slot is $O(e^{-K}+(1+\delta_v)/K)$. Indeed positive
log density above uniform has expectation at most deficit plus
$O(1)$ by integrating its negative tail. High marginal deficits
are bounded by $\delta_v+O(1)$ by the partner counts. Reciprocal
overlarge marginals paired with the opposite domain give
$O(q^d e^{-3K})$ flags by mixing, so only $O(e^{-2K})$ mass
besides heavy flags.

For a good first endpoint $a$, let $V_i(a)$ be the intersection
of kernels of all tests $z$ with conditional probability at most
$\rho=.01/(d+1)$ that $z$ misses $b$. The dual core $U_i(y)$
is defined symmetrically. All dimensions of subspaces below are
vector dimensions. A basis of tests shows each core contains
at least $.99$ conditional mass, hence $.97$ nonheavy mass.
Under the product law at earlier $a$ and later $y$, conditional
probability at most $\rho^2$ of $c\not\perp b$ implies
$U_j(y)\subseteq V_i(a)^\perp$ by Markov. The numbers of
nonheavy partners force respective dimensions of $V_i,U_j$
at least $r,d+1-r$ in the band about $r\sigma$, and
$r,d+2-r$ in the open band immediately below. For instance
the first needs at least $c e^{-2K}e^{u_i}/q$ partners, and
a vector $s$-space has at most $2q^{s-1}$ points.

Replace a target and the remaining fresh vector by the product
of their two laws. A conflict forbidden in the actual joint law
has product probability $\le I_v$ by relative entropy on the
event. This bounds the expected maximum of individual conflict
probabilities at an actual target, since that maximum is bounded
by the union probability conditioned on the target. In open
bands, for each first endpoint choose a later representative in
the same band maximizing incidence into its good second marginal.
Take an empty maximum as zero. On a hit at
good endpoints conflict has probability greater than $\rho^2$
by the dimension gap. Trim first endpoints with this maximum
above $W^{-10}/q$, and dually against earlier representatives.
The loss is $O(qW^{12} I_v)$. For integer and high targets
instead require both the individual conflict probabilities
against every earlier representative in the class and their
averages given the target second point to be at most $W^{-4}/q$, with the
reversed requirement as well. Loss is $O(qW^4 I_v)$ by averaging
the maximum. This latter test applies to targets only.

Keep blocks whose shared representative has retained probability
at least $.9$ in each pass and $qI_i\le W^{-14}$ in both.
Use retained targets in their assigned pass. By the exposure
bounds the total expected cost of trimming and unusable blocks
is $O(n_* W^{-3})$, charging $M$ slots per failed representative
before pass selection. Below a donor law means its normalized
retained law, using the original law whenever specified.

## 3. From the donor laws to new domains

**Open bands.** In each pass sample first and second supports
$S_i,T_i$ of sizes within a factor two of
$A_i e^{-7K}/4,B_i e^{-7K}/4$ by independent inclusions with
probabilities equal to these scales times the donor marginal
masses. The atom bounds make these probabilities valid.
Every point with hit probability at most $W^{-10}/q$ under the
respective original good marginal can be required to hit at most
$C W^{-10}/q$ of the support. Indeed the expected sizes divided
by $q$ exceed $c e^{3K}$, so Chernoff tails pay for all $Q_d$
points. Thus each earlier first support is pointwise sparse
into each later second support and conversely, including retained
targets strictly on the appropriate side. Mixing gives
$u_j\le u_i+O(K)$ for earlier $i$ and later $j$. Replace labels
by suffix maxima over usable blocks, common to the passes,
changing the log sizes by $O(K)$.

Bin these nonincreasing labels on a grid of width $K$. Ignore
bins with at most two blocks and drop the first and last blocks'
targets from each other bin. For each such bin use the first
support of the first donor and the second support of the last.
These are strictly ordered and satisfy (2), and a bin with
label $b$ up to $O(K)$ has log support sizes
$(d+1)\sigma-b+O(K),b+O(K)$.

Bisect the grid of bins within a band, padding to a power of two.
At a node of width $G$ with occupied bins, call (3) on its
highest-label bin and on its lowest-label bin, intersecting
supports first with the inherited domains and requiring $.9$
survival. Start with the full spaces. Pass to both children
the second cap from the highest bin and the first cap from the
lowest bin. All imposed tests apply to supports sparse into the
testing side by time order, including the extremal bins themselves.
The same holds for targets in the bins since the two end blocks
were dropped. At a leaf take these two caps for its targets.
Mixing bounds the number of incident flags there by
$q^d e^{O(K)}$.

The gap sum at the root is $O(d\sigma)$ and thereafter
$O(G+K)$ by the parent's upper and lower labels. Total width
per depth is $O(\sigma)$ per open band and there are $O(Y)$
levels. Thus the cost including all bands is
$O(qP W^7(d^2\sigma+d\sigma Y))$.
At most $O(d\sigma/K+d)$ calls and supports arise. The
$\sigma^{-100}$ bound, applied before selection on future
success, summed over tests and averaged over each fixed support,
then Markov and a union bound, give failure at most
$O(\sigma^{-90})$ for all intersection checks. The same bound
suffices per target. A failed class can be discarded.

**Integer bands.** For an earlier donor and a retained target
$(c,y)$, first suppose donor first-hit probability at $y$ is
at least $c_0/q$, with $c_0>0$ a sufficiently small absolute
constant. Under the original donor law the good hits have
mass at least $.9 c_0/q$. At most $W^{-4}/(q\rho^2)=o(1/q)$
have conditional conflict above $\rho^2$ by the averaged target
test. The other hits have common core $L=U_v(y)^\perp$ of
dimension $r$ by complementarity. The actual $c$ annihilates
$L$ since otherwise the conflict test at $(c,y)$ fails by
the core definition. The target lies in the rectangle of flags
with first point annihilating $L$ and second point in $L$.
Under the original donor law restricted to nonheavy flags this
rectangle has mass at least $c_0/(2q)$. There are $O(q)$ such
$r$-spaces. Distinct rectangles intersect in at most $4q^{d-3}$
flags by using the sum and intersection of the spaces, so if
$h$ rectangles qualify their multiplicity $Z$ satisfies
$$
 (h c_0/(2q))^2\le (\mathbb E Z)^2\le
 \mathbb E Z+4h^2 q^{-3}e^K,\qquad
 (\mathbb E Z)^2\le\mathbb E Z+o(1)(\mathbb E Z)^2 .
$$
Send all bases for $O(qd^2\sigma)$ nats. The union has
$O(q^d)$ flags since each rectangle has at most $4q^{d-1}$.
Use the dual test for a later donor.

At $r=1$ take the earliest usable donor and drop that block.
To cover targets with hit probability below $c_0/q$, draw
$C q d\sigma$ first points of this donor. Encode the row by
rejection from uniform points with acceptance proportional to
their density divided by $e^{O(K)}$, costing $O(qd\sigma K)$
nats as in validation. Variance and binomial tails give at most
$q e^{O(K)}$ second points passing the one-fifth threshold and
retain each indicated target except with probability $O(q^{-10})$.
Indeed the factor $d$ pays for a union bound over the full space.
Each passing point has at most $2q^{d-1}$ partners. At $r=d$
reverse the construction.

In a middle band take the earliest and latest usable donors,
dropping their blocks. For low hits in both orientations,
partition core labels into two colors with at least one third
of the first donor's first marginal on red $V_i(a)$ and one third
of the last donor's second marginal on blue $U_j(y)^\perp$.
Random colors work by variance since each label has mass
$O(e^K/q)$ by its rectangle and the nonheavy conditional mass.
Across these restricted normalized marginals an incidence forces
conditional conflict above $\rho^2$ in the original laws.
Consequently incidence probability is
$O(I_i/\rho^2)=O(W^{-12}/q)$. As in the open bands, sample
supports of sizes within a factor two of
$q^{d+1-r} e^{-30K},q^r e^{-30K}$. Their expectations exceed
$q^{2-o(1)}$, so one can ensure incidence fraction
$O(W^{-10}/q)$ by Markov and simultaneously fraction at most
$10c_0/q$ at all low-hit points by Chernoff. Apply (3) on full
domains, with $10c_0<c_*$, and use mixing on the caps. Over
all integer bands and both passes the cost is
$O(qP W^7 d^2\sigma)$.

**High ranks.** For each pair take the first usable donor, dropping
its block. For a target $(c,y)$ the donor first-hit probability
is at least $.4/q$ except at $O(q^{d+1-r'} e^K)$ points by
variance. Their retained target mass is $O(q^{-1}e^{2K})$
using $r+r'>d+1$. This remains negligible summed over all
possible representatives before selection in both passes.

The dual space $L=U_v(y)^\perp$ has dimension at most $r$
by the good marginal lower bound and nonheavy partner count.
Hits with donor second point outside $L$ have donor mass
$O(W^{-4}/(q\rho))=o(1/q)$ by the averaged conflict test.
Every space of dimension less than $r$ has second mass
$O(e^K/q^2)$ by the donor atom bound. Hence $\dim L=r$ and
$c$ annihilates $L$ by the actual conflict test.

Transmit two fresh rows of $h=\lceil q W^3\rceil$ donor flags
each. For each $y$ select an $r$-space through it with at least
$.2h/q$ hits in row one having second point in that space,
breaking ties deterministically. Require $.1h/q$ second points
in that space in row two. Supply all partners annihilating the
selected space. For each indicated target row one has at least
$.3h/q$ hits in $L$ and at most $.05h/q$ outside it apart from
probability $e^{-\Omega(W^3)}$. No proper intersection can
contribute $.1h/q$ second points except with probability
$q^{O(d^2)}(C e^K/q)^{.1h/q}=o(q^{-1})$. Thus the true space
is selected, and row two passes except with probability
$e^{-\Omega(W^3)}$.

Here is a dimension-explicit rich-space count. For a projective
set $E$, the union of subspaces with relative density at least
$\delta$ in $E$ has size at most
$(C(d+1)/\delta)^{d+1}|E|$. Pass to vector cones including zero,
discarding the trivial empty case. Every polynomial of degree
at most $D_1=\lfloor\delta q/2\rfloor$ vanishing on the cone
of $E$ vanishes on those spaces by the polynomial zero bound.
Thus the rank of such polynomial evaluations on the union cone
is at most the size of the cone of $E$. Greedily taking independent
monomial evaluations in graded lexicographic order gives a
downward-closed basis by multiplication of earlier relations,
inside $[0,q-1]^{d+1}$ since $x^q=x$. It spans all functions
by interpolation. Divide each exponent by
$\lceil(d+1)q/(D_1+1)\rceil$ rounding down. The images have
degree at most $D_1$, remain in the basis and each has at most
$(C(d+1)/\delta)^{d+1}$ preimages. This proves the count on
returning to projective points.

Conditional on row one, write $a_y$ for $q$ times donor second
mass in the chosen space. At $a_y\ge u$ this space has density
at least $c u e^{-K}$ in the donor second support. The preceding
count gives at most $Cq^r(C W e^K/u)^{d+1}$ such $y$ for
$0<u\le u_0$ with $u_0$ a small fixed constant. Count those
above $u_0$ directly. On dyads $u\le a_y<2u$ below it multiply
by row-two passing probability at most $(C'u)^{.1h/q}$.
The sum converges geometrically for $C'u_0<1/2$ as $W^3\gg d$.
Thus the expected number passing is $q^r e^{O(W K)}$ at most.
Each has at most $2q^{d-r}$ partners. Discard oversize domains
at probability cost $e^{-K}$ by Markov with an enlarged constant.
All high ranks together cost $O(q\sigma W^6)$ nats.

## 4. Closing the schedule

The dropped incomplete and endpoint blocks total
$O(M(d^2+d\sigma/K))$ slots, a fraction
$O((K/\sigma) W^{-4}+W^{-5})$ using $\kappa=W^{20}$.
All other expected losses together are
$O(n_* W^{-3})$ including trimming. Fix fresh public randomness
by averaging this loss. No temporary history is needed in the
next context. A mask on the old slots records class or absence,
pass, test choice and survival, costing $(2\log W+O(1))n_*$
nats. It records class also on deleted positions needed to
reconstruct blocks. Block labels, bin assignments, tree data
and row lengths take only $\sigma^{O(1)}$ extra nats since
$n_*/M\le\sigma^2$ and only rounded sizes and integer indices
are needed. The new domains and order follow from these data
and the transmitted tests. In total
$$
 \Lambda'\le (2\log W+O(1))n_*+
 O(qP W^9\sigma+q\sigma W^6),\qquad
 \Delta'\le C W K .
$$
Indeed $qP W^9\sigma/n_*\le D W^{-5}$ and
$W^3\Delta'/\kappa=O(D W^{-13})$.
These bounds imply the stated schedule $D'\le4\log W+D/W$.
There are $O(Y)$ steps, leaving expected length
$(1-o(1))n_*$. At the stopping value,
$\Lambda/n_*\le6\log W$ and $\Delta=O(W K_{\rm prev})$
if any step was taken. To avoid any hidden constant multiplying
$\log W$ in (5), take **one additional** compression at
$D\le6\log W$. Then $W^3\Delta'/\kappa=o(1)$ and
$\Lambda'/n_*\le 2\log W+O(1)$. Now (5) allows at most
$(4\log W+O(1))n_*$ above $d\sigma\mathbb E n$.
By convexity (4) requires $(20-o(1))n_*\log W$. This
contradiction proves the claim.
