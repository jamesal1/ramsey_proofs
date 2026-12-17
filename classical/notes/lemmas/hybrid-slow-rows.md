# Sharing endpoint domains across the slow incident bands

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. This combines the
[projection cost](slow-projection-cost.md) (PC), the
[slow incident proof](slow-incident-geometry.md) (SI) and the
[mutual-hit test](incident-law-compression.md#3-trimming-and-cheap-tests).
It retains the [fixed-dimensional external inputs](sparse-pair-input.md).
The field throughout is prime. Only the covariance and sampling
parts of joint compression are used, so binary additive structure
is unnecessary.

Write $\sigma=\log q$, $Y=\log\sigma$. The result with PC is
$$
 \boxed{R(k,t)\ge\frac{t}{C B_t}
       \left(\frac{t}{C B_t\log t}\right)^{k-2},\qquad
 B_t=k^3(\log\log t)^{15},\quad 3\le k\le(\log t)^{1/3}.}
$$
This improves the base of joint compression by a diverging factor
for $k=o((\log t)^{1/3}/(\log\log t)^5)$. The gain over PC by
itself starts when $k/(\log\log t)^9\to\infty$.
For $d\le Y^4$ PC already suffices. Assume
$Y^4\le d\le\sigma^{1/3}$ below.

## The intermediate step

SI pays for two full projective spaces at the start of **each**
integer or open band. Instead bisect the $O(d)$ bands together.
First get endpoint domains with $O(\sigma)$ log slack for the
representatives. Then run SI inside each band from these domains.

Use [PC §4](slow-projection-cost.md#4-a-sufficient-condition-for-cubic-cost)
with $\kappa=d^3Y^{15}$, $J=d\sigma$, $H=(d+1)\sigma$, $P=K Y^3$,
$Y^3\le K\le C\sigma Y^{-13}$. Here $J$ is the atom scale. Keep the $d\sigma+O(1)$
normalization of PC (3) in entropy deficits. Strengthen the open-band trimming
threshold to $Y^{-6}/q$ and take $T_0=\lceil qKd^2Y^6\rceil$,
$M=4T_0$. The increased $O(qd^2Y^6 I_v)$ loss bound still costs
$O(n_*D/K)$ by exposure. Use PC's original integer, high and
representative tests. The larger blocks are charged below.

* Work after exposure, trimming and block selection. Omit the high
  classes and integer bands $1,d$ from this step. There are at
  most $\sigma^4$ representatives per pass by the block size.
  In either pass and at each usable representative $i$, denote
  its original conditional law by $P_i$ and SI's retained law by
  $R_i$. The conditioning event has probability at least $.9$.
  We use $qI_i\le d^{-2}Y^{-4}$.
* The point and form support sizes for $R_i$ are bounded by
  $O(e^{H-u_i})$ and $O(e^{u_i})$. Its flag, point and form atoms
  are bounded respectively by constant multiples of
  $e^{-J+K},e^{u_i-H+6K},e^{-u_i+6K}$.
  Here $\sigma+10K\le u_i\le J-10K$ and we use the actual labels
  before adjustment by suffix maxima.
* For each band, obtain two known domains in each pass, with
  log sizes at most $H-u_i+O(\sigma)$ and $u_i+O(\sigma)$ for every
  remaining representative there. They jointly contain $1-o(1)$
  of each $R_i$. Drop $O((d+d\sigma/K)Y)$ entire blocks and pay
  $$
     O(q d^3\sigma P Y)                                      \tag{1}
  $$
  nats. Failure probability is $O(\sigma^{-80})$. No target
  other than a representative needs to pass these tests.

## One node

Recursively split the ordered list of bands into halves differing
in length by at most one, down to single bands. Associate every
node with its label interval $[l,v]$, width $G=v-l$, including the
full bands represented there. The inherited domains have log sizes
at most $H-l+O(G+\sigma), v+O(G+\sigma)$ since the parent has
width $O(G+\sigma)$ by alternation of the narrow and wide bands.
Use the full spaces at the root. Skip empty nodes and treat
both orientations in both passes on entry to this node. We describe
the forward test to shrink the form domain. Reverse time and
exchange endpoints with label $H-u_i$ for the other test.

Use the equally weighted mixture of point marginals of all the
$R_i$ at the node. Call a form low if it hits this mixture at rate
below $q^{-9/10}$. A raw empirical test covers all other forms
with $e^{v+O(K)}$ forms by the single-endpoint variance and sampling
bound of the mutual-hit note, since the mixture atom bound is
$O(e^{v-H+6K})$. With $O(d\sigma q^{9/10})$ samples, Chernoff
bounds distinguish rates above the cutoff from rates below half
of it simultaneously for all forms, with failure $O(q^{-4})$. Include this cover in the new form domain.

In each open band temporarily mark the last representative in
each interval of a grid of mesh $K$ for deletion. In an integer
band no such marking is needed. In each band choose its earliest
unmarked representative with $R_i$-mass at least $\delta=Y^{-2}$
on low forms **inside both inherited domains**. If there is none,
or for earlier unmarked representatives, the extra uncovered mass
is at most $\delta$. Drop the chosen blocks and marked blocks
after this node, taking the union across orientations and passes.
Use the donor law $D_i$ conditioned on this event from $R_i$,
with factor at most $1/\delta$. For the donor $(a,b)$ and
target $(x,y)$ write
$$
 p_i(y)=\Pr_{D_i}(a\perp y),\quad
 r_i(x)=\Pr_{D_i}(x\perp b),\quad
 m_i(x,y)=\Pr_{D_i}(a\perp y,\ x\perp b).
$$
For any such donor and later representative $j$ in this node,
$$
 E_{R_j}(p_i-m_i)\le C I_j/\delta,\qquad
 E_{R_j}r_i\le \sigma^4 q^{-9/10}.                            \tag{2}
$$
Indeed the product conflict under $P_i,P_j$ is at most $I_j$
by SI's vector exposure, since these representatives are in
different blocks. This holds simultaneously for all choices
based on the current laws. The second inequality follows from
the low condition, paying the entire mixture size.

Set $a_0=4Y^{-4}$. If there are at least
$\lceil e^{u_i-40K}\rceil$ forms of the inherited form domain
with $p_i<a_0/q$, call the donor sparse.
Every chosen open-band donor is sparse. Indeed the marked
representative later in the same grid interval has $1-o(1)$
mass inside the domains by induction. Each of its retained forms
has incidence into the original good point sublaw of $i$ at most
$Y^{-6}/q$ by the strengthened trimming. Conditioning the donor
inflates this by at most $1/(.9\delta)$. The marked representative's
form atom bound gives at least $c e^{u_i-7K}$ such forms.

Each nonsparse donor serves later representatives of its own
integer band. The **earliest sparse donor** serves all representatives
that follow their respective bands' chosen sparse donors. Thus only
one sparse-pair call is needed at this node. For a nonsparse donor
serving $j$ the probability of $p_i<a_0/q$ inside the inherited
form domain is $O(e^{-14K})$ since $|u_i-u_j|\le20K$.

## Two tests

For the serving sparse donor take $\lceil e^{u_i-40K}\rceil$
such sparse forms as an artificial opposite set. Sample a point
set with independent inclusion probabilities equal to the point
masses of $D_i$ times $e^{H-u_i-7K}$. These are below one by the
atom bound. As the expected size is at least $q e^{3K}$, a
realization has size within a factor two of its mean and every
form with $p_i<a_0/q$ has hit rate at most $4a_0/q$ into this
set by Chernoff and a union bound. Both sets are in the inherited
domains, their size product is at least $e^{H-48K}$ and the sum
of log gaps is $O(G+\sigma)$. Apply PC (2) there. Include the
form cap of size $e^{u_i+O(K)}$. This covers each indicated form
of the inherited domain with failure probability at most
$\sigma^{-100}$ by the pointwise guarantee, since $4a_0=o(1)$.

For each serving donor separately, write $\tau=q^{-4/5}$.
Use an empirical large-rate test to include the forms with
$p_i>\tau$ in a set of size $e^{u_i+O(K)}$ as for the mixture.
By (2) the mass with $r_i>\tau$ is at most $\sigma^4 q^{-1/10}$.
When $p_i\ge a_0/q$, the mass with $m_i<a_0/(2q)$ is at most
$O(d^{-2}Y^2)$, also by (2).

For $p_i,r_i\le\tau$ and $m_i\ge a_0/(2q)$ use the raw mutual
test with $h=\lceil C qd/a_0\rceil$ samples, passing at
$h a_0/(4q)$ mutual hits with both empirical rates capped
at $2\tau$.
The pointwise error is $O(\sigma^{-100})$ since $d\ge Y^4$.
With probability $1-O(q^{-4})$ every passing flag has true
$p_i,r_i\le3\tau$ and $m_i\ge q^{-3/2}$ by the binomial
upper tail $e^{-\Omega(Cd\sigma)}$ and a union bound. The
centered covariance estimate (1) of the mutual-hit note bounds
the set of these flags by $e^{J+\sigma+O(K)}$, since the
centering terms are $O(q^{-9/5})$ and the donor flag atom bound
is $O(e^{-J+K}/\delta)$. Return empty on overflow.

**Project the output by degree.** Include all forms having at
least $e^{J-v-3K}$ partners in that flag set. Their number is
at most $e^{v+\sigma+O(K)}$. For a served $j$ the probability
of a passing flag with an omitted form is at most
$$
 O(e^{u_j})e^{J-v-3K}O(e^{-J+K})=O(e^{-2K})
$$
by its own form support and flag atom bounds. Thus the full-flag
test gives the required endpoint cover even though its output
alone would be too large to finish the entropy argument.

## Accounting and return to the fine tests

Unite the form covers at this node, intersect with the inherited
domain and pass to both children. The log size is at most
$v+O(\sigma)$ independently of the parent slack. Dually the
point log size is at most $H-l+O(\sigma)$. Bound the random
pointwise losses integrated against each served representative
by $Y^{-2}$ per orientation using Markov. Fresh tables conditional
on the history and a union bound over at most $\sigma^4$ representatives
and $O(d)$ nodes give total failure $O(\sigma^{-80})$, including
cover overflows. Both orientations charge new losses only inside
the previous joint domain, so the old loss is counted once.
Each remaining law loses $O(Y^{-2}+d^{-2}Y^2)$
extra mass at a node, so the joint coverage remains $1-O(1/Y)$
through $O(Y)$ levels. This justifies the induction used for
the marked representatives.

Per depth the sum of $G+\sigma$ is $O(d\sigma)$ and there are
$O(d)$ serving donors. Thus PC (2) costs $O(qPd^3\sigma)$ per
depth, and the raw tests cost $O(qd^3\sigma Y^4)$ per depth
at $O(d\sigma)$ nats per sample. This proves (1) since
$P\ge Y^6$. Counts, references and overflow bits cost only
$\sigma^{O(1)}$ extra nats. Dividing (1) by $n_*$ gives
$O((Y^3+DY^2)Y^4/Y^{15})=O(1+D/Y)$.
All additional deletions, including the increased sizes of SI's
incomplete and endpoint blocks, cost
$$
 O(M(d+d\sigma/K)Y/n_*)=O(Y^{-8})
$$
as a fraction of the initial length. As in SI, charge the entire
word on failure and fix the public tables by averaging.

Choose SI's fine supports after all these deletions, preserving
the original retained laws for use in the target estimates.
The root domains meet the $.9$ support condition of PC §4.
Indeed independent inclusion proportional to a marginal gives
expected mass fraction outside $O(1/Y)$ before normalizing by
the realized size. Chernoff bounds give the claim simultaneously
with SI's sampling conditions. For middle integer bands each
colored restriction has at least a third of the original mass,
so it too loses $O(1/Y)$ and the incidence Markov bound is
unaffected. The individual log gaps are $O(\sigma)$ by the
support scales and band widths. Generate fresh projection and
validation tables now. PC §4 validates into the **full spaces**
from the root caps, restoring pointwise coverage for arbitrary
targets, including those outside the intermediate domains.

This proves the sufficient condition of PC §4, with the exposure
change accounted for above. Its entropy contradiction gives the
claimed result by the same prime choice with $d=k-1$. The loss
$O(\log\log t)$ in $\log q$ reduces the cube root by $o(1)$,
within the unit slack at the upper endpoint.
