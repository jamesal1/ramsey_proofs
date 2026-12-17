# A sharp threshold at longer projective lists

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Prescribed length](../targets/lower-extend.md) ·
[Binary compression](binary-flag-compression.md) ·
[Common quotient](intermediate-refresh.md)

**Mathematical draft outside Lean.** Let $q$ grow through powers
of two, $d\to\infty$, $\sigma=\log q$, $D=(d+1)\sigma$. At each
position take a nonincident point and hyperplane $(a_i,b_i)$
in $\mathrm{PG}(d,q)$, joining $i<j$ if $a_i\in b_j$.
Every clique gives a triangular evaluation matrix with nonzero
diagonal, so its order is at most $d+1$.

Fix $0<\beta<1/2$ and put
$$
 h_0=\max\{\sigma,D/q^{1-\beta}\}.
$$
For $Nq^{1-d}\gg qD h_0$ with the ratio tending to infinity,
the iid uniform list has, with probability tending to one,
$$
 \boxed{\alpha(G)=(1+o(1))Nq^{1-d}.}                         \tag{1}
$$
The lower estimate holds for every list. Consequently if
$t/(qD h_0)\to\infty$ then
$$
 R(d+2,t)\ge(1-o(1))t q^{d-1}.
$$
In particular for every fixed $0<\alpha<1/2$, $k=t^{\alpha+o(1)}$,
take $d=k-2$ and a power of two
$q\asymp t/(k(\log t)^2 f)$ for any $f\to\infty$ with
$f=t^{o(1)}$. Here $d\le q^{1-\beta}$ for small enough fixed
$\beta$ and (1) gives the leading constant at this field.
The field is smaller than the one optimizing the Ramsey bound.
The iterated logarithm at the optimized field remains.

There is also a wider range for the [two-sided estimate at every
prescribed order](../targets/lower-extend.md). For
$q^\beta\le d\le q^{1-\beta}$ and **every** $N\ge q^{.6d}$, let
$$
 H=(d\sigma-\log N)_+,\qquad Z=1+\log(D/(\sigma+H)).
$$
Then
$$
 \min_{\rm lists}\alpha(G)\asymp_\beta
       \max\{qD Z,Nq^{1-d}\}.                                 \tag{2}
$$
This extends the earlier upper limit $\sqrt{q/\sigma}$ on $d$.
For arbitrary $d\to\infty$ and $q^{.6d}\le N\le q^d$, (2)
also holds if $H\ge C_\beta\max\{\sigma/\log d,D/(q^{1-\beta}\sigma)\}$.

## Proof flow

The cost of describing a hidden binary affine space by generators
was quadratic in $D$ at each occupied bin. Instead sample a basis
inside the known domain at the parent. Two ordered traversals per
node keep the receiving costs telescoping. A tree of bounded depth
then suffices. Retain just one common domain at the end of each
compression round. In the last scan, pay for the records explicitly
and test all other positions of the original random list by a
binomial tail. This avoids the constant loss from enumerating
all index sets of a long independent word.

## Sampling a smaller affine space

Use [the binary piece lemma and filter](binary-flag-compression.md#1-describing-samples-from-a-sparse-pair)
and its [parameter checks](binary-compression-audit.md#checks-on-adaptive-choices-in-both-versions).
Use log scale $K\ge\sigma$. Write $a,b$ for the source and
opposite support bounds with $|\log(ab)-D|\le 10K$, and $P$
for the source law. The lemma gives disjoint pieces of total
mass at least $.8$, each supported after rescaling on a binary
affine space of size at most $a$, with maximum conditional atom
$e^{O(K)}/a$. It uses $K\ge\sigma$ in the energy inequality,
as in [variable stopping](../targets/growing-frontier.md).

Suppose a known source domain $U$ covers at least $.99$ of $P$,
with $|U|\le a e^x$. Intersect the pieces with $U$ and drop
those retaining less than half their conditional mass. This
loses at most $.02$ of the original law in total, and at most
doubles the conditional atom bound on each remaining piece.

For one such restricted piece draw $\lceil C_1D\rceil$ iid
vector representatives from its conditional law. Their affine
span lies in the original space. With probability at least
$1-e^{-\Omega(D)}$ it covers at least $.99$ of the restricted
piece for large enough $C_1$. Indeed until it has that coverage
the probability of a dimension increase at each draw is at
least $.01$, counting the first vector as an increase. There
are at most $1+D/\log 2$ increases. A binomial lower tail
proves the assertion.

To encode the draws, use independent public proposals uniform
over $U$ and a nonzero field scalar, multiplied into a canonical
representative. Each proposal has a public independent uniform
number for rejection sampling. The conditional vector law has
likelihood ratio at most $e^{x+O(K)}$ to the proposal since
$\log q\le K$. Thus each draw costs $O(x+K)$ nats via a
first-success index. Truncate the table at
$\lceil e^{2x+C_2 K}\rceil$ with large absolute $C_2$.
Use an empty-result bit if this sequence fails the coverage
check or any table is exhausted. The success check is private.
Table errors are negligible since $\log(qD)=O(K)$ in the
applications. Also $D/W\to\infty$ for the batch parameter $W$
below, so even $O_B(W)$ failed-span probabilities of size
$e^{-\Omega(D)}$ sum to $o(e^{-BW})$.

Use the conditional law further restricted to the recovered
span in the ordinary validation batch. Its atoms are still at
most $e^{O(K)}/a$ and its samples cost $O(K)$ apiece by public
proposals inside the span. Choose pieces by their masses after
intersecting with $U$ and before spanning. For any fixed target
of original hit probability at most $10^{-6}/q$, its expected
batch hit fraction is at most $10^{-6}/(.7q)$, by the retained
mass and the $.99$ coverage. Thus the majority and overflow
estimates of the [many-bin filter](../targets/lower-extend.md#filters-and-errors)
are unchanged. More explicitly one can first analyze the
untruncated sampling, resampling the span for the **same**
piece until successful, and add the truncation and failed-span
probabilities. Fresh tables are used for the subsequent batch
samples.

For $W=1+\log(D/h)$, $K\ge h\ge M h_0$ and any fixed large $B$,
use $\lceil C_B W\rceil$ independent batches, with a total
$O(q(g+K))$ samples if the receiving gap is $g$, meaning that
its known domain has size at most $b e^g$. The output cap is
$b e^{O(K)}$ with pointwise error at most $e^{-BW}$ on the
indicated targets inside the receiving domain. Here $M$ can be
chosen large after $C_B$ so that $C_B W\le K$, since $W\le1+\sigma$.
The cap exponent and sample constant can then be absolute as
in the many-bin filter. The new cost per call is
$$
 O\big(qK(g+K)+C_B W D(x+K)\big).                            \tag{3}
$$
Rounding support sizes up to public bin endpoints adds $O(K)$
to the gaps. All proposals and caps can use those endpoints.

## Sharing the source domains

Suppose the iid list has an independent word of length $t$
with probability at least $e^{-t}$ and $N\le t q^{d-1}$.
Condition on this event and choose such a word. Every further
random subsequence $F$ of length $n$ has
$$
 \mathcal H(F)\ge D\mathbb E n-3t
$$
by the [word bound](binary-flag-compression.md#3-invariant-and-temporary-scan).
When $N\le t q^{d-1}e^{-a}$ one may add $a\mathbb E n$.
Start at $\Delta=D$ and halve while $K=\eta\Delta\ge h$ for a
small fixed $\eta=\eta(\beta)$. Keep a common domain of size
$e^{D+\Delta}$ for the current word and a message of at most
$qD\Delta$ nats for the domain. In the stated applications
$t$ may be arbitrarily large. For the length alone allow
an additional $\lceil\log(t+1)\rceil+1$ nats, absorbed in the
$O(t)$ temporary budget.

Use the [temporary scan and two exposure passes](binary-flag-compression.md#3-invariant-and-temporary-scan)
without change, with $\lceil qK\rceil$ draws per pass in blocks
of four times this size. Its expected joint deficit is now
$O(qD\Delta+t)$ by the message bound and the scan masks.
Consequently scans, incomplete blocks, unusable blocks, endpoint
reservations and failed sparsity tests lose in expectation
$$
 O_\beta(qD+t/K)                                               \tag{4}
$$
slots per round. Indeed, the last two information charges are
the joint deficit divided by $K$ and $q$ times the deficit
divided by the number of draws. Keep the first two and last two
usable blocks of each occupied bin for donors, excluding their
own targets as before.

For the following extra coverage check, strengthen the usability
threshold on the information $I_i$ to $10^{-12}/q$. This changes
only the constant in (4). The realized point of any usable
representative has hit probability at most $10^{-6}/q$ into
**all** strictly later representative form laws, apart from
probability at most $10^6q I_i\le10^{-6}$. The reversed assertion
holds for its form. This follows from the same vector information
inequality used on the targets, applied before joint selection of
usable blocks. All comparisons use different blocks. The piece
hypotheses hold for the early and late pairs in each bin as before.

In either pass the occupied bins occur in decreasing order of the
scan's form label $u=\log|U_{\rm scan}|$. The first representative
point law in a bin will test forms there and in later bins.
The last representative form law tests points there and in
earlier bins. The second and penultimate representatives supply
the opposite laws used only to prove the respective piece lemmas.
In particular a source tested by the opposite traversal in its
own bin is strictly on the required side of the testing donor.

Split $[0,D]$ recursively into at most
$m=\lceil q^{\beta/2}\rceil$ consecutive children per node by
grouping the $K$-bins as evenly as possible. Stop at single bins.
The depth is $O_\beta(1)$ since $D/K\le q^{1-\beta}$. Start the
root with both full domains. At a node of width $G$ with occupied
bins, the two known domains have log gaps $O(G+K)$ from the
respective donor scales throughout the node.

* Visit its occupied children in forward time order. Use the
  first occupied bin of each child to test into the current
  form domain by (3), saving the result for that child and
  carrying it to the next child. Use the **parent** point
  domain for the source description throughout this traversal.
* Reverse time and exchange sides. Use the last occupied bin
  of each child for its point cap, starting from the parent
  point domain and using the **parent** form domain as source.

The resulting log sizes are bounded by the upper child label
plus $O(K)$ on forms and by $D$ minus the lower child label
plus $O(K)$ on points. This verifies the gap induction.
If the root itself is a single bin, apply both tests there.
The child caps are needed only for the indicated sources and
targets. The decoder knows the parent domains first, so there
is no dependence on the order of revealing private laws.

For every source, outside the exceptional mass $10^{-6}$ just
estimated, every imposed test uses a sparse target. Conditional
on previous successes, the pointwise error on each such target
is at most $e^{-BW}$. Stopping at the first failed source
coverage, integrate these bounds against each fixed source law
and use Markov at loss $.009$. A union bound over the
$O_\beta(1+D/K)$ tests and sources gives failure probability
$O_\beta(e^{-(B-2)W})$. Multiple uses of a law may equally be
counted separately. On success each source is covered to $.99$
when needed. Applying the same pointwise estimates to the
already sparse actual targets costs at most
$O_\beta(t e^{-(B-2)W})$ expected positions, counting the whole
word on a failed coverage check. As in the
[compression audit](binary-compression-audit.md#checks-on-adaptive-choices-in-both-versions),
one may fix the public tables at each round by averaging under the
conditioned law. This works even when the new domains depend
on the entire realized word.

In either traversal the first receiving gap is $O(G+K)$ and
the remaining gaps telescope up to $O(K)$ per child by monotonicity
of the extremal labels. Hence the sum of $g+K$ over the tree
is $O_\beta(D)$ by adding the widths and counting the children
at each depth. The sum of $x+K$ is $O_\beta(mD)$ since at most
$m$ sources are used per node per orientation. The total cost is
$$
 O_\beta(qDK+C_B W mD^2)=O_\beta(qDK).
$$
Indeed $WmD/(qK)=O(\sigma q^{-\beta/2})=o(1)$.
The masks and extremal indices require only
$O_\beta((1+D/K)(1+\log(D/K)))$ further nats.

Take the **union** of the leaf products across bins and passes,
intersecting with nonincident pairs. This single domain has
log size $D+O(K)$ since $\log(2+D/K)=O(K)$, and covers all
survivors. No slot labels are sent in the new message. Choosing
$\eta$ small gives the halved invariant, since the asymptotic
cost constant of $qDK$ is independent of $\eta,B$. When there
are no rounds the initial full domain suffices.

There are $O(W)$ rounds. Summing (4) geometrically in $1/K$
and including the pointwise failures, the final word has expected
loss at most
$$
 O_\beta(qDW+t/h)+O_\beta(t W e^{-(B-2)W}).                    \tag{5}
$$
The last domain has log size at most $D+O_\beta(h)$ and its
description costs $O_\beta(qD h)$ nats, omitting the length
field, which is unnecessary for decoding the common domain.

## A last scan on the original list

For (1) use $h=Mh_0$ and $t/(qDh)\to\infty$, taking
$N=\lfloor (1-\delta)t q^{d-1}\rfloor$ for fixed $0<\delta<1/2$.
Now $W\to\infty$ since $h_0/D\to0$. In particular (5) is
$o(t)$ for any sufficiently large fixed $B$. If the event of an
independent $t$-word has probability bounded below along a
subsequence, compression therefore gives, with probability bounded
below in the original experiment, an independent subword in
one of the final common domains of length at least $(1-\delta/4)t$.
The number of possible domains is at most
$\exp(O_\beta(qD h))=\exp(o(t))$ by the fixed public tables.

Scan such a subword using a threshold $\xi/q$, $\xi=\delta/40$,
in place of $1/(2q)$. Write $U$ for the hyperplanes avoiding the
points of all records so far. Record a flag if its point hits
more than $\xi |U|/q$ current forms, deleting those forms from $U$.
The recorded flag's own hyperplane remains in $U$ by independence
and nonincidence. Thus the number of records is at most
$r_0=\lceil qD/\xi\rceil$. For a fixed nonempty $U$ the number
of possible cheap flags is at most
$$
 \frac{q^{d+1}}{(1-\xi-1/Q_d)^2},
 \qquad Q_d=1+q+\dots+q^d .
$$
Indeed, the uniform law on $U$ has mean hit rate
$(1-1/Q_d)/q$ over points, and the sum of squared deviations
is at most $q^{d-1}/|U|$ by projective incidence. Multiply the
bound on cheap points by $|U|$. A fresh uniform nonincident flag
is therefore cheap with probability at most
$q^{1-d}/(1-\xi-1/Q_d)^2$, since there are $Q_d q^d$ flags.

Fix a common domain and the **original list indices and values**
of $r\le r_0$ records. These determine a state $U$ at every other
position. Ignore invalid records. Conditional just on the prescribed
values, all other entries of the original list are independent.
The expected number of cheap positions is at most
$(1-3\delta/4)t$ for large $q$. Since $r_0=o(t)$, the event of
at least $(1-\delta/4)t-r_0$ cheap positions has probability
at most $e^{-\Omega(\delta^2 t)}$ by the binomial tail. No conditioning on
having selected the records or the common domain is used.

For this domain the sum of the probabilities of the record
specifications themselves is bounded by
$$
 \sum_{r\le r_0}\binom Nr
  \left(\frac{e^{D+O_\beta(h)}}{Q_d q^d}\right)^r
 \le (r_0+1)\exp\big(O_\beta(r_0 h)+r_0\log(et/r_0)\big)
 =e^{o(t)} .
$$
Here $r_0h=o(t)$ and $r\log(et/r)$ increases up to $t$.
Thus the probability of a sufficiently long subword in any
of the domains tends to zero, a contradiction. For a given $N$
use $t=\lceil N q^{1-d}/(1-\delta)\rceil$ and monotonicity
in the list length. This proves the upper half of (1).

Quantitatively, with $h=Mh_0$ and $W=1+\log(D/h)$ take
$$
 \delta=C'_\beta\left((qDh/t)^{1/3}+1/h+W e^{-4W}\right)=o(1)
$$
with $C'_\beta$ sufficiently large. At any
$N\le(1-\delta)t q^{d-1}$ the tail is at most
$e^{-\Omega(\delta^2 t)}$. Indeed if its probability is at
least $e^{-t}$, (5) with $B\ge6$ gives loss at most $\delta t/8$
in expectation conditional on the event, so at least half the
probability is retained by Markov. We have $\delta\gg1/Q_d$
since $W\le1+\sigma$. The ratio $r_0/t$ is at most
$O((C'_\beta)^{-3}\delta^2/h)$ and $\log(1/\delta)\le\log h$.
Thus $r_0\log(et/r_0)=o(\delta^2t)$ and the domain and record
cost $O_\beta((r_0+qD)h)$ is an arbitrarily small multiple
of $\delta^2t$. The same union bound proves the stated tail.

## Matching density inside one plane

For completeness, the lower half of (1) follows by using a
maximal arc of growing degree in a plane. Here is a direct
construction. Identify $\mathbb F_q^2$ with $\mathbb F_{q^2}$
and write $f(x)=x^{q+1}$ for the norm. Choose an additive
subgroup $H_0$ of $\mathbb F_q$ of order $r=2^{\lfloor
(\log_2 q)/2\rfloor}$. Keep the affine points with $f(x)\in H_0$.
Their number is $s=1+(r-1)(q+1)$ since each nonzero norm has
$q+1$ preimages.

Each projective line meets these points in zero or $r$ places.
The line at infinity misses them and a line through zero uses
the bijection $z\mapsto z^2$ on the field. On a remaining line
$x+zy$, $z\in\mathbb F_q$, the variable part of its norm is the
additive map $z\mapsto z^2f(y)+z(x^qy+xy^q)$ with nonzero linear
coefficient, since $x/y\notin\mathbb F_q$. Its image has index
two, and $f(x)$ lies outside the image since the norm never
vanishes on this line. Thus the coset of attained values meets
$H_0$ in zero or $r/2$ elements, each hit twice.
The number of disjoint lines is
$Q_2-s(q+1)/r=(1+o(1))q^2/r$.

Fix this plane in projective dimension $d$ and keep all flags
whose points belong to the chosen set and whose hyperplanes
cut the plane in a disjoint line. They form an independent family
in every order. Each line has $q^{d-2}$ lifts as such a hyperplane.
By a uniform change of projective coordinates any given nonincident
flag lies in the family with probability
$$
 \frac{s\,(Q_2-s(q+1)/r)\,q^{d-2}}{Q_d q^d}
 =(1+o(1))q^{1-d}.
$$
This uses transitivity on nonincident flags. Taking expectations
on an arbitrary list completes (1).

## Shorter lists

To prove (2), use the [same final entropy scan as before](../targets/growing-frontier.md#exposure-and-replacement).
Specifically for $Mh_0\le h\le D$, $W=1+\log(D/h)$, we have
$$
 t\ge C_\beta qDW,\qquad N\le t q^{d-1}e^{-A_\beta h/W}
 \quad\Longrightarrow\quad
 \Pr(\alpha\ge t)<e^{-t}.                                    \tag{6}
$$
Indeed if the conclusion fails, take $B$ then $M,C_\beta$ large
so that (5) leaves expected length at least $t/2$. Store the
domain message, the mask of the at most $4qD$ records at threshold
$1/(2q)$, the records in the domain and the remaining slots at
cost $D+O(1)$ each. This gives entropy at most
$D\mathbb E n+O_\beta(qDh+t)$, contradicting the word lower
bound with $a=A_\beta h/W$ for large enough $A_\beta$, as
$h/W$ is bounded below.

Take $h=\max(Mh_0,H/(2A_\beta))$. Then $W=O_\beta(Z)$.
If the second term wins the order charge $A_\beta h/W$ is at
most $H/2$. If $h=M\sigma$ the charge is
$O_\beta(\sigma/\log d)$, and if $h=MD/q^{1-\beta}$ it is
$O_\beta(D/(q^{1-\beta}\sigma))$. For $q^\beta\le d\le
q^{1-\beta}$ the latter two charges are bounded by constants
depending only on $\beta$. In the other stated range they are
at most $H$ by hypothesis with a large enough constant.
Thus a sufficiently large constant times the maximum in (2)
suffices for (6). The [lower proof for every list](../targets/lower-extend.md#lower-bound-for-every-list)
applies without change. Indeed its nested parameter is
$O(d^{1/4})$ and also $O((q^{1-\beta}\sigma)^{1/4})$
by either the dimension cap or the lower bound on $H$,
so the condition $100R^2\le q$ still holds.
