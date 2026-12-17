# Retaining the incident field power through logarithmic clique sizes

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Growing regimes](growing-flags.md) · [Prescribed fields](growing-frontier.md) · [Reverse scan](../lemmas/reverse-potential.md) · [One stopping time](../lemmas/single-log-incident.md)

**Mathematical draft outside Lean.** Let $q$ tend to infinity
through powers of two. Write $\sigma=\log q$, $Y=\log\sigma$,
$k=d+1$, $D=(d+1)\sigma$, $J=d\sigma$. All logs are natural.
There are absolute $A,C>0$ and $c>0$ such that for
$$
 Y\le Z\le\sigma/Y,\qquad Y\le d\le c\sigma Z,\qquad
 t\ge CqDZ,
$$
one has
$$
 \boxed{R(k,t)\ \ge\
 t q^{k-2}\exp\!\left[-A\left(\frac{\sigma}{Z}
                      +\sqrt{\frac{d\sigma}{Z}}\right)\right].}
 \tag{1}
$$
In particular take $Z=Y$ and $d\asymp\sigma$. This gives
$t q^{k-2-O(1/\sqrt Y)}$ at a specified field.
More generally, throughout $Y\le d=o(\sigma Y)$ it gives
$t q^{k-2-o(1)}$. For $d\gg\sigma/Y$ in this range the
log loss in (1) is $o(d)$. The earlier incident estimate used
$O(d)$ and assumed $d=o(\sigma)$. For $d\gtrsim\sigma$ the
binary nonincident estimate has one fewer power of $q$ before
the exponential correction. The comparison is at common
admissible fields, with sufficiently large absolute constants
in the thresholds.

For a concrete choice write $r=t/k$ and $L=\log r$. When
$k\asymp L$ take the largest dyadic $q$ with
$C q\log q\log\log q\le r$, among $q\ge4$. Then
$q\asymp r/(L\log L)$, $\sigma\sim L$, and
$$
 R(k,t)\ \ge\ t q^{k-2}\exp\big(-O(L/\sqrt{\log L})\big).
$$
This sharpens the error at this field. The leading divisor
still includes $\log L$. The estimate does not reach polynomial
$k$ in $t$.

## Proof flow

Use incident flags in projective dimension $d$. A conflict
from $(a,b)$ to a later $(x,y)$ means $a\perp y$ and
$x\not\perp b$. A word without conflicts is consistent.
Follow the degree of a form among the partners surviving the
earlier recorded conflicts. Discount a form after each independent
constraint on its surviving partners. A small discount makes the
final description more accurate at the expense of more records.
Use a different discount in each compression round and widen
the degree levels when necessary. Keep the cost of testing
mutual hits separately, since the dimension can exceed the
width of the last compression bands.

## 1. Variable discount in the reverse scan

For $0<\theta\le1$ and $Y\le d\le\sigma^2$, a known domain of
incident flags of size at most $e^{J+\Delta}$ permits a temporary
history with
$$
 O(qD/\theta)\ \text{recorded positions},\qquad
 J_*=J+\theta d+O(1)
 \quad\text{as log cap for every unrecorded slot}. \tag{2}
$$
The additional masks cost $O(n\log(d+1))$ nats for length $n$.
In particular the full word count has logarithm at most
$$
 Jn+O\left(n(\theta d+\log(d+1))+qD\Delta/\theta\right). \tag{3}
$$

Use the [reverse scan](../lemmas/reverse-potential.md#one-level)
with degree levels $w=1,z,z^2,\ldots$ stopped at $q^d$,
shortening the last interval. Change the ratio and potential to
$$
 z=\exp(\sigma/2+\theta d),\qquad
 M(v)=\sum_{y\in U_w:\ n_y\ge w}
             e^{-\theta s_y}\min(n_y,v),\quad w\le v\le zw.
$$
Here $n_y$ is surviving degree and $s_y$ is the rank of
the constraints from earlier records at this level. Keep
the threshold $M(v)\ge q^d$ and all original decision rules.
Every occurrence of $2^d$ in the cheap counts becomes
$e^{\theta d}$, since $s_y\le d$ for a live form.
In detail, under the summand law on forms and uniform live partner
conditional on the form, the maximum atoms of the form and joint
law are at most $v/M$ and $1/M$. For $n_b\ge v$ there are
at most $e^{\theta d}M/v$ choices of $b$. The incidence variance
and centered mutual tests therefore give $O(e^{J+\theta d})$
cheap flags, as do the no-threshold and below-threshold counts.
For the $n_b<w$ case use the following induction.

We have $w|U_w|\le O(e^{J+\theta d})$. At the first no-threshold
state, the forms of degree at least the next level $w'$ number
at most $e^{J+\theta d}/w'$. By the
[union over the completed history](../lemmas/reverse-potential.md#a-union-over-the-completed-history)
all forms with reverse hit mass above $1/4$ at any feasible
state contribute at most $O(D^2q^{d-1}/w)$. Indeed $M(w)$
decreases, $v$ increases, and the discount is nonincreasing,
so the same $O(D)$ pieces and nested surviving-partner
envelopes apply. Their mean hit mass is $O(D/q)=o(1)$ in
the enlarged dimension range. Multiplication by $w'\le zw$
gives a second contribution at most
$O(e^{J+\theta d}D^2/\sqrt q)=o(e^{J+\theta d})$.
This proves the induction including the shortened level.

On recording a position the rank increases on at least $1/(8q)$
of the tested mass, as any conflicting partner certifies a new
independent constraint. The drop in $M(v)$ is at least a fraction
$(1-e^{-\theta})/(8q)\ge\theta/(16q)$. When $v=w$, the
induction on $U_w$ allows $O(q(1+\theta d)/\theta)$ records.
Otherwise each further feasible threshold must grow by a factor
at least $(1-\theta/(16q))^{-1}$. Thus each level uses
$O(q(\sigma+\theta d)/\theta)$ records. The number of levels is
$O(D/(\sigma+\theta d))$. This proves (2) by the same
decoding rule, then (3) by storing each record at cost $J+\Delta$.
Widening the levels is needed for this record count when
$\theta d\gg\sigma$.

## 2. Compression with the two costs separated

Take first $t=\lceil CqDZ\rceil$ and
$N=\lfloor t q^{d-1}e^{-A_0 P}\rfloor$ where
$$
 P=\sigma/Z+\sqrt{d\sigma/Z}.
$$
If an iid uniform incident list has a consistent word of length
$t$ with probability at least $e^{-t}$, select one conditional
on this event. Every further random subsequence $F$ of length
$n$ satisfies
$$
 \mathcal H(F)\ge (J+A_0 P)\mathbb E n-3t. \tag{4}
$$
This is the [prescribed-word bound](../lemmas/incident-law-compression.md#2-initial-information-budget),
using at least $q^{2d-1}$ possibilities for each original flag.

Use the [single stopping time proof](../lemmas/single-log-incident.md)
with $\Delta=D$ initially. Halve $\Delta$ while $K=\eta\Delta\ge\sigma$
for a small absolute $\eta$. Maintain one common domain with
log cap $J+\Delta$ and a message of at most
$C_1 qD(\Delta+d)$ nats. The term $d$ in this budget is
intentional. In this round use (2) with
$$
 \theta_K=\min\{1,\sqrt{K/(d Z)}\}.
$$
Then $\theta_K d/K\le\sqrt{d/(ZK)}\le\sqrt c$,
so $J_*\le J+K$ for small enough $c$. The expected joint
deficit of the unrecorded word from its per-slot cap is at most
$$
 B_K=O\left(qD(\Delta+d+\Delta/\theta_K)
                   +t(\theta_K d+\log(d+1))\right). \tag{5}
$$
Indeed use the previous message, the recorded values at excess
$\Delta$ per record, and the masks. Adding the temporary empirical
tests and labels below costs $o(qD)+O(t\log(d+1))$ as before.
Subtract (4), dropping its positive excess. The $J$ charge
cancels on all recorded positions. The same bound controls the
expected marginal deficits and total correlation of the remaining
slots.

Here are the details of the dimension and scale checks in using
that proof.

* The [degree labels](../lemmas/incident-iteration.md#2-endpoint-bounds-from-arbitrary-domains)
  use the actual cheap graph at a slot. Its size is at most
  $e^{J+K}$. Thus the original partner counts, endpoint
  trimming bounds and reciprocal and high classes hold with
  $K$ as width. The positive log likelihood above the reciprocal
  cap has mean at most the entropy deficit plus one. Joint
  trimming at $e^{-J+4K}$ therefore costs $O((B_K+t)/K)$
  positions in expectation.
* The [fixed empirical tests](../lemmas/entropy-recycling.md#fixing-low-forms-before-exposure)
  use $D=\mathrm{poly}(\sigma)$ and $t\le e^{2K}$, both
  true here. Their removal domains have log size at most $J-4K$,
  so the removals have expected count $O(B_K/K)$ and leave
  (5) valid. The conditioned donor events have probability at
  least $1/8$. The reverse-rate exceptions still cost at most
  $q^{-1/10}$ times each participating bin size per use in
  expectation, by the deterministic low-form property.
* Exposing $O(D/K)$ donors at a step and stopping just before a
  uniform step in $\lceil qK\rceil$ uses $O(qD)$ positions.
  The joint deficit bound and total correlation identity give
  expected summed information at most $B_K/\lceil qK\rceil$.
  Requiring conflict at most $\epsilon/q$ against each
  applicable donor costs $O_\epsilon(B_K/K)$ positions for
  sufficiently small fixed $\epsilon$, by the same maximum
  over the donor vector.
* For the [joint pieces](../lemmas/joint-flag-compression.md#1-joint-pieces)
  and the separate binary point pieces, the energy estimates
  need $K\ge\sigma$ because $D-J=\sigma$ and polynomial
  losses in $q$ must fit $e^{O(K)}$. They do not need
  $d\le K$. The space descriptions cost $O(D^2)$ each, and
  $\log(qD)=O(K)$ suffices for the rejection tables. Use the
  same $O(\log(d+1))$ batches and precision as in
  [joint and forward validation](../lemmas/joint-flag-compression.md#4-batches-for-a-single-selected-donor).
  The joint test still samples $O(qd)$ flags per donor over
  all batches, giving the same upper tail with exponent of
  order $d\sigma$ after aggregation. There are $O(D/K)$
  donors, so these samples at cost $O(K)$ each cost
  **$O(qDd)$**. The forward samples cost $O(qDK)$ by the
  telescoping gaps. All raw empirical tests, affine spaces
  and delimiters cost $q^{9/10}\mathrm{poly}(\sigma)=o(qD)$.
  The errors $O(d^{-10})$ per cutoff and donor use, summed
  over $O(d)$ uses and $O(\log d)$ rounds, give $o(t)$ lost
  positions in expectation, as do the exceptional probabilities
  $q^{-1/10}$ or smaller with polynomial factors in $\sigma$.

The replacement domain has log cap $J+O(K)$, and the
replacement message costs $O(qD(K+d))$, without retaining the
old message. Take $C_1$ sufficiently large and $\eta$ small
for the invariant. This is the only change to the message
budget. In (5) the resulting $qDd$ is charged at each scale
against its own $K$.

## 3. Summation and last scan

The loss per round in expected positions, apart from the $o(t)$
aggregate errors, is
$$
 O_\eta\left(qD(1+1/\theta_K+d/K)
       +t(\theta_K d+\log(d+1))/K\right)
$$
by (2) and (5). With $K$ decreasing geometrically to $\sigma$
up to a factor two, the total as a fraction of $t$ is at most
an absolute multiple of
$$
 \frac{\log(d+1)+\sqrt{dZ/\sigma}+d/\sigma}{CZ}
 +\sqrt{\frac d{\sigma Z}}+\frac{\log(d+1)}{\sigma}+o(1).
$$
Here $1/\theta_K\le1+\sqrt{d Z/K}$ and
$\theta_Kd/K\le\sqrt{d/(ZK)}$. Since $\log(d+1)=O(Y)$,
choose $c$ small enough, then $C$ large enough, that the
remaining expected length is at least $t/2$.

At termination $\Delta<\sigma/\eta$.
Use (3) with $\theta=\min(1,\sqrt{\sigma/(d Z)})$ and
the last message. The cost above $J\mathbb E n$, divided by
$t$, is at most
$$
 O_\eta\left(\theta d+\log(d+1)+
       \frac{\sigma+d+\sigma/\theta}{CZ}\right)=O(P).
$$
Indeed $\log(d+1)=O(Y)$, $\sigma/Z\ge Y$ and $d/Z\le
\sqrt{d\sigma/Z}$ under the dimension restriction. This
contradicts (4) for $A_0$ large. A clique in the incident
graph has size at most $d$ by the span argument, proving the
claim at the threshold. For larger $t$ take the disjoint
union of $\lfloor t/\lceil C qDZ\rceil\rfloor$ copies of a
successful graph. Their independence numbers sum to less than
$t$, and rounding and the factor-two loss fit (1) after
increasing $A$.
