# Passing reverse-heavy forms to the next scan

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft.
[Common-domain scan](incident-law-compression.md#1-covariance-and-the-last-scan)
· [Joint flag compression](joint-flag-compression.md#2-scales-and-histories).

Let $q$ be a prime power, $\sigma=\log q$, $d\ge2$, $d\le\sigma$,
$J=d\sigma$ and $D=(d+1)\sigma$. Let $S$ be any known domain of incident
flags in $\mathrm{PG}(d,q)$ of size at most $e^{J+\Delta}$, with
$\Delta\ge0$. For a consistent word of length $n$ in $S$, one can
record $O(qD)$ slots in full, and give all remaining slots domains of
size at most $e^{J+O(d)}$ using only the recorded values, $S$, and
$O(n\log(d+1))$ nats of labels. In particular the number of words is at most
$$
 \exp\{(J+O(d))n+O(qD\Delta)\}. \tag{1}
$$
The point of the statement for compression is that the small domains
are known **before** decoding any unrecorded value.

Put $z=\sqrt q$. Run one scan of the whole remaining word per level
$w=1,z,\ldots,z^{2d-1}$.
After the last level we allow a terminal count at $w=q^d$.
The scan at $w$ handles only forms in a set $U_w$, initially all forms.
Every active slot has its form in $U_w$. We will show
$$
 |U_w|w \le e^{J+O(d)}. \tag{2}
$$
Start a fresh copy of the domain restricted to $U_w$, ignoring all
constraints from previous scans except membership of the form in this set.
Earlier **levels** have already finished before this scan begins.

## One level

At each active slot use the common-domain scan on this copy, updating
only on recorded slots of the present level. Write $n_y$ for the
current number of live partners of form $y$ and $s_y$ for the rank
of the span of earlier recorded forms whose points hit $y$.
For $w\le v\le zw$ use
$$
 M(v)=\sum_{y\in U_w:\ n_y\ge w} 2^{-s_y}\min(n_y,v).
$$
Take the least $v$ with $M(v)\ge q^d$ when it exists. For the current
flag $(a,b)$ apply these rules.

* If $n_b<w$, declare the slot cheap. There are at most $|U_w|w$
  such choices by (2).
* If $n_b\ge w$ and no $v$ exists, declare it cheap for $n_b<zw$,
  and pass it to the next level otherwise.
* When $v$ exists and $w\le n_b<v$, declare it cheap.
* For $n_b\ge v$, draw $y$ proportionally to the summands and $x$
  uniformly among its live partners. Record the slot if
  $\Pr(a\perp y,\ x\not\perp b)\ge1/(8q)$. Otherwise pass it if
  $\Pr(x\perp b)>1/4$, and declare it cheap in all remaining cases.

The second rule's cheap count is bounded by $2^d M(zw)$, and in the
case $w\le n_b<v$ it is bounded by $2^d M(v)=2^d q^d$. For the last
rule, the form and joint maximum atoms are at most $v/M$ and $1/M$,
where $M=M(v)$. At most $2^d M/v$ forms have $n_b\ge v$. When
$\Pr(a\perp y)<1/(2q)$, variance gives $O(q^{d+1}v/M)$ choices of
$a$, so mixing bounds the number of incident pairs by $O(2^d q^d)$.
Otherwise the small conflict probability and $\Pr(x\perp b)\le1/4$
give centered mutual term of magnitude $\gg1/q$ and hence
$O(q^{2d}/M)$ choices by the centered tensor inequality of the
[common-domain scan](incident-law-compression.md#1-covariance-and-the-last-scan).

For a recorded slot the rank increases on at least $1/(8q)$ of
the weight. Thus $M(v)$ drops by a fraction at least $1/(16q)$,
and every fixed-argument potential is nonincreasing. While $v=w$
this allows $O(qd)$ records by (2). Once $v>w$ the
threshold must grow by a factor at least $(1-1/(16q))^{-1}$ per
record until infeasible, since $M(v')\le(v'/v)M(v)$ for $v'\ge v$.
Thus each level has $O(q\sigma)$ records.

## A union over the completed history

Include in $U_{zw}$ all forms with $n_b\ge zw$ at the first
no-threshold state, if it occurs. This covers every no-threshold
pass by monotonicity and contributes at most $2^d q^d/(zw)$ forms.

Also include every form with $\Pr(x\perp b)>1/4$ at **any**
feasible state. To count them, partition those states into consecutive
pieces in which the threshold $v$ and $M(v)$ each vary by at most a
factor two. There are $O(D)$ pieces since $v$ is nondecreasing,
$M(v)=\max\{q^d,M(w)\}$ is nonincreasing on feasible states, and
$M(w)\le Q_d w$, where $Q_d=1+q+\cdots+q^d$.

Within a piece let $p_y$ be the probability of $y$ at its first state.
At subsequent states the mass of $y$ is at most $4p_y$ since its
degree decreases, rank increases weakly, and threshold at most doubles.
For each $y$ with $p_y>0$ let $f_y(x)$ be the supremum of the uniform
live-partner probabilities at states of this piece with $n_y\ge w$.
Then
$$
 \|f_y\|_\infty\le1/w,\qquad \sum_x f_y(x)\le 1+\log Q_d.
$$
Indeed the sets are nested, so ordering partners in reverse order
of deletion bounds the $j$th supremum by $1/j$, including ties.
Thus $f=4\sum_y p_y f_y$ dominates every point law in this piece
and has $\|f\|_\infty\le4/w$ and $\|f\|_1=O(D)$.
The mean form hit mass is at most $O(D/q)=o(1)$, uniformly as
$q\to\infty$ since $d\le\sigma$. Incidence variance for this
unnormalized measure bounds the number of forms of hit mass
above $1/4$ by $O(q^{d-1}\|f\|_2^2)=O(Dq^{d-1}/w)$.
Over all pieces this contributes $O(D^2 q^{d-1}/w)$.

Take the union of the two contributions as $U_{zw}$, intersected
with $U_w$. This covers every passed slot, and
$$
 zw |U_{zw}|\le q^d(2^d+O(D^2/\sqrt q))=e^{J+O(d)}.
$$
This proves (2) by induction since $Q_d\le 2q^d$. The step $\sqrt q$
absorbs the polynomial overhead uniformly even for very slowly growing
$d$. At the terminal level each form has fewer than $q^d$ partners,
so (2) covers the whole remaining domain.

## Decoding and application

Transmit each slot's final level and whether it was recorded or cheap,
then the recorded values as indices in $S$. This specifies which
slots are active at each level. The decoder can reconstruct the entire
history of each scan from just its recorded values, including the union
needed by the next scan. The cheap domain at a given state is the union
of the cheap alternatives there. All unrecorded flags belong to their
domains since each active flag remains consistent with all earlier
records of its level. There are $2d$ scans, with $O(q\sigma)$ records
each, proving the assertion and (1).

At a refresh with $K=\eta\Delta\ge\sigma$ in
[joint flag compression](joint-flag-compression.md#2-scales-and-histories),
use this procedure in place of the temporary scan. The labels and
endpoint labels cost $O(t\log(d+1))$ and the recorded slots cost
$O(qD\Delta)$ beyond their $J$ allowances. Thus one may take
$$
 J_*=J+O(d),\qquad B=O(qD\Delta+td).
$$
Over geometrically decreasing scales the total scan deletions and
losses charged at $O(B/K)$ are $O_\eta(qDh+td/\sigma)$, where
$h=\lceil\log_2(2d+2)\rceil$. This removes the quadratic logarithm
from the **scan**. The [fixed empirical tests and single stopping time](single-log-incident.md)
also reduce the exposure cost to $O(qD)$ per round.
