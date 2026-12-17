# Rank and avoidance just above saturation

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft for review.
[Target](../targets/growing-flags.md#beyond-the-full-first-moment).
Logs use base $q$.

Fix a prime power $q>2$, write $\alpha=1-1/q$, $\lambda=-\log\alpha$
and $u=1/\lambda$. There is a constant $\delta_q>0$ such that if
$t/k\to r=u+\delta$, $0<\delta<\delta_q$, then the iid
[nonincident list](fixed-ratio-overlap.md#statement) of size
$\lfloor q^{sk}\rfloor$ has no independent $t$-set with high probability
whenever
$$
 s<s_*(r)=\frac{\lambda r}{2}-\frac{\lambda\delta^2}{3r}
 =1-\frac{u}{2r}+\frac{\lambda\delta^2}{6r}.
$$
In particular $\liminf k^{-1}\log R(k,t)\ge s_*(r)$.
The [matching witness law](adjacent-witnesses.md) realizes a minimizing
rank profile using adjacent pairs of equal
points at the start and adjacent pairs of equal forms at the end,
with $\delta k/3+o(k)$ pairs at each end.

## Two disjoint minors

Let $V$ be an ordered list of $D$ projective vectors of rank $h$.
Measure its avoidance probability on a uniform vector in the dual,
including zero, and suppose it is positive. Write
$$
 P(V)=\Pr(\forall v\in V,\ x\cdot v\ne0)=\alpha^h q^{-T}.
$$
Choose any basis from the list, and express all entries as rows in
these coordinates, using fixed representatives. Choose a maximum
set of $m$ rows whose matrix $A$ has two disjoint invertible
$m$-column minors, with column sets $I,J$. Then
$$
 T\ge c_q m,\qquad
 c_q=-\log\big[\alpha(1+(q-1)^{-2})\big]>0.                     \tag{1}
$$
Indeed, conditional on avoiding the basis, the evaluations $X$ on
it are independent uniform nonzero scalars. Expand the $m$ tests
$AX\in(\mathbb F_q^*)^m$ in additive characters. The nontrivial
character mean on one nonzero scalar is $-1/(q-1)$. With $|b|$
denoting Hamming weight, the resulting probability is bounded by
$$
 \alpha^m\sum_{b\in\mathbb F_q^m}
 (q-1)^{-|b|-|bA_I|-|bA_J|}
 \le \alpha^m\sum_b (q-1)^{-3|b|}.
$$
The last inequality is Hölder applied to three permutations of the
same function. This proves (1).

Let $W$ be the span of the chosen rows and all coordinate axes in
$I\cup J$, transported to the ambient vector space. Its dimension
$w$ is at most $3m$. Modulo $W$, every row is zero or a scalar
multiple of a coordinate axis. Indeed, subtract a combination of
the chosen rows to clear $I$, and separately another to clear $J$.
If either remainder is supported on $I\cup J$ the claim follows.
Otherwise each has a nonzero coordinate outside $I\cup J$. Distinct
such coordinates would extend both minors with the new row.
Hence the two outside supports must be the same singleton.

After choosing the $h$ basis entries, all coefficient lists with this
$m$ can therefore be specified in
$$
 q^{4Dm+O_q(D\log(D+1))}                                       \tag{2}
$$
ways. Specify the selected rows using $mh$ symbols, the two sets
of columns, and for each remaining row a multiple of an axis and a
combination of at most $3m$ generators of $W$. This bound includes
choices of basis and selected indices.

## Ranks along the list

Take $s\le0.55$ and $D\le0.01k$. With high probability,
simultaneously for points and forms and every space $W$ of dimension
$w\le D$, there are fewer than $5w+1$ disjoint triples of stream
positions whose three entries in each triple span at most one
dimension modulo $W$. For fixed $W$, each triple has probability
at most $q^{-2(k-w)+O_q(1)}$, by choosing which entry gives the
direction and requiring the other two to lie in its span with $W$.
This includes the all-zero projection. Count $W$ by at most $q^{kw}$
choices of generators and the triples by $q^{3sk(5w+1)}$. The union
bound over $w$ tends to zero since $2(1-0.01)-3(0.55)>0.3$.

Apply this property to $V$ from one side of the stream, with $W$
as above. In a prefix of $j$ entries of rank $R_j$ the nonzero
projected directions number at most $R_j+w$. Indeed their distinct
axis representatives are independent and lie in the sum of the
prefix span and $W$. Group identical directions, including one
group for zero. Disjoint triples leave at most two entries per
group, so $j\le 2(R_j+w+1)+15w$.
Writing $b=D-h$, this gives
$$
 R_j\ge\max\{j-b,\ j/2-O(m+1)\},\qquad
 \sum_{j=1}^D R_j\ge\frac{h^2+b^2}{2}-O(D(m+1)).            \tag{3}
$$
For the sum integrate $\max(x-b,x/2)$ from zero to $D$.
When $2b\le D$ the integral is $(h^2+b^2)/2$.
Otherwise the shortfall is $(b-D/2)^2$, absorbed by the error
using the rank bound at $j=D$. Both estimates work in reverse
order as well.

## An interior estimate independent of the ends

Fix $0<H<0.01$ sufficiently small in terms of $q$ and put
$D=\lfloor Hk\rfloor$.
Use the [regular and stall pattern](fixed-ratio-overlap.md#1-the-cost-of-a-prescribed-pattern)
on all $t$ positions, with $z_i$ the log loss of available forms
before step $i$, $B_i$ the points causing a stall, and $G$ the
number of regular steps. We may restrict to
$$
 G\ge(u-\gamma)k,\qquad
 |B_i|<q^{z_i-\eta k}\quad (D<i\le t-D),                       \tag{4}
$$
for suitable fixed $\gamma,\eta>0$ and then sufficiently small
$\delta>0$. Here and below restrict $s<s_*(r)$, which ensures
$s\le0.55$ for small $\delta$.

Indeed, the reference cost in units of $k^2$ is $r-u/2$,
and $sr$ exceeds it by at most $\lambda\delta^2/6$.
The pattern estimate saves at least $\lambda\gamma^2/2-o(1)$
if the first condition fails. Otherwise there are at most
$(\delta+\gamma+o(1))k$ stalls. Require $\delta,\gamma<H/8$.
Every middle position has at least $Hk/2$ regular steps on either
side, so $a\le y=z_i/k\le1-a$ with $a=\lambda H/3$.
The [additive quadruple estimate](ternary-improvement.md#an-energy-witness-for-any-fixed-field)
at any failure of the second condition saves at least
$$
 l\big[(\nu u-2)a-\nu\gamma-\eta\big]-o(1),\qquad
 l=a/4,\quad \nu=-\log((q^2-3q+3)/q^2).
$$
Indeed the number $g_i$ of preceding regular steps satisfies
$g_i/k\ge uy-\gamma-o(1)$ by the remaining regular steps.
Choose $\eta<a/4$ and $\gamma$ small so the bracket is positive,
using $\nu u>2$, then $\delta$ small so both savings exceed
$\lambda\delta^2/6$. This proves (4) outside an event of probability
$o(1)$ after counting all position choices.

## Counting both ends with the middle

Fix the positions. Expose the first $D$ points and the last $D$
forms, the latter read backwards. Denote their parameters by
$(h_i,b_i,m_i,T_i)$ for $i=1,2$ in the notation of (1)–(3).
Both avoidance probabilities must be positive. We bound negative
log probability, allowing $o(k^2)$ errors throughout. Parameter
choices, including $T_i$ determined by integer domain sizes,
and all step masks cost only $q^{o(k^2)}$.

* The end lists and their mutual avoidance cost at least
  $$
  k(b_1+b_2)+\lambda h_1h_2-4D(m_1+m_2).
  $$
  Use (2) on both sides. Each prescribed dependent entry costs
  $k-O_q(1)$ once the basis is fixed. For the cross tests retain
  just the two bases. For each second basis entry a fresh uniform
  form avoids the first basis with probability
  $\alpha^{h_1}/(1-q^{-(k-1)})$. Drop the independence requirement
  on the second basis in bounding this cross probability.
* Given these lists, the first $D$ forms and last $D$ points pay
  for the internal tests. At each position the probability of
  avoiding a prefix of rank $R_j$, conditional on the own nonzero
  evaluation, is at most $\alpha^{R_j-1}$. By (3) the total cost
  is at least
  $$
  \frac{\lambda}{2}\sum_{i=1}^2(h_i^2+b_i^2)-O_q(D(m_1+m_2+1)).
  $$
  Only lists satisfying (3) are counted. We do not condition the
  remaining draws on the global triple property.
* Process the middle in order. Suppose there are $L$ regular
  middle steps and $S=t-2D-L$ stalls. At a regular step following
  $g$ regular middle steps, the point must avoid the entire last
  list, costing $\lambda h_2+T_2-O_q(1)$. Given any such point,
  successful form choice costs at least
  $\lambda h_1+T_1+\lambda g-O_q(1)$ since the domain starts
  at the first list's avoidance fraction and each regular step
  shrinks by at least the prescribed factor. The replacement of
  $-\log(\alpha+1/k)$ by $\lambda$ costs $O_q(1)$ per step.
  On a stall ignore the last list. By (4) the point probability
  is at most $q^{z_i-\eta k}/Q$, where $Q$ is the projective
  order, and the form success probability at most $O_q(q^{-z_i})$.
  Check this bound on $|B_i|$ from the past at each marked stall.
  The middle therefore costs at least
  $$
  \lambda L(h_1+h_2)+\lambda L^2/2+L(T_1+T_2)+(1+\eta)kS.
  $$

By (4), $L\ge (u-\gamma)k-2D\ge uk/2$. Hence (1) absorbs all
$O_q(D(m_1+m_2))$ losses in $L(T_1+T_2)$ by our initial choice
of sufficiently small $H$. The constants in (2)–(3) are independent
of $H,\gamma,\eta$. Put $B=b_1+b_2$. Adding gives a cost at least
$$
 kB+\frac{\lambda}{2}\big[(t-B-S)^2+b_1^2+b_2^2\big]
 +(1+\eta)kS-o(k^2).
$$
Require also $\lambda\delta<\eta$. The expression is minimized
at $S=0$, since the slope there is at least $(\eta-\lambda\delta-o(1))k$.
Using $b_1^2+b_2^2\ge B^2/2$ and minimizing the remaining quadratic
at $B=2(t-uk)/3$ gives $rs_*(r)k^2-o(k^2)$. The union bound over
at most $q^{stk}$ position choices finishes the proof.
