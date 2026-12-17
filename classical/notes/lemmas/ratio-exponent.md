# Pricing terminal stalls against the last rank

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. [Frontier](../../README.md).
Use the [nonincident construction](field-envelope.md), base-three logs,
$\lambda=\log_3(3/2)$, $u=1/\lambda$, $t/k\to r=u+\delta$,
$.15\le\delta\le .291$. Write
$$
 K=.62,\qquad b_*=\delta/(2+K),\qquad p=Kb_*,
 \qquad e=(p-(.268-b_*-.045)/2)_+ .
$$
Then
$$
 \boxed{\liminf\frac{\log_3 R(k,t)}{k}\ge
  1-\frac{u}{2r}+\frac{K\delta^2/(2(2+K))-e^2/.72}{ur}.}
$$
In particular the extra term is greater than $.00118$ at $r=3$,
since $2.70950<u<2.70952$, $e<.014$, and
$.62(.29048)^2/5.24-.014^2/.72>.00969$.
Even optimizing the [previous field formula](field-envelope.md) there
gives an extra term at most $.082\delta/((2+5\delta)ur)<.00086$.
Three is the maximizing field for the previous envelope at three.
For $q\ge4$ even the unsaturated rate is at most $3\ln(4/3)/2$
in natural logs, and the binary rate is $(5/6)\ln 2$.

## A cheaper description of two-minor systems

This step holds for any fixed field, with costs in field symbols.
For an end list of length $D$, rank $h$ and deficiency $b=D-h$,
take a chronological basis. Let $m$ count a maximum number of
coefficient rows admitting two disjoint full column minors, as in
[the avoidance bound](post-saturation.md#two-disjoint-minors).
A basis row cannot be chosen. All coefficients together can be
specified in at most
$$
 m\max(D,2b)+O_q(D\log(D+1))
$$
symbols. In particular $m=0$ requires just axis directions.

Write the chosen $m$ rows, arranged by the two minors and the
remaining columns, as $[A_I,A_J,Z]$, with $\operatorname{rank}Z=z$.
These cost $2m^2+z(h-m-z)+O_q(D)$ by specifying independent rows
of $Z$ and the coefficients of the rest. For another dependent
row, subtract a combination of the chosen rows clearing $I$, to
obtain $[0,v,w]$. The combination costs $m$ symbols. Clearing $J$
instead would leave $w-vU$ on the last coordinates, $U=A_J^{-1}Z$.
If both $w$ and $w-vU$ are nonzero, they have the same singleton
support by maximality, since distinct nonzero indices would extend
both minors. Thus $vU$ lies on a specified axis and $v$ costs
at most $m-z+1$ symbols after recording the index.

Otherwise interchange the minors as needed to arrange $w=0$.
If $vU=0$ the same count holds. If $vU\ne0$, for every $j$ with
$v_j\ne0$ the row $U_j$ must be proportional to $vU$. Indeed
$I$ extended by column $j$ is invertible on the augmented rows.
The other minor with $j$ omitted and any two last columns added
must then be singular. After normalizing $A_J$ to the identity
and clearing $v$, these determinants up to sign are precisely the
two-column determinants of $U_j,vU$. Hence all occupied rows
of $U$ span at most a line. Specify a nonzero such row by its
index. All rows in that line, including zeros, number at most
$m-z+1$ by the rank of $U$. This proves the same encoding bound.
The total main cost is therefore
$$
 2m^2+z(h-m-z)+(b-m)(2m-z)=2mb+z(h-b-z)
 \le m\max(D,2b).
$$

## Controlling the middle

Sample $\lfloor 3^{sk}\rfloor$ positions for $s$ strictly below
the displayed target. The excess required over the pattern cost
$r-u/2$ is at most $.0101\lambda$ in units of $k^2$.
Use the [regular and stalled pattern estimate](ternary-middle.md)
with $y$ the fractional log loss of available forms, $G$ the
regular count and $g_i$ its value before the step.
Discard $G/k<u-.15$ since $.15^2/2>.0101$.
Thus $g_i/k\ge uy-.15-o(1)$. For $y\le.5$ improve the subtracted
term to $.0101/(u(1-y)-.15)$ by charging excess decay to each
remaining regular step as in [the earlier bound](field-envelope.md).
It is at most $.0046$ for $y\le.11$ and $.0085$ for $y\le.5$.

The following table gives stall surplus $a$ in units of
$\lambda k$ beyond $k$, up to $o(k)$. Use the first applicable
row, with $v=(1-y)/\lambda$.

| $y$ at most | $a$ | $l$ |
|---|---|---|
| $.06$ | $.70y/\lambda-.040$ | $.43$ |
| $.11$ | $.069$ | $.42$ |
| $.50$ | $.069$ | $.22$ |
| $.90$ | $.069$ | $.035$ |
| $.94$ | $.069$ | $.015$ |
| $1$ | $\min(.069,v-.045)$ | $.022\lambda$ |

Nonpositive surpluses follow from the basic estimate. For positive
$a$ use the [quadruple test](ternary-improvement.md#an-energy-witness-for-any-fixed-field)
with $\eta=\lambda a$ and $\nu=1$. Each row has
$2l<1-y-\eta$ with fixed slack. For the last row this follows
from $v-a\ge.045$. A large stall set saves
$l(g_i/k-2y-\eta)$ over the pattern estimate, exceeding
$.0101\lambda$ in each row. Indeed use $u-2>.70$ and the above
subtractions, giving respective lower bounds up to $o(1)$
$$
 .43(.040\lambda-.0046),\quad .42(.042-.0046-.069\lambda),\quad
 .22(.077-.0085-.069\lambda),\quad .035(.35-.15-.069\lambda),
$$
$$
 .015(.63-.15-.069\lambda),\qquad
 .022\lambda(.658-.15-.069\lambda).
$$
The remaining stall set size bound is checked from the past at
each indicated step, as in the cited proof.

## Both ends and the variable charge

Set $H=.268$, $D=\lfloor Hk\rfloor$, $\rho=K/(1+K)$.
As in [fractional rank counting](field-envelope.md#fractional-rank-at-both-ends),
every prefix of either end has rank at least $\rho$ times its length
with high probability simultaneously over choices of positions,
since $(1-\rho)(1-\rho H)>.553>s$.
Apply this restriction only to the two exposed ends. The number
of regular middle steps is at least $(u-.15-2H-o(1))k$.
The improved description cost is absorbed in the avoidance
loss of these steps since
$$
 (2-2\rho)H<.331<.165(u-.15-2H),\qquad c_3>.165.
$$
Thus for $b_1,b_2$ now denoting the two deficiencies **divided
by $k$** and $S$ the middle stall count divided by $k$,
the [two-end accounting](post-saturation.md#counting-both-ends-with-the-middle)
gives cost at least
$$
 X+\frac{\lambda}2[(r-X)^2+K(b_1^2+b_2^2)],\qquad
 X=b_1+b_2+S,
$$
before adding stall surpluses. The term $K b_i^2$ follows by
integrating the rank bound $\max(\rho x,x-b_i)$.

Write $A=b_1-b_*$, $B=b_2-b_*$. Early stalls in the first row
have surplus at least $.70(H-b_1)-.040\ge p-.70 A$ by initial
basis avoidance, since $b_*<.112$, $p<.069$. In the last row
there is also the surplus $H-b_2-v$ from the form cost plus
avoidance of the last basis. Taking the better gives at least
$$
 \max\{\min(.069,v-.045),H-b_2-v\}
 \ge \min\{.069,(H-b_2-.045)/2\}\ge\min\{p,p-e-B/2\}.
$$
All other stalls have surplus at least $p$.

Subtract $r-u/2+\lambda K\delta^2/(2(2+K))$ from the total
cost and divide by $\lambda/2$. The remainder is at least
$$
 (A+B+S)^2+K(A^2+B^2)-2S\max\{0,.70A,e+B/2\}.
$$
For each branch the minimum over $A,B$ is
$c(\theta)S^2-2e'S$ where
$$
 c(\theta)=1-\frac{2K(1-\theta)+(K+1)\theta^2}{K(K+2)},
 \qquad (\theta,e')=(0,0),(.70,0),(.50,e).
$$
Indeed the quadratic matrix has diagonal $1+K$ and off-diagonal
one. All three coefficients are positive and $c(.50)>.36$.
The loss is thus at most $e^2/.36$, proving the displayed
bound after the union bound over $3^{(sr+o(1))k^2}$ position
choices. The sampled graph excludes $K_k$ by triangularity.
