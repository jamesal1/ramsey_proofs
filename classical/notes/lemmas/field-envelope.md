# An explicit gain at every fixed ratio beyond saturation

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. [Comparison](../targets/growing-flags.md#beyond-the-full-first-moment).
Use base-$q$ logarithms. Fix a prime power $q>2$ and take
$t/k\to r=u+\delta$, where $\lambda=-\log(1-1/q)$,
$u=1/\lambda$, and $\delta>0$ is fixed. Put
$$
 c_q=-\log[(1-1/q)(1+(q-1)^{-2})],\qquad s_0=1-u/(2r).
$$
Choose $0<\rho<1/2$, $0<H<1$ with
$$
 (1-\rho)(1-\rho H)>s_0+.0061/r,\qquad
 H(2-\rho)<(u-.182-2H)c_q.                                      \tag{1}
$$
Define
$$
 K=\rho/(1-\rho),\quad a=\min(.082,\rho H),\quad
 p=\min\left\{\frac{\delta}{1+2/K},\frac{a}{2+5\delta}\right\},
 \qquad B=p\delta-\frac{1+2/K}{2}p^2.
$$
Then
$$
 \boxed{\displaystyle\liminf_{k\to\infty}\frac{\log R(k,t)}k
       \ \ge\ s_0+\frac{B}{ur}.}                                \tag{2}
$$
In particular $B\ge p\delta/2>0$. The universal choice
$H=.17$, $\rho=u/(2.72r)$ satisfies (1). Indeed the first left
side exceeds $1-1.17\rho$, and $(u-.522)c_q>.34$ by
$u>2.7095$, $c_3>.165$ and
$c_q/\lambda\ge5/9$ for $q\ge4$ from the [minor estimate](ternary-ends.md#other-fixed-fields).
For $r=3$ use $q=3$, $H=.21$, $\rho=.39$ to obtain
$$
 \liminf k^{-1}\log_3 R(k,3k)\ge1-u_3/6+.00070.
$$
Here $2.70950<u_3<2.70952$, $a=.0819$, $.02371<p<.02374$,
and $B>.00570$. Three maximizes the [product rate](flag-ratio-profile.md#fixed-ratios)
at this ratio since it beats two and $3\ln(4/3)/2$.

The [earlier strict improvement](fixed-ratio-overlap.md) left the
gain unspecified in general. Formula (2) supplies an explicit
gain after field optimization at every fixed ratio above the old
binary–ternary product switch, since every maximizing field there
has $q>2$ and $r>u_q$ by the [field comparison](../targets/growing-flags.md#beyond-the-full-first-moment).
Use the stronger [short-interval estimates](scaled-saturation.md)
when applicable.

## Excluding cheap stalls

Sample the [nonincident list](fixed-ratio-overlap.md#statement)
of order $\lfloor q^{sk}\rfloor$ with $s<s_0+\lambda B/r$.
It is $K_k$-free by triangularity. We count independent subsequences
at prescribed positions. Costs are negative log probabilities divided
by $k^2$, with $o(1)$ errors. A cost of $r-u/2+\lambda B$ suffices
after the union bound. We use
$$
 B\le p\delta\le .0164,\quad \lambda B<.0061,\quad
 \eta=\lambda p<.0152 .
$$
Write $y=z_i/k$ for the log loss of forms, $G$ for the total regular
count and $g_i$ for the number of preceding regular steps in the
[pattern argument](fixed-ratio-overlap.md#1-the-cost-of-a-prescribed-pattern).
Discard $G/k<u-.182$ since $.182^2/2>.0164$. Thus
$g_i/k\ge uy-.182-o(1)$ by regular decay on the remaining steps.
For $y\le.5$ discard paths unless
$$
 g_i/k\ge uy-\frac{p\delta}{u(1-y)-.182}-o(1).
$$
Indeed [excess decay](ternary-improvement.md#two-refinements-to-the-pattern-bound)
charges the excess $\lambda(uy-g_i/k)$ on every remaining regular
step, of which there are at least $(u(1-y)-.182-o(1))k$.

For $\lambda a-o(1)\le y\le1-\lambda(a-p)$ we may charge
$(1+\eta)k$ per stall before scaling, up to $O_q(\log k)$.
To see this, exclude a stall set of size at least $q^{z_i-\eta k}$
by the [quadruple bound](ternary-improvement.md#an-energy-witness-for-any-fixed-field).
It saves $l(\nu g_i/k-2y-\eta)$ over the pattern cost $r-u/2$,
where $\nu=-\log((q^2-3q+3)/q^2)$ and $2.70<\nu u<3$, $\nu\le1$
as in the [middle estimate](ternary-middle.md). Use the first
applicable row.

| $y$ at most | $l$ | Lower bound for $\nu g_i/k-2y-\eta$, up to $o(1)$ |
|---|---|---|
| $.055$ | $.46$ | $\lambda(.70a-p-1.27p\delta)$ |
| $.12$ | $.43$ | $.70\cdot.055-.0076-.0152$ |
| $.5$ | $.21$ | $.70\cdot.12-.0141-.0152$ |
| $.9$ | $.04$ | $.70\cdot.5-.182-.0152$ |
| $1-\lambda(a-p)$ | $.49\lambda(a-2p)$ | $.70\cdot.9-.182-.0152$ |

Each row satisfies $2l<1-y-\eta$ with fixed slack. For the first
row use $3/(.945u-.182)<1.27$ and $a\ge(2+5\delta)p$.
The product there is at least $.46\lambda(.40p+2.23p\delta)$.
The next three products exceed $.0061$, and the last exceeds
$\lambda p\delta$ by $a-2p\ge5p\delta$. Thus each saving exceeds
$\lambda B$. Counting these exceptions needs only $q^{o(k^2)}$
additional choices. On remaining paths check the small stall set
from the past at each marked step, multiplying the point probability
by the form success bound $O_q(q^{-z_i})$.

## Fractional rank at both ends

Take $D=\lfloor Hk\rfloor$. With high probability every $j\le D$
positions have rank at least $\rho j$ on either coordinate.
Indeed for $h=\lfloor\rho j\rfloor$ the cost of containment in an
$h$-space after counting spaces is $(j-h)(k-1-h)-O_q(j)$ before
scaling, exceeding $sjk$ by $\Omega(jk)$ by (1). Use only the
consequences for the exposed end lists below.

Expose the first $D$ points and last $D$ forms in reverse order
on the latter side. For either end of rank $h$, deficiency $b=D-h$
and prefix ranks $R_j$, integration of $\max(\rho x,x-b)$ gives
$$
 \sum_{j=1}^D R_j\ge (h^2+Kb^2)/2.
$$
The crossing $b/(1-\rho)$ lies in $[0,D]$. This replaces the
projected triple count by a weaker quadratic penalty that works
even at stream exponents close to one.

Use the [two-minor estimate](ternary-ends.md#chronological-bases-and-projected-directions)
on the chronological basis of each end. For minor size $m$ the
coefficient description costs at most $m(D+b)+o(k^2)$ unscaled
symbols. Its additional avoidance cost is $T\ge c_qm$ per regular
middle step. There are at least $(u-.182-2H-o(1))k$ such steps,
so (1) absorbs the full description since $b\le(1-\rho)D$.

Every middle step has $y\ge\lambda a-o(1)$ by the initial basis.
If $y>1-\lambda(a-p)$, a stall still costs at least
$(1+\eta)k-o(k)$ before scaling. Its form costs $yk-O_q(1)$
uniformly given its point, and the point must avoid the last basis
at cost at least $\lambda a k-O_q(1)$. The previous section covers
all remaining middle stalls.

Write $b_1,b_2$ for the two deficiencies **divided by $k$**, and
$S$ for the middle stall count divided by $k$. Summing as in the
[two-end count](post-saturation.md#counting-both-ends-with-the-middle)
gives a cost at least
$$
 b_1+b_2+(1+\lambda p)S+
 \frac\lambda2\big[(r-b_1-b_2-S)^2+K(b_1^2+b_2^2)\big].
$$
Here the square combines the cross tests on the two bases, the
internal rank sums and the regular middle steps paying for both
bases and all previous regular middle steps. No global stream
condition is imposed on the remaining draws.
Subtract $r-u/2$, divide by $\lambda$ and put $X=b_1+b_2+S$.
Completing squares leaves
$$
 B+\tfrac12(\delta-X-p)^2+\tfrac K2\sum_{i=1}^2(b_i-p/K)^2.
$$
This proves (2) by the union bound.
