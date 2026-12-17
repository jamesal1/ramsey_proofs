# A quartic bound from eighteen simultaneous Ramsey estimates

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Integer checker](../../experiments/exchanges/ratio_hybrid/joined.cpp) · [Quartic and outer estimates](../../experiments/exchanges/ratio_hybrid/joined.hpp) · [Replay](../../experiments/README.md)

This computer-assisted draft combines the [eighteen-plane proof](dense-envelope.md)
with the [quartic construction](varying-start.md). It uses the same
[graph implication](dense-contraction.md#the-graph-implication) from
the Chen–Fan–Wang score and Gu's weight change. That argument needs
independent review. The numerical tests have no Lean formalization here.

## Statements

With natural logarithms, the proposed bounds are
$$
 \limsup_{k\to\infty}\frac{\log R(k,k)}k\le 1.22860025420637,
 \qquad R(k,k)\le3.41645^k\quad\text{eventually},
$$
and, for sufficiently large $k$ and all integers $t\ge k$,
$$
 \boxed{R(k,t)\le\binom{k+t-2}{k-1}
       \exp\big(-.15769k-.05231\min(t-k,k)\big).}
$$
In particular the log saving for $t\ge2k$ is at least $.21k$.
The previous [variable-input proof](varying-start.md) gave $.1676k$
there. The two estimates are asymptotic and supply no explicit starting
order.

## How the two calculations interact

A global plane $(a,b)$ bounds the log order by $ak+bt+o(N)$ uniformly
for $2\le k,t\le N$. A density plane has the extra hypothesis of a
specified minimum red density. We use the 18 global planes of the
[earlier proof](dense-envelope.md#a-finite-family-of-estimates) in both
orders. These are a prerequisite of the new calculation. The two
steps can be checked consecutively. There is no new circular dependency.

For $m=(t+k)/2$ and $y=(t-k)/(t+k)$, the earlier proof controls each
imbalance interval by two affine bounds. It compares those bounds to
nine individual inner planes. Instead, use the same choices of starting
parameters as proposals for a comparison to the single concave function
$$
 Q(y)=1.22878-.85y^2-.42y^4,\qquad |y|\le.33.
$$
This keeps information between the individual supporting planes. To
verify the comparison, sort $k\le t$. On every interval the program
fixes one threshold $.5-\delta$ in red and the complementary threshold
$.5+\delta$ in blue. At least one is met. The two chains produce
$(a,b)$ and $(u,v)$ respectively. At both ends $z$ of the interval it
checks
$$
 \max\{a(1-z)+b(1+z),\ v(1-z)+u(1+z)\}\le Q(z)
$$
with downward rounding of $Q$. Concavity suffices between the ends.
The 902 consecutive intervals cover $[0,.33]$, each using 220 rows
for each color. Symmetry gives $\log R(k,t)\le mQ(y)+o(N)$ throughout
the stated range.

For $z=0,.001,\ldots,.29$, take the tangent
$$
 (h+d,h-d),\qquad
 h=.61439+.425z^2+.63z^4,\qquad d=.85z+.84z^3.
$$
The normalized line is $Q(z)+Q'(z)(y-z)$. It is global. Indeed at
$y=.33$ the old plane $(.96,.366801)$ lies below the curve and hence
below the tangent. The old plane has more negative slope than any of
these tangents, so it suffices to the right. Reflection gives the other
tail and the reversed planes. Both coefficients are rounded up using
upper and lower estimates for $d$.

Add these planes to the original list in both orientations. The lower
convex hull retains 357 entries. Interpolation is used only between
whole global planes or between two bounds at the same density. Thus
even an unnecessary deletion from the hull would merely discard a
possible estimate. The proof never takes the better coordinate of
each of two different planes.

## Recomputing the outer estimates

For each first coefficient $a$ below, choose $x$ with $-\log x\le a$.
Use the outer construction of the 18-plane proof at density $1-x$,
now choosing each starting plane by interpolation on the expanded
hull. Two chains use initial parameters differing from the nominal seed
by $\pm.00055$. Their second coefficients straddle $a$. Interpolate
to second coefficient $a$, then use the [degree step](dense-transfer.md#a-degree-step)
and exchange colors. The five calculations use the same input hull.

| $a$ | New second coefficient | Rows per chain |
|---:|---:|---:|
| .96 | .36675223845385 | 2,650 |
| 1 | .34651589999664 | 2,650 |
| 1.04 | .32768708161067 | 2,650 |
| 1.06 | .31874956940053 | 4,800 |
| 1.08 | .31013488421441 | 2,650 |

The older outer output at $1.06$ was $.31879825008119$.
Insert the five new planes in both orientations and form the hull
again. Use it at **every** row of the half-density calculation with
the same six final parameters as the 18-plane checker. At 3,600 rows
this gives log rate $1.22860114082069$. At 4,800 rows we obtain the plane
$(.76021436516176,.46838588904461)$. One color has density at least
one half. At equal targets the sum is $1.22860025420637$ and the
checker gives $\log(3.41645)\ge1.22860200027106$. This leaves a strict
margin for the $o(k)$ error. The comparison with the earlier
$1.228635305$ includes both a change of input planes and finer density
steps.

## Savings for unequal targets

Let $c=.15769$ and $b=.05231$. On $0\le y\le.33$ compare with the
concave target
$$
 B(y)=2\log2-(1-y)\log(1-y)-(1+y)\log(1+y)-c(1-y)-2by.
$$
Here $t-k\le k$. For the entropy loss use
$$
 (1-y)\log(1-y)+(1+y)\log(1+y)
 =\sum_{j\ge1}\frac{y^{2j}}{j(2j-1)}
 \le y^2+\frac{y^4}{6(1-y^2)}.
$$
The series follows by integrating the geometric series for the second
derivative twice. On $[.004,.33]$ the coefficient $1/(6(1-y^2))$
is at most $.42$. Therefore $B(y)-Q(y)$ is at least
$$
 2\log2-1.22878-c(1-y)-2by-.15y^2 .
$$
The checker verifies this concave quadratic is strictly positive at
both ends.

On $[0,.004]$ repeat the two-color argument using the final hull.
At zero take the half-density calculation above. Elsewhere propose a
threshold shift $.373y_0$ at the left endpoint $y_0$ of the interval,
adjusting it if needed. For both endpoints check both affine costs
strictly against a lower bound for $B$ using the simpler loss estimate
$y^2/(1-y^2)$. The fixed complementary thresholds apply on that
whole interval. Strict progress across 43 intervals to $.004$ and concavity give the result.

For the next range use $\rho=k/t$ and write planes in the orientation
$at+bk$. For a plane $g=(a,b')$ define $D(g,x,s)$ by applying one
unrestricted weight step at density $1-x$ and initial tangent $s$.
If its density plane is $(u,v)$, return $(u,\max(v,-\log x))$ by
the degree argument. Put $T_{r,q}(g)=D(g,ra,qra)$, with $x=ra$ rounded
down before forming $s=qx$. Write $H_0=(.25725,1.22)$ and
$H_i=T_{.65,.5}(H_{i-1})$ for $1\le i\le5$. The eight comparisons are

| Range of $\rho$ | Global plane |
|---|---|
| $[.0100,.0181]$ | $H_5$ |
| $[.0181,.0305]$ | $T_{.55,.55}(H_3)$ |
| $[.0305,.0553]$ | $T_{.55,.55}(H_2)$ |
| $[.0553,.0843]$ | $T_{.50,.55}(H_1)$ |
| $[.0843,.1600]$ | $D((.346568,1),.13,.13\cdot.59)$ |
| $[.1600,.2106]$ | $D((.38813,.92),.19,.19\cdot.51)$ |
| $[.2106,.4394]$ | $H_0$ |
| $[.4394,.5100]$ | $(.327738,1.04)$ |

At each endpoint the checker verifies the rate per $t$ is strictly below
$(1+\rho)\log(1+\rho)-\rho\log\rho-.21\rho$. Concavity gives the
inequality throughout the interval. Since $.21=c+b$ this is sufficient
even in the overlap where $t-k<k$. The two ranges overlap since
$.49/1.51<.33$.

All comparisons are strict on finitely many compact intervals. Thus
the uniform $o(t)$ and Stirling errors are absorbed when $t\le100k$.
For $t>100k$ the [sparse tail proof](uniform-diagonal.md#the-sparse-tail)
already gives more than $.21k$ of log saving. This last step is needed
because $o(t)$ need not be small compared with $k$ for unbounded $t/k$.

## What remains for 3.415

The [last-row substitution](dense-envelope.md#reusing-the-last-starting-coefficient)
still applies. The last weight is $.69424867157832$. The final initial
plane has first coefficient $1.06$ and second coefficient $.31874956940053$.
Replacing just the latter by $b'$ decreases the certified exponent
by at least
$$
 \frac{.31874956940053-b'}{1+.69424867157832}.
$$
The integer comparison therefore shows that a **sufficient open step**
for the base $3.415$ is
$$
 \log R(k,t)\le 1.06 k+.31803330682631 t+o(k+t)
 \quad\text{uniformly for }2.10\le t/k\le2.48 .
$$
The planes at first coefficients $1$ and $1.10$ cover the two other
ranges by slope and endpoint checks. At $t/k=2.28$ the final hull
exceeds the proposed line by at least $.00163307866922$ per $k$.
No convex combination of the retained inputs can bridge that gap.
This is a limitation of that particular substitution and list of bounds.
It gives no lower bound on Ramsey numbers.
