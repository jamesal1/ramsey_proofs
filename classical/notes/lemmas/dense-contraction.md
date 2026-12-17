# A symmetric intermediate bound for diagonal Ramsey numbers

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · [Integer checker](../../experiments/dense_ratio/contraction.cpp) · [Replay](../../experiments/README.md) · Investigation

**Computer-assisted proof draft.** With natural logarithms the calculation gives
$$
 \limsup_{k\to\infty}\frac{\log R(k,k)}k\le1.22951224690177,
 \qquad R(k,k)\le3.4196^k\quad\text{for all sufficiently large }k.
$$
The checker verifies the finite inequalities. The graph argument below is a
paper proof and needs independent review. There is no Lean verification of
this result.

The method uses the two-set score of [Chen, Fan and Wang, §2](https://arxiv.org/abs/2612.04894)
and the weight change, entropy inequality and simultaneous contraction of
[Qiyuan (Alex) Gu, §§4–5](https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/cbbd4f87ad3630d1eeefce5c0a193b7f8664ca63/diagonal-ramsey/paper/diagonal_ramsey_bounds.tex).
The unrestricted local calculation is also the [tilt calculation](fixed-ratio-hybrid.md)
in this portfolio. The improvement here is in the choice and combination of
bounds. In particular, use a **symmetric** intermediate bound, vary the
initial tangent with density inside each calculation, and interpolate two
bounds at the **same** density before taking a blue neighborhood. The proof
does not use any imported numerical estimate for Ramsey numbers. The sparse
factorial recurrence is unnecessary here.

## What was checked against Gu

We read the upper-bound recursion and ran the [pinned v5 checker](https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/30cf991dcd247924f1c3b4f7d0eb8bae53999f50/diagonal-ramsey/paper/verify_upper_bound.py)
and [v6 checker](https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/cbbd4f87ad3630d1eeefce5c0a193b7f8664ca63/diagonal-ramsey/paper/verify_upper_bound.py).
Their executable code agrees. Gu's density $0.655$ calculation returns
$(0.320002991170756,1.065948937479362)$. The blue degree cost is at most
$1.066$. Swapping colors gives his outer bound. The reverse implication
covers 26 intervals up to imbalance $0.26$, with the outer bound covering
the tail. The uniform contraction needed for this logic is proved below.
His half-density calculation gives $615855045157931/500000000000000$.
The new run starts afresh.

| Quantity | Gu | This calculation |
|---|---:|---:|
| Outer coefficients | $(1.066,0.32002)$ | $(1.06,0.319905)$ |
| Coefficients for comparison at red coefficient $0.72$ | $(0.72,0.525)$ | $(0.72,0.5235)$ |
| Diagonal log exponent | $1.231710090315862$ | $1.22951224690177$ |

Both off-diagonal comparisons are uniform upper bounds for $\log R(k,\ell)$
of the form $ak+b\ell+o(k+\ell)$, also valid with the colors reversed.
The second row on the right is a separate consequence. The two bounds used
in the new contraction are
$$
 I(k,\ell)=0.6148(k+\ell),\qquad O(k,\ell)=1.06k+0.319905\ell.
$$

## The graph implication

Fix a common scale $N$ and let all target orders range up to $N$. Every
$o(N)$ is uniform in these orders. A density bound $H(k,t)$ at $p$ means
$\log |G|\le H(k,t)+o(N)$ for graphs avoiding a red $K_k$ and a blue
$K_t$ with red density at least $p$. A global bound has no density
restriction. A pair consists of disjoint nonempty $X,Y$ with no red $K_k$
in their union, no blue $K_t$ in $X$ and no blue $K_\ell$ in $Y$. A pair
bound at $p$ means
$$
 w\log |X|+\log |Y|\le T=Ak+b\ell+Ct+\gamma N
 \quad\text{up to }o(N)
$$
whenever cross red density is at least $p-\xi_N$, for every fixed
sequence $\xi_N\ge0$ tending to zero. The uniform error may depend on
that sequence. A global bound on $Y$ gives the case $w=C=0$. Averaging
a balanced partition of a graph gives a pair with cross density at least
the graph density and both parts of size at least a third of the order.
Taking $t=\ell$ thus gives the density bound
$(Ak+(b+C)\ell+\gamma N)/(1+w)$. Singletons are harmless.

Suppose a pair bound $T_0$ is known at $p$ with weight $w_0$. Take
$w=w_0+\Delta$ with $\Delta>0$. For $0<x<1$ let $H(k,t)\ge0$ be a density
bound at $1-x$. Alternatively take $x=0,H=0$. Require $T\ge T_0+\Delta H$
for every target triple. Write $v=p+(1-p)r$ and
$D_p(r)=v\log(v/p)+(1-v)\log(1-r)$. For some $0\le r<1$ with $x+r>0$ require
$$
 E(q)=r(1-q)(-\log p-A-w\log(1-q))
       +q(D_p(r)-C-w\log q)\le0\quad(x\le q\le1).
$$
Use continuity at the endpoints. Then $T$ is a pair bound at weight $w$.

### Proof of the implication

For clarity we include the score argument underlying Gu's weight change.
Put $\tau=\sqrt N,\ \beta=1-N^{-1/8},\ d=p-\xi_N-N^{-1/8}$,
$1/\rho=1-w/\tau,\ 1/\sigma=1-1/(\beta\tau)$. Write $M=|Y|$ and let
$h$ be the cross red indicator. Define
$$
 K=\max_{f,g\ge0,\ \|f\|_\rho=\|g\|_\sigma=1}
       \sum_{iy} f_i g_y(h_{iy}-d),\qquad
 \Phi=M^{1-1/\beta}(K_+)^\tau .
$$
Hölder gives $\Phi\le |X|^w M$. Uniform test vectors at the desired
density give $\Phi\ge |X|^w M N^{-\tau/8}$, losing only $o(N)$ in the log.

Fix $\epsilon>0$. A violation of $\log\Phi\le T+\epsilon(N+k+t)$,
without any density condition, may be chosen with $k+t$ minimal. Within
it take a subpair of maximal score, dropping zero rows. This keeps a
violation. At positive score the signed array $W_{iy}=f_i g_y(h_{iy}-d)/K$
has row and column sums $\alpha_i=f_i^\rho$ and $\nu_y=g_y^\sigma$ by
equality in the one-vector Hölder maximizations. No column has zero
weight since removing it would increase $\Phi$. Put $L=(\Phi/M)^{1/w}$.
Each absolute row sum is at most
$\alpha_i^{1-w/\tau}M^{1/(\beta\tau)}/K=\alpha_i^{1-w/\tau}L^{-w/\tau}$.
It dominates $\alpha_i$, so $\alpha_i\le1/L$ and the absolute sum is
also at most $1/L$.

Restricting $g$ to a set $V$ and normalizing gives
$\nu(V)\le(|V|/M)^{1-\beta}$ by maximality. In particular columns with
$M\nu_y>\exp(N^{1/4})$ have mass $o(1)$. On the rest, writing
$\lambda'=1/(\beta\tau)$ gives
$g_y/M^{\lambda'}=\nu_y(M\nu_y)^{-\lambda'}\ge(1-o(1))\nu_y$.
Thus $\sum g_y\ge(1-o(1))M^{\lambda'}$. Each row has positive sum, so
its red column set $V$ has $\sum_{y\in V}g_y>d\sum g_y$ and hence
$\nu(V)\ge p-o(1)$ by Hölder. The $\nu$-average of the relative red
column degrees is consequently at least $p-o(1)$. Columns within
$N^{-1/8}$ of this mean or above it have mass at least
$1/(1+N^{1/8})$ by the upper bound one on degrees. They form $Y'$
with $\log |Y'|\ge\log M-o(N)$ by the subset inequality. All these
estimates are uniform, so the previous pair bound applies to $(X,Y')$.

Since $L\le |X|$, subtracting $w_0\log L+\log M\le T_0+o(N)$ from
the violation gives $\log L\ge H+\epsilon N/(2\Delta)$. For $x>0$,
draw $\lceil\exp(H+\epsilon N/(4\Delta))\rceil$ independent rows with
law $\alpha$. The expected number of equal pairs is little-oh of the
sample size by the atom bound. With probability tending to one, deleting
repeats leaves a fraction $1-o(1)$ of the sample. This many distinct
vertices must have blue density greater than $x$ by the bound $H$.
The expected blue fraction of all pairs of draws is therefore at least
$x-o(1)$. Some row has blue neighborhood mass $q\ge x-o(1)$. For $x=0$
take any row.

Let $U,P$ be its red and blue row sets and $V$ its red column set.
Write $u=\alpha(U)=1-q+O(1/L)$ and $m=\nu(V)\ge p-o(1)$.
Minimality bounds the two new scores on $(U,V),(P,Y)$ by
$\Phi e^{-A-\epsilon},\Phi e^{-C-\epsilon}$ respectively, since the
first reduces $k$ and the second reduces $t$. Restrict the test vectors
in the first pair and in the second use the column multiplier
$B_y=1-r+r\,\mathbf 1_V(y)/m$, normalizing in both. This gives
$$
 \frac{W(U,V)}m\le e^{-(A+\epsilon)/\tau}u^{1-w/\tau}m^{-1/(\beta\tau)},
 \qquad
 (1-r)q+r\frac{W(P,V)}m\le e^{-(C+\epsilon)/\tau}q^{1-w/\tau}\|Bg\|_\sigma .
$$
Empty row sets give the same inequalities with zero on both sides.
Since $B$ is bounded above and away from zero with $\mathbb E_\nu B=1$,
$\log\|Bg\|_\sigma=D_m(r)/\tau+o(1/\tau)$ by Taylor expansion.
Multiply the first inequality by $r$ and add the second. The column
identity and the absolute row bound give $ru+q+O(1/L)$ on the left.
Cancel the leading terms and multiply by $\tau$. The expansion is
uniform down to zero since $z^{1/2}\log^2 z$ is bounded on $(0,1]$.
Also $D_m(r)\le D_p(r)+o(1)$ since its derivative in $m$ is
$(1-r)\log(1+r/(m(1-r)))-r/m\le0$. We obtain
$0\le E(q)-\epsilon(r(1-q)+q)+o(1)$, impossible by continuity and
$x+r>0$. This proves the implication since $\epsilon$ was arbitrary.

## Local certificate and density rows

For $0<s<1$, take a real $z$ with
$$
 A\ge-\log p-w\log(1-s)+\frac{s}{1-s}z,\qquad
 C\ge D_p(r)-w\log s-rz .
$$
At equality in both bounds the concave function $E$ has $E(s)=0$
and $E'(s)=rz/(1-s)-w(1-r)$. Increasing $A,C$ decreases $E$ pointwise.
Thus equality $rz=w(1-s)(1-r)$ suffices on $[0,1]$, and
$rz\le w(1-s)(1-r)$ suffices on $[s,1]$.

Start each row at density $p$ with a global plane $(a,b)$, taking $A=a$
and a proposed rational tilt $0<r<1$. Choose positive weight $w_*$ no
larger than
$$
 \frac{a+\log p}{-\log(1-s)+s(1-r)/r},
$$
and $C\ge D_p(r)+w_*(-\log s-(1-s)(1-r))$. This uses the full interval
with $z=w_*(1-s)(1-r)/r$, and $x=0$ in the graph implication.

For a previously completed row giving $(U,V)$ at density $1-x$, propose
$\Delta>0$, let $W=w+\Delta$, and round $A'=A+\Delta U,\ C'=C+\Delta V$
up. Let $z$ be a lower bound for
$(1-x)(A'+\log p+W\log(1-x))/x$. Accept only if
$$
 C'\ge D_p(r)-W\log x-rz,\qquad rz\le W(1-x)(1-r).
$$
This is the second local case with $s=x$, and $b$ stays fixed.
The previous density row pays for the increase in weight. Rejected
proposals change nothing. Divide $(A,b+C)$ by $1+w$ and round up
after the last accepted step to get the next density row.

In `chain`, write $y=1-p$. The rows run from just above $s_0$
to $X$ in $n$ equal increments. The starting tangent is
$s=s_0+(X-y)(h+c(X-y)/(X-s_0))$, with the indicated integer roundings
in the code. Earlier rows with $x>s$ are considered in increasing $x$.
Only the values actually used must satisfy the inequalities.

| Use | Starting plane | $X$ | $s_0$ | $n$ | $h$ | $c$ |
|---|---|---:|---:|---:|---:|---:|
| Outer, first | $I$ | .346455811 | .1659 | 3072 | .27 | 0 |
| Outer, second | $I$ | .346455811 | .1662 | 3072 | .27 | 0 |
| Symmetric, both colors | $O$ | $.5\pm .37y_0$ | $.346\pm .2y_0$ | 340 | .375 | 0 |
| Additional comparison | $O$ | $.5\pm .37y_0$ | $.346\pm .2y_0$ | 64 | .375 | 0 |
| Diagonal | $O$ | .5 | .3456 | 2304 | .49 | −.2 |

## Closing the two estimates simultaneously

Let $\Lambda$ be the limsup of the maximum positive excess of
$\log(R(k,\ell)-1)$ over either $I$ or $O$ for $2\le k,\ell\le N$,
divided by $N$. It is finite by the binomial Ramsey bound. By definition
both planes with additive term $\Lambda N$ are global bounds up to $o(N)$.
This use of a **common** $N$ allows every reduction of a clique order to
keep the same error allowance.

A row starts with additive term $\Lambda N$. The positive initial weight
$w_*$ is free because the cutoff is zero. Inductively every earlier density
row has additive coefficient at most $\Lambda$, so each later increase
$\Delta$ costs at most $\Delta\Lambda N$. After dividing by $1+w$, the
additive coefficient is at most
$$
 \left(1-\frac{w_*}{1+w}\right)\Lambda .
$$
There are finitely many rows and each multiplier is strictly below one.
Use their maximum $\mu<1$ throughout. Thus we may prove both original
bounds with a smaller common allowance $\mu\Lambda N$.

**From $I$ to $O$.** At density $1-X$ the two rows give
$(0.31947059383429,1.06098588252658)$ and
$(0.32030331466164,1.05908928528731)$. Take the convex combination at
second coefficient $1.06$. The first coefficient rounds up to
$0.31990345585487\le0.319905$. This is valid for every ratio at this
density. While density is lower, pass to a largest blue neighborhood
and decrease the blue target by one. After $j$ such steps the starting
order is at most $X^{-j}(m+X/(1-X))$, where $m$ is the remaining order.
Stop at the required density or a singleton. Since $-\log X\le1.06$,
the second coefficient pays for every step. Apply the density estimate
only once. Swap colors to obtain $O$ with the smaller allowance.

**From $O$ to $I$.** Put $k\le\ell$ by symmetry and
$y=(\ell-k)/(\ell+k)$. At $y\ge0.27$ the already improved $O$ is at
most $I$, checked at the left endpoint and by the slope. For a remaining
interval starting at $y_0$, write $t=\lfloor0.37y_0\rfloor_S$ for
rounding down in units $1/S$. If red density is at least $0.5-t$, use
the first color row $(a,b)$. Otherwise blue density is above $0.5+t$,
so use the second row $(c,d)$ with colors exchanged. For both endpoints
of the interval the checker verifies
$$
 a(1-y)+b(1+y)\le 1.2296,\qquad c(1+y)+d(1-y)\le 1.2296 .
$$
Both comparisons are affine, so they hold throughout. The 79 intervals
are consecutive, starting at zero and ending at $0.27$.
This proves $I$ with the smaller allowance. The same check after closure,
with right side $0.72(1-y)+0.5235(1+y)$, takes 23 intervals. Sorting the
targets is permissible for this bound since the larger coefficient on the
smaller target gives the stronger ordering.

Consequently $\Lambda\le\mu\Lambda$ and $\Lambda=0$. This proves both
uniform estimates. Passing from $R-1$ to $R$ changes logs by at most a
constant, and one can take $N=\max(k,\ell)$. At equal targets some color
has density at least $1/2$. The last row with the now established $O$
gives coefficients $(0.76131099683416,0.46820125006761)$, whose sum is
$1.22951224690177$. To give a little room for different proposals the
checker also tests the relaxed ceiling $1.229513<\log(3.4196)$.
The gain in log exponent over Gu is $0.002197843414092$ per target.

## Integer audit

The unit is $1/S=10^{-14}$. For the lower logarithm on $[1,2]$ the
code uses $2\sum_{j=1,3,\ldots,31}u^j/j$, $u=(n-d)/(n+d)\le1/3$.
Downward rounding loses less than one unit on $u$, two on its square,
and three on each odd power by induction since $3/9+2/3+1<3$.
Including term divisions the error in units is bounded by
$2\sum_{j=1,3,\ldots,31}(3/j+1)$ plus
$2S/(33\cdot3^{33}(1-1/9))$, totaling below 100. Binary reduction
therefore uses the lower log of two for positive shifts and adds 100
units for negative shifts. Negation gives the upper bound for $\log(d/n)$.
For $D_p(r)$ the code rounds $v$ upward. Relative entropy increases on
$v\ge p$, and the second logarithm $\log(1-r)$ still upper bounds
$\log((1-v)/ (1-p))$ after rounding. The first is evaluated at the
rounded $v$. Both factors multiplying the logarithms are nonnegative.

The transcendental floating-point operations only propose tilts. The
initial formulas and the two acceptance tests above are integer
inequalities with directed rounding. Weights above 500 are skipped,
and the checker bounds the results of divisions and uses signed 128-bit
products. Both compiler replays used undefined-behavior sanitization.
