# Removing the factor from the short clique length

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · [Supersaturation](clique-supersaturation.md) · [Entropy estimate](short-clique-density.md) · [Decreasing independence budget](iterated-divisor.md)

**Paper extension in two colors.** Use dimension $j\to\infty$, $t\le j^3$,
$A=\log(t/(j^{3/2}\log t))\to\infty$, and integer $t/A\le T\le t$.
Suppose $\alpha(G)<T$, $h=j/T$, $L=\log(T/j)$,
$\log M\ge jL$, and open clique links have caps $M_s=M h^s$
as in the [short clique estimate](short-clique-density.md#statement).
For any two nonempty subsets with deficits $x,y$ measured using $M,j$,
$$
 \boxed{\displaystyle \log(p/h)\le(1+O(1/A))(x+y)+O(1).} \tag{1}
$$
Thus when $x+y=O(A)$ the factor $1+x+y$ multiplying $h e^{x+y}$
in the previous estimate may be dropped. The constants are absolute
in (1). The same conclusion holds for independent endpoint laws
using the squared-mass deficits, by the [level set proof](short-clique-density.md#probability-laws-and-information).
Indeed each excess exponent is eventually at most two.
There is also the forced-edge information estimate
$I\ge L-(1+O(1/A))D-O(1)$ for the sum $D$ of normalized marginal
entropy deficits, by the same bucket argument.

## Paying for larger common neighborhoods

Use the [induction across links](short-clique-density.md#induction-across-link-dimensions)
with $H=\lceil A\rceil$, $a=1/H$, $m=j-s$, and replace its allowance by
$$
 \kappa_m=K+\log(j/m)
$$
for a large absolute $K$. Use the same enlarged caps $M'_i$,
$h'=he^{-\kappa_m}$ and deficits $X=x+\kappa_m,Y=y+\kappa_m$
relative to the current link. Keep $x\le y$, so centers are
on the side of larger deficit. The initial estimate at $d=2$
for $m\ge j/H^4$ uses only the half-rank argument there.
Explicitly $r=l=\lfloor m/2\rfloor$ and
$r/(6(T+r)h')\ge e^K/40$. The atom margin
$m\kappa_m/2$ pays for $r\log(100j/r)+\log 2$ at this rank,
so the elementary count still gives its $200r^2$ surplus.

In an update from $d\in[1,2]$, use
$$
 r=\lfloor am\rfloor,\qquad b=(1-6a)/d,\qquad l=\lfloor bm\rfloor .
$$
Shortening the center sample by $5a/d$ allows the use of the
stronger [clique count](clique-supersaturation.md) even though
it requires more vertices. Specifically, under a violation of the
proposed output with coefficient at least one, $p\ge h$,
$\log(p/h)\ge x+y+\kappa_m$ and $\log |V|\ge m(L-x)$.
For $l$ iid centers, the expected size of their common neighborhood
inside $V$ is at least $|V|p^l$. In log scale
$$
 \log(|V|p^l)\ge m[(1-b)L+b\log(p/h)-x]
\ge m\min(1-b,1/2)L\ge6rL.
$$
Indeed $x\le \log(p/h)/2\le L/2$, so
$b\log(p/h)-x\ge \min(0,b-1/2)L$.

Since $r\ge j/(2H^5)$, we have $L\gg\log(j/r)$,
$T\le r^4$ and
$$
 A_r(T)=\log(T/(r^{3/2}\log T))
 \ge A-\log A+\tfrac32\log(j/r)\ge A.
$$
Consequently $(T/r)^{4r}\le |V|p^l/2$ eventually. If the common
neighborhood has size $w$, its ordered $r$-clique count is at least
$$
 (c r A/T)^{\binom r2}\left(w-(T/r)^{4r}\right)_+^r .
$$
This uses the inherited independence bound on large neighborhoods
and zero on the rest. Jensen now bounds the configuration count by
$$
 Z\ge |U|^l (c r A/T)^{\binom r2}(|V|p^l/2)^r .
$$
As $r A/m\ge1/4$, the ratio $(c r A/T)/h'$ is at least
$c e^K/4$. Taking $K$ large enough gives the identical surplus
$200r^2$ in [the lower count](short-clique-density.md#a-surplus-in-the-lower-count)
without the original $\log H$ in $\kappa_m$.

## Checking the new recurrence

For $i<r$, the change $\kappa_{m-i}-\kappa_m$ remains at most $2a$.
Thus the [entropy recurrences](short-clique-density.md#entropy-at-the-smaller-scale)
and the bucket errors $10a$ are unchanged. In particular
$ld\le(1-6a)m$ leaves every unrolled coefficient nonnegative.
The total errors $10ar(l+r)+O(mL)$ remain below the surplus
since $m\ge j/H^4$ and $a=1/H$. Substituting the new $b$ gives
$$
 W'\le u X+vY,\qquad F=(1-a)^d,\quad I=\int_0^a(1-z)^{2d}\,dz,
 \quad u=\frac{d(a-I)}{a(1-6a)}+\frac{F(1-F)}a,\quad v=\frac{1-F}{a}.
$$
For $a\le .01$ the same tangent estimates yield
$$
 v\le d-(d-1)a/2,\qquad
 u-v\le \frac{d^2a}{1-6a}-\frac{(da-a^2)^2}a\le30a^2 .
$$
Use $d_+=1+(1-a/2)(d-1)+30a^2$, which preserves $[1,2]$.
After $\lceil 2H\log H\rceil$ updates $d-1\le61/H$.
The initial minimum dimension $j/H^4$ therefore suffices as before,
and at the root $\kappa_j=K$ proves (1).

The power $3/2$ still enters the supersaturation theorem through
the earlier sparse deletion rate. This argument addresses the
logarithmic cost of using short cliques. It does not assert the
same improvement with auxiliary colors.
