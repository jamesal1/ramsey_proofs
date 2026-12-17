# A density characterization of the full completion exponent

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft. Use $L=\log a$, and measure log counts in
units $aL$. Write $p(U)=2e(H[U])/|U|^2$ for nonempty vertex
sets. The only inputs beyond the encoding below are the
[coefficient estimates (4), (7) and degree bound (8)](independent-counts.md).
The [tilted argument](tilted-counts.md) already extracts
induced graphs at multiple scales at equality. Here a short
initial segment of the encoding quantifies the loss away
from equality, at the original residual scale.

## Equivalence

Let $H$ be triangle-free, $\alpha(H)\le (b+o(1))a$,
$|H|\le a^{1+b+o(1)}$, $0<b\le 1$, and $m/a\to x\in(0,b)$.
The following are equivalent along any sequence.

1. $\log i_m(H)/(aL)=bx-x^2/2+o(1)$.
2. There exists $U\subseteq V(H)$ with $|U|=a^{1+b+o(1)}$
   and $p(U)\le (1+o(1))L/a$.

The second condition forces the first at every interior $x$.
The density in the second condition necessarily satisfies
$p(U)\ge(1-o(1))L/a$ by (8). At $b=3/4,x=1/4$ the
rate is $5/32$. In the simultaneous packing example
all sets this large have density $(2+o(1))L/a$, even allowing
the $O(a)$ extra planted vertices for the lower bound.

For sufficiency apply (4) on $U$. We have
$|U|(1-p(U))^{m-1}\ge a^{1+b-x-o(1)}\gg a$ and the correction
in (4) is negligible since $B_{m-1}\le m-1$. Taking logs
gives the lower rate $bx-x^2/2$. Estimate (7) on $H$
gives the reverse bound.

## Quantitative necessity

Suppose $0<r<x$, $\kappa>0$, $\tau=(1+\kappa)r<b$, and
every $U\subseteq V(H)$ of size at least $a^{1+b-\tau}$
has $p(U)\ge(1+\kappa-o(1))L/a$. Then
$$
 \frac{\log i_m(H)}{aL}\le bx-x^2/2-\Gamma+o(1),\qquad
 \boxed{\Gamma=\kappa\left[\frac{r^2}2+
 r\left((x-r)-\frac{(x-r)^2}{2(b-r)}\right)\right].} \tag{1}
$$

Take a fixed deterministic tie order on the vertices. Given
a target independent set, inspect a maximum-degree vertex of
the remaining graph. Reject and remove it if outside the
target. Otherwise accept it and remove its closed neighborhood.
Stop after $\lfloor ra\rfloor$ acceptances. The rejection counts
before successive acceptances determine all these operations.

Each acceptance while above the order cutoff multiplies
order by at most $1-(1+\kappa-o(1))L/a$. Below it order
never increases. Consequently after $i$ acceptances, for
$0\le i\le ra$, order is at most
$a^{1+b-(1+\kappa)i/a+o(1)}$ uniformly. For a block of $l$
acceptances starting with order at most $N$, the $l$ rejection
counts sum to at most $N$. There are at most $\binom{N+l}l$
possibilities. Split the first $\lfloor ra\rfloor$ acceptances
into a fixed number of nearly equal blocks. Taking logs and
then increasing the number of blocks gives rate at most
$$
 \int_0^r (b-(1+\kappa)s)\,ds=br-(1+\kappa)r^2/2 .
$$
The final order is at most $a^{1+b-\tau+o(1)}$ and the
independence cap falls to $(b-r+o(1))a$, since every remaining
point misses all the accepted vertices. By (7) the remaining
rate is at most
$$
 (b-\tau)\left((x-r)-\frac{(x-r)^2}{2(b-r)}\right)+o(1).
$$
Adding gives (1). If the full rate holds, every fixed
sufficiently small $r,\kappa>0$ must eventually admit a set
violating the density floor $1+\kappa$. Taking both constants
to zero slowly gives condition 2.

## A stronger packing bound

Fix $b=3/4$, $x=1/4$. Suppose for some $0<\delta,\zeta<3/4$
there exists $W$ such that
$$
 |W|\le a^{1+b-\delta+o(1)},\qquad
 \alpha(H-W)\le (b-\zeta+o(1))a.
$$
Take $r=\min(\delta,\zeta)/6$ and $\kappa=\zeta/(2b)$, so
$r\le x/2$ and $\tau\le\min(\delta,\zeta)/4$. For every
$U$ in the density test, $|U\setminus W|\sim|U|$ uniformly.
By (8) on $U\setminus W$,
$$
 p(U)\ge\left(\frac{b-\tau}{b-\zeta}-o(1)\right)L/a
 \ge (1+\kappa-o(1))L/a .
$$
Since $(x-r)-(x-r)^2/(2(b-r))\ge(x-r)/2\ge x/4$,
(1) gives
$$
 \boxed{\log i_m(H)/(aL)\le
 5/32-\zeta\min(\delta,\zeta)/144+o(1).} \tag{2}
$$
This improves the previous deletion loss
$13\delta\zeta^2/2160$ throughout this range. It uses the independence
loss on deletion. The weighted argument also applies to families
biased toward a pool without such an independence loss.

## Adaptive use and the remaining question

For $a=\alpha(G)$, let $P$ be an independent quarter-set,
$H=G-N[P]$, $m=\lfloor a/2\rfloor-|P|$, and impose the
order ceiling $a^{7/4+o(1)}$ with uniform error. If a half-set
$S$ containing $P$ fails to admit $\lfloor a^{3/4-\delta}\rfloor$
extensions of $P$ to size $\lceil(1-\zeta)a\rceil$ disjoint
outside $P$ and avoiding $S\setminus P$, greedily pack until
failure. The used vertices outside $P$ together with
$S\setminus P$ give $W$ in (2). Existence of this $W$ bounds
all completions of $P$.

For either the density hypothesis in (1) or the packing
failure in (2), let $\gamma$ denote the corresponding loss.
Summing over at most $\exp((7/32+o(1))aL)$ prefixes bounds
the number of half-sets with even one such prefix by
$\exp((3/8-\gamma+o(1))aL)$. Thus a fraction at least
$\exp(-(\xi+o(1))aL)$ with $\xi<\gamma$ throughout the
candidate range would give Ramsey coefficient at most
$\max(1/2,1/(1+8(\gamma-\xi)))$ by the coefficient lower bound.

In particular, if the parabolic profile holds then with high
probability **every** qualifying prefix of a uniform half-set
contains a residual subset as in condition 2, with uniform
errors chosen slowly. Conversely one such subset already
suffices for the full count at that prefix. A high average
density of the whole residual alone does not establish (1).
The open step is to force the density floor on **all** large
induced subsets in the residual of an adaptive prefix often
enough. The simultaneous packing example meets that floor
around one planted set, outside the required Ramsey range.
