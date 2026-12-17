# Shared deletion centers and growing cliques

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


**Lean verification, 15 December 2026.** Proof flow. Write $m=k-2$, $L=\log t$, and $a_+=\max(a,0)$. For $t\ge\exp(\exp 5000)$ and $m^3L^4\le t$, [ramsey_cubic_saving](../../../off-diagonal/Discard/WideProduct.lean) proves
$$
 R(m+2,t)\le\left\lceil
 \frac{t^{m+1}\exp\!\left(-4(m-100L^2)_+/(5L)\right)}
 {m!\prod_{i=1}^m (L-(1+5/i)\log(iL))}
 \right\rceil.
$$
Thus the product holds uniformly up to $t^\beta$ for every fixed $\beta<1/3$. The prior range was $m^5L^6\le t$. For $m=\lfloor t^\beta\rfloor$ with $0<\beta<1/3$ the additional factor is $\exp(-(4/5+o(1))m/L)$. This comparison applies before rounding. The saving vanishes in the exponent for fixed $m$. The simpler asymptotic with denominator $m!L^m$ still has relative error $o(1)$ in the previously proved range $m=o(L/\log L)$.

## Counting all shared centers

Work in one current graph with $\alpha\le t$. Let $S$ be a set of $s$ vertices. For $v,u\in S$ write $d_v$ for the current degree, $c_{vu}$ for the open codegree (so $c_{vv}=d_v$) and $a_{vu}$ for adjacency. Suppose $c_{vu}\le B$ on edges within $S$. Let $q>0$ and $D\ge\max(sq,\sum_{v\in S}d_v)$. For each center $i$ write $a_i=|N(i)\cap S|$. For every positive integer $j$, [pair_moment](../../../off-diagonal/Discard/PairMoment.lean) gives
$$
 \sum_i a_i^2\le b s D
 \quad\text{if}\quad
 b>0,\qquad t\le (b/8)^j s,\quad t B^j\le (b/8)^j q^j .
$$
The proof only uses the edge cap inside $S$. The Lean interface accepts a cap on the current graph. The [size-biased argument](many-hits.md#hits-and-root-patterns) gives an edge contribution proportional to $t^{1/(2j)}\sqrt{B/q}$. Here it is $8t^{1/j}B/q$.

For any $W\subseteq S$, intersect $W$ with the open neighborhoods of an ordered $j$-tuple of centers, allowing repetitions. For the resulting set $Z$ use $|Z|^2\le t(|Z|+2e(Z))$. Sum this over **all** tuples. An ordered pair $v,u$ occurs exactly $c_{vu}^j$ times and a vertex $v$ occurs $d_v^j$ times. Consequently
$$
 \sum_{v,u\in W}(1-t a_{vu})c_{vu}^j\le t\sum_{v\in W} d_v^j.
$$
To handle unequal degrees set $f_v=\max(q,d_v)^{1-j}$. Integrate this inequality over the sets $W=\{v\in S:f_v\ge y\}$ for $y>0$. The finite lemma **layers** subtracts the smallest weight and recurses. Set $M_{vu}=\max(q,d_v,d_u)$. Since $\min(f_v,f_u)=M_{vu}^{1-j}$, this gives
$$
 \sum_{v,u\in S}\frac{c_{vu}^j}{M_{vu}^{j-1}}
 \le tD+\frac{t s^2 B^j}{q^{j-1}}.
$$
Put $z=b/8$. According as $c_{vu}\le zM_{vu}$ or $c_{vu}>zM_{vu}$,
$$
 z^{j-1}c_{vu}\le z^j M_{vu}+c_{vu}^j/M_{vu}^{j-1}.
$$
Sum, use $\sum M_{vu}\le s^2 q+2s\sum d_v\le3sD$ and bound each of the two previous terms by $z^j sD$. The identity $\sum_i a_i^2=\sum_{v,u\in S}c_{vu}$ now proves the claim with room to spare.

## Where the cube enters

Let $Y=\log U$ for a mean degree ceiling $U$, with edge codegrees at most $UY/t$ and independence at most $t$. Suppose $10L^2\le Y$ and $3\log Y+\log L\le L$. In [WidePlan](../../../off-diagonal/Discard/WidePlan.lean) take $H=Y+1/(10L)$, $h=\log H$, $g=\log(10L+1/(10L))$ and $j=\lceil L\rceil$. The barrier power is of order $H$. During the moving interval the edge cap satisfies $B/q\le\exp(h-L+g/2+106)$, using the lower bound on the current degree target $q$ from the quadratic potential. The smallest second moment budget is $b=\exp(-2h-15)$, so the new edge condition is paid by
$$
 L+20\le j(L-3h-g/2-140).
$$
The $L^2$ terminal allowance pays for $t\le (b/8)^j s$ where the power drift is required, with the increasing budget near the cutoff in [HitWindow](../../../off-diagonal/Discard/HitWindow.lean).

There is a separate cost for triangles. Before the switch the codegree cap alone controls their disappearance. [HitTriangle](../../../off-diagonal/Discard/HitTriangle.lean) sets the triangle discard multiplier to one there. The potential cost per unit time is then $O(\exp(h-L+g/2))$, within the early allowance of order $\exp(-2h)$ since $L\ge3h+g/2+100$. After the switch the original overlap estimate and time-dependent multiplier apply. Together these give
$$
 \alpha\ge \frac nU\left(Y-\frac{Y}{10L}-2L^2\right).
$$

## Spending the row savings

Put $w_i=iL-(i+5)\log(iL)$, $P_0=t$, $P_i=tP_{i-1}/w_i$. Since $1\le w_i\le iL$, the inequality $(x+1)\log(1+1/x)\ge1$ gives by induction
$$
 (i+1)(L-\log((i+1)L))+i\le\log P_i\le(i+1)L.
$$
Write $s_i=4(i-100L^2)_+/(5L)$ and $V_i=P_i e^{-s_i}$. Then $s_i\le i/100$ and
$$
 V_i=t V_{i-1}/D_i,\qquad
 D_i=w_i e^{s_i-s_{i-1}}\le w_i+0.82i.
$$
For $i<100L^2$ the [small-row product](../../../off-diagonal/Discard/HitProduct.lean) applies unchanged. For $i\ge100L^2$ set $Y=\log V_{i-1}$. The lower bound on $\log P_{i-1}$ leaves $0.99(i-1)$ beyond $i(L-\log(iL))$. In particular $Y\ge10L^2$ and $Y\le iL$ gives $3\log Y+\log L\le L$. The elementary inequality $(i-1)\log(i/(i-1))\le1$ gives $D_{i-1}\le Y$. Also $Y/(10L)\le i/10$ and $2L^2\le i/50$, so $D_i\le Y-Y/(10L)-2L^2$.

For a $K_{i+2}$-free graph with $\alpha<t$, the induction hypotheses in vertex and edge links give mean degree at most $V_{i-1}$ and edge codegrees at most $V_{i-2}=V_{i-1}D_{i-1}/t$. The independence estimate therefore gives $n<V_i$. This proves the stated ceiling.

## Remaining limitation

The subsequent [first-crossing argument](first-crossing-information.md) gives a draft improvement of order $\sqrt L$ in the maximum clique parameter and isolates a sufficient condition for every polynomial exponent below $1/2$. The [Lean proof for higher cliques](clique-crossing.md) reaches all these exponents unconditionally by controlling the fraction of common pages hit.

Even with arbitrarily many centers, the present sufficient condition needs $B/q\lesssim H^{-2}$ on the long early interval. The initial scale is $H/t$. This explains the cubic restriction of this proof. It does not establish a barrier for the Ramsey numbers. A route beyond it would need a cheaper way of controlling exceptional edges or the joint fluctuations of order and codegrees.
