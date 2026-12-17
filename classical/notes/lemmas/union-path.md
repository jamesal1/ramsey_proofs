# Counting the two parts of an independent witness

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft, 14 December 2026. Here is a sharp split-dependent
version of the union bound for two samples.
Sharpness is conditional on existence of the parabolic profile and
allows smaller graph order. No Ramsey improvement is assumed.

## Statement

Let $G$ be triangle-free, $a=\alpha(G)\to\infty$, $M=a\log a$.
Consider four independent sets in the order $A,X,Y,B$.
Consecutive sets must be disjoint with independent union. Impose
no restrictions on other pairs. Thus $A\cup X$ and $Y\cup B$ are
the two samples, and $X\cup Y$ is the marked witness. Suppose their
four individual sizes divided by $a$ converge to
$$
(r,x,y,b)=(t-x,x,y,t-y),\qquad
0<t<x+y=s\le\min(2t,1),\quad 0<y\le x\le t.
$$
The opposite ordering follows by reversal. Put
$P=\sqrt{x^2+b^2}$ and $Q=\sqrt{y^2+r^2}$.
Then the number $C$ of these marked pairs satisfies
$$
\boxed{\frac{\log C}{M}\le 2t-\frac12
\min_{x\le p\le1-y}\left(\frac{P^2}{p}+\frac{Q^2}{1-p}\right)+o(1).} \tag{1}
$$
The minimizing $p$ is $\min(P/(P+Q),1-y)$. Indeed
$b/x=1-(s-t)/x\ge1-(s-t)/y=r/y$, so $P/(P+Q)\ge x/s\ge x$.
The unconstrained minimum is $(P+Q)^2$. By the triangle inequality
$P+Q\ge\sqrt{s^2+(2t-s)^2}$ with equality precisely at $x=y$.
Thus the deficit from $2h(t)=2t-t^2$ is at least $(s-t)^2$,
strictly larger at every unbalanced split. Forgetting the marks
changes counts by at most $2^{2k}$ for two $k$-sets.

## Two consequences of convexity

Use $Z_H(v)=\sum_j i_j(H)a^{(v-1)j}$,
$F_H(v)=\log Z_H(v)/M$ as in the endpoint argument.
In the limit $F_H(\sqrt{\cdot})$ is convex on $[0,1]$ and zero at
zero. Its slopes are at most $\lim\alpha(H)/(2a)$ when this limit
exists. Indeed the secant ending at 1 from $w<1$ is at most
$(\alpha(H)/a)/(1+\sqrt w)$ by differentiating $F_H$ in its
original parameter. Use convexity and take $w\uparrow1$.
Consequently for fixed $0\le v\le v'\le1$,
$$
F_H(v')-F_H(v)\le\frac{\alpha(H)}{2a}(v'^2-v^2)+o(1). \tag{2}
$$
The error is uniform in induced $H$ by subsequences. In particular
$F_G(v)\le v^2/2+o(1)$.

For three consecutive parts with middle parameter $d>0$ and
outer parameters $f,g\ge0$ with $f^2+g^2=d^2\le1$, the total
weighted count has log rate at most $d^2/2$. Here a set of size
$j$ with parameter $v$ has weight $a^{(v-1)j}$. Conditional on
the middle set $D$, the two outer partition functions on
$H_D=G-N[D]$ have product at most $Z_{H_D}(d)\exp(o(M))$
by the chord from 0 to $d^2$. Summing over $D$ gives at most
$2^a Z_G(d)\exp(o(M))$ by coloring an independent set.
The same counting by colors bounds a single consecutive pair
with both parameters $d$.

## Four parts

Let the parameters on $A,X,Y,B$ be $f,c,d,g\in[0,1]$ with
$0\le f\le c$, $0\le g\le d$, and
$$
c^2+g^2=d^2+f^2. \tag{3}
$$
We claim that the full weighted count has log rate at most
$(c^2+g^2)/2$. By reversal take $c\ge d$. When $d=0$,
$g=0,f=c$, and ignoring the last two parts' constraints proves
the claim since $F_G(0)=o(1)$.

For $d>0$ put $\theta=g^2/d^2$. Hold $X,Y$ fixed. The outside
factors are $Z_{H_X}(f)Z_{H_Y}(g)$. In squared parameters
$$
(f^2,g^2)=(1-\theta)(c^2-d^2,0)+\theta(c^2,d^2).
$$
Apply convexity to both factors and Hölder over the middle pairs,
keeping their weights unchanged. At the first endpoint $B$ costs
$\exp(o(M))$, and the three-part bound gives rate $c^2/2$.
At the second endpoint drop the middle compatibility condition
and count two independent pairs for rate $(c^2+d^2)/2$.
Interpolation gives $(c^2+\theta d^2)/2$, as claimed.

## Extracting coefficients and handling the cap

Take the minimizing $p$ in (1) and set
$$
c=x/p,\qquad g=b/p,\qquad d=y/(1-p),\qquad f=r/(1-p).
$$
All four are in $[0,1]$ since $b\le x$, $r\le y$.
Also $f\le c$ and $g\le d$. For the former,
$rP\le xQ$ follows by $rb\le xy$ and $p\le P/(P+Q)$.
For the latter $bQ\le yP$ gives the result at the unconstrained
optimum, and at the constrained endpoint $d=1$ it is immediate.

Write $U=c^2+g^2=P^2/p^2$, $V=d^2+f^2=Q^2/(1-p)^2$.
At the unconstrained optimum $U=V$, so (3) bounds the rate by
$[pU+(1-p)V]/2$. If the cap binds then $p=1-y$, $d=1$ and
$U>V$. Retain the prescribed size of $Y$ and decrease $g$ to
$g_0=\sqrt{V-c^2}\in[0,g]$. Now (3) holds. To restore $g$,
use (2) in $H_Y$ with $\alpha(H_Y)\le a-|Y|$. This adds at most
$p(g^2-g_0^2)/2+o(1)=p(U-V)/2+o(1)$, giving the same bound.
Here the outer set $B$ is summed at all sizes before using (2).

The specified four sizes contribute weight with log rate
$fr+cx+dy+gb-2t=pU+(1-p)V-2t$. Subtracting this gives (1).

## Sharpness and scope

Suppose a sequence with the full interior profile exists. Take
disjoint copies in two groups of independence fractions $p,1-p$.
Choose $X,B$ independently within the first group and $Y,A$
independently within the second. All three required compatibilities
hold. With $h(u)=u-u^2/2$, the count rate is
$$
p[h(x/p)+h(b/p)]+(1-p)[h(y/(1-p))+h(r/(1-p))]
=2t-\tfrac12(P^2/p+Q^2/(1-p)).
$$
For rational proportions and interior ranks use a fixed number of
identical copies and split each requested size evenly within its
group, up to rounding. For general proportions approximate by
rationals, shrinking all four target sizes by a common factor
slightly below one first. Then take a diagonal sequence with the
factor tending to one. This avoids any assumption about counts
at maximum rank. Zero ranks use the empty set. This demonstrates
sharpness for limiting sizes, subject to the profile hypothesis.
The disjoint examples fail the near-extremal order condition.

At $t=0.5,s=0.64$ the equal split costs $0.0196$ in units of
$M$, the split $(0.4,0.24)$ costs about $0.022$, and using
one entire sample costs about $0.035856$. These are upper bounds
on counts expressed as deficits. A lower probability bound at
near-extremal order is the missing step.
