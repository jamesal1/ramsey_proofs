# Predicting the size of a partially revealed independent set

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

17 December 2026 · Mathematical draft, outside Lean · Factorial gap, direction 1 · Activity response

**Status.** The strict gain at four is open. On a bounded activity interval
the entire proposed signal vanishes under a macroscopic edge lower bound
and the local degree ceilings, even with arbitrary nonlinear predictors.
There is a common-host example with the right page counts satisfying that bound. It violates the
independence cap. Below I give an exact test using one reveal at a time
and a different test at polynomially larger activities. In the latter a
positive signal at equality must be accompanied by a lower tail of
residual degrees and by many surviving books on the same host.
[Combining all degree cutoffs](#combining-all-thresholds-improves-the-test)
gives an unconditional bound on the response at this scale.

## Proof flow

1. Mark selected vertices and reveal them continuously. Keep the
   size information and the information in the identity of each vertex
   separate. Use simultaneous hits on surviving books for the second.
2. Check what follows already from edge density. This eliminates a
   proof of the bounded-interval test using only the intersection
   scales and macroscopic uniformity.
3. At four let the activity grow. Pay for an independent set in the
   remaining graph with the [static book potential](static-books.md).
   This tests a much smaller residual and gives a bound in terms of its
   actual book count.
4. Mark surviving triangles, allowing all their neighborhoods to interact
   in the fixed graph. Control the interactions by multiple random hits.
   Apply the book bound again after cutting off low degrees. This gives a
   tradeoff involving an observable tail, quantified below.

## One reveal at a time

For now take any finite graph, $w,\lambda,r>0$ and the hard-core law
at activity $\lambda$. Use the notation
$$
 K=|I|,\quad \mu=\mathbb E K,\quad U=V\setminus N[I],\quad X=|U|,\quad
 F=\frac{wK+\lambda X}{1+w}-\mu,\quad E_t(w)=\mathbb E F^2/r.
$$
Adding a vertex gives $\mathbb E K=\lambda\mathbb E X$.
Give each selected vertex an independent exponential clock of rate
one. At time $s$ put $\theta=e^{-s}$ and let $J$ consist of the vertices
whose clocks have rung. Given this history the hidden set has the
hard-core law on $B=V\setminus N[J]$ at activity $b=\theta\lambda$.
Write $m$ for its mean size, $p_x$ for the inclusion probability of
$x\in B$, and
$$
 D_x=\frac{d\log p_x}{d\log b}
     =1+m(G[B]-N[x],b)-m .
$$
Here the derivative holds the graph and the visible set fixed. The
equality follows by conditioning on including $x$.

The posterior mean of $K$ is $M=|J|+m$. Since
$\theta\lambda\mathbb E[X\mid J]=m$, the posterior mean of $F$ is
$$
 H_s=\frac{w|J|+(w+\theta^{-1})m}{1+w}-\mu.
$$
This verifies the centering in the half-reveal test.
In particular subtracting $\mathbb E[T\mid |J|]$ from any statistic
removes its covariance with the visible count exactly. For a reveal
at a fixed $\theta$, removing a marked selected vertex gives
$$
 \mathbb E[K g(J)]=\lambda\mathbb E\sum_{x\in U}
   \big(\theta g(J)+(1-\theta)g(J\cup\{x\})\big).
$$
This includes both possibilities for the mark's clock.

There is an exact identity
$$
 \boxed{ E_t(w)=\frac1r\int_0^1
 \left(\frac{w+\theta^{-1}}{1+w}\right)^2
 \mathbb E\sum_{x\in B}p_x
 \left(D_x-\frac1{1+\theta w}\right)^2\frac{d\theta}{\theta}. } \tag{1}
$$
Indeed a reveal of $x$ has conditional rate $p_x$ and changes $M$ by
$D_x$. Its jump in $H_s$ is the prefactor before squaring in (1)
times the deviation in parentheses. The conditional expectation
$H_s$ is a martingale, starts at zero and tends to $F$ in mean square.
On each finite time interval it has smooth drift between finitely many
jumps. Thus the derivative of its second moment is the expected sum of
rates times squared jumps. Equivalently expand the square over a short
time interval, use zero conditional mean increment and let the interval
shrink. Integrating and taking the limit proves (1). Stopping at
$\theta=1/2$ instead gives exactly $\mathbb E H_{\log 2}^2/r$.

When $m>0$, take $Q(x)=p_x/m$. The inner sum is the sum of
$m\operatorname{Var}_Q D_x$ and
$m(\mathbb E_QD_x-1/(1+\theta w))^2$. The first is the signal in the
identity at this reveal. One may project it onto any functions $g_x$
of the candidate vertex given the current graph. For example let
$g_x$ count the marked books of $G[B]$ meeting $N[x]$, with each
affected book counted once even when both pages are hit. Then
$$
 m\operatorname{Var}_Q D_x\ \ge m\frac{(\partial_{\log b}\mathbb E_Q g_x)^2}
          {\operatorname{Var}_Q g_x}. \tag{2}
$$
Freeze $g$ in the derivative. This is Cauchy since the score of $Q$ is
$D_x-\mathbb E_Q D_x$. The numerator can be evaluated by marking another
member in the hidden sample. The denominator uses the intersections of
the hit sets of **two** books at the same $x$. Both sides are taken as
zero for an empty graph, and the ratio is zero for a constant test.
Linear combinations of the analogous order, edge and triangle losses
are allowed. This sequential projection avoids a conditional regression
on $|J|$. It need not agree with the projection onto four statistics at
one fixed reveal time.

## A common-host obstruction at bounded activities

Let $D\to\infty$, $\Delta(G)\le D$, $r=n/D$ and suppose the maximum
edge codegree $P=o(D)$. Set $z=w e^w$, $\lambda=z/D$, $a=\mu/r$,
$Y=2e(U)$. Suppose uniformly over all subsets $S$ that
$$
 2e(S)\ge D|S|^2/n-o(nD). \tag{3}
$$
It suffices to assume this on sets of every fixed positive relative
order, since the omitted term on smaller sets is quadratically small.
For any fixed $0<u<v$,
$$
 a=w+o(1)\quad(u\le w\le v),\qquad
 \int_u^v E_t(w)\frac{1+w}{w^2}\,dw=o(1). \tag{4}
$$
No independence cap, clique exclusion or assumption on different
samples is used.

Here are the finite estimates, also useful for growing $w$. Put
$\xi=\lambda(1+P)$. Exposing the contacts of an absent vertex as in
neighborhood exposure
gives
$$
 \log\frac{z(1-a/D)}a\le \frac{(1+\xi)a}{1-a/D},
 \qquad
 \lambda^2\mathbb E Y\le
 (1+\xi)\mu\log\frac{z(1-a/D)}a . \tag{5}
$$
For the first, the conditional mean on a remaining link of order $h$
is at least $\lambda h/(1+\xi)$ and the empty probability at least
$e^{-\lambda h}$. Use Jensen and the upper bound $D\mu/(n-\mu)$ on
the mean contacts at an absent vertex. For the second, integrate
the same link mean lower bound from zero to $\lambda$ against
$d\log\lambda$ to bound its log partition function below by
$\lambda h/(1+\xi)$. Removing all contacts at a marked absent vertex
gives $n-\mu=\mathbb E\sum_{x\in U}Z(G[N(x)\cap U],\lambda)$.
Apply Jensen to the marked sum.

At bounded $w$, the first inequality gives $a\ge w-o(1)$ since
$a\le z$. By (3) and Jensen,
$\lambda^2\mathbb E Y\ge r a^2-o(r)$. The second inequality gives
$a\le\log(z/a)+o(1)$ and hence the reverse bound. For the integral,
adding one and two vertices gives exactly
$$
 \frac{d(a/w)}{dw}=\frac{1+w}{w^2}E_t(w)+
 \frac{a(w-\lambda)-\lambda^2\mathbb E Y/r}{w^2(1+w)}. \tag{6}
$$
Indeed the centered variable $K-\lambda X$ has covariance $\mu$
with $K$ and variance $(1+\lambda)\mu+\lambda^2\mathbb E Y$.
Expand $F^2$ and use $d\mu/d\log z=\operatorname{Var}K$.
The last term of (6) is at least $-o(1)$ by (5). This proves (4).

Consequently the proposed integral on $[3/2,2]$ vanishes under (3),
even allowing **every** function of $J$ centered at fixed visible size.
This follows from the posterior projection or (1). In particular the
[ordered flag and word construction](flag-link-cuts.md#a-construction-matching-the-three-intersection-scales)
has all the stated pair, edge and edge–vertex scales, $K_4$ avoidance,
the degree and page ceilings and (3). Fix one graph at each order.
All residual statistics now come from the same graph and still give
zero limiting signal. The construction has $\alpha/t\to\infty$.
It refutes the weakened implication using just these host properties.
The criterion for Ramsey equality remains open. A positive
bounded-interval signal would already imply a macroscopic edge deficit.
The [uniform-cut argument](shore-imbalance.md#uniform-cuts-force-a-vanishing-integral)
gives a related conclusion under two-sided mixing without a page cap.

## A polynomial activity range at four

Now assume $K_4$-freeness, $\alpha<t$, $L=\log t$, $D\sim t^2/L$
a deterministic degree ceiling, $H=\log D$, $C_t=rH/t\to C>0$.
An edge has at most $t$ common neighbors. Fix $u>0$ and $0<\epsilon<1$.
For $u\le w\le(1-\epsilon)L$ put
$$
 d=D e^{-w}=w/\lambda,\qquad
 A(w)=a/w=\mathbb E X/(rd),\qquad
 R(w)=\int_u^w E_t(v)\frac{1+v}{v^2}\,dv .
$$
Let $B(U)$ count books with an unordered spine and two ordered
distinct pages in $G[U]$. Define
$$
 \beta(w)=\frac{\mathbb E B(U)}{d^2\mathbb E X}.
$$
Then uniformly in the displayed range,
$$
 \boxed{
 1+R(w)-o(1)\le A(w)\le
 \frac{H/C_t}{H-\log(1+\beta(w))-4\log L-o(1)} .
 } \tag{7}
$$
The denominator is positive. In particular
$\log(1+\beta)\le w+O(\log L)$. If $C=1$, the response vanishes in
integral all the way to any $w=o(L)$ above $u$. At $w=cL$ with
$0<c<1$ it satisfies
$$
 R(w)\le \frac{c}{2-c}+o(1),\qquad
 \frac{\log(1+\beta)}L\ge \frac{2R(w)}{1+R(w)}-o(1). \tag{8}
$$
Thus a stronger result than mere positivity at such an endpoint is
needed unless one also controls surviving books.

### Proof of (7)

Here $\xi=O(L^2 t^{-\epsilon})$, $a/D\le\lambda$, and the first bound
of (5) gives $a\ge(1-O(\xi))w$. Indeed when $a\le w$ its left side
is at least $w-O(\lambda)$ and its right side at most
$(1+O(\xi))a$. Thus the last term of (6) is at least
$-O(\xi)A(w)/(1+w)$, using (5) again and $w\ge u$.
Since $A\le t/(rw)=O(L/w)$, its integrated negative part is $o(1)$.
This proves the lower bound in (7). Also
$$
 \mathbb E Y\le(1+O(\xi))d\,\mathbb E X,\qquad
 \beta\le (1+O(\xi))t^2/(2d)
$$
by the spine cap. This proves the stated upper estimate on
$\log(1+\beta)$.

For use on any induced $W\subseteq U$, write $Y_W=2e(W)$.
The [static book bound (2)](static-books.md#the-potential) with its
cubic book price gives, for $s\ge1/2$ and
$p=16\sqrt s\,e^{s-1/2}/d\le1$,
$$
 \alpha(G[W])\ge
 s\left(\frac{2|W|}d-\frac{Y_W}{d^2}\right)
 -\frac{4s^2tY_W}{d^3}-\frac{64p s^3 B(W)}{d^3}. \tag{9}
$$
To see this, sample vertices with probability $p$ and substitute
$x=\sqrt s/(pd)$, $x\sqrt s=s/(pd)$ in that potential. The sum of
edge codegrees before sampling is at most $tY_W/2$. This use of a
fixed tangent needs no degree cutoff on $W$.

Take $W=U$ and $s=\log d-\log(1+\beta)-4\log L$. Then
$s\ge(2\epsilon-o(1))L$ and $p=O(L^{-7/2}/(1+\beta))$.
After dividing expected costs by $\mathbb E X/d$ the two last errors
are $O(s^2t/d)+O(p s^3\beta)=o(1)$. Also $s\xi=o(1)$.
Use $K+\alpha(G[U])<t$ and $\mu=w\mathbb E X/d$ to obtain
$t\ge(w+s-o(1))\mathbb E X/d$, proving (7). This argument uses the
static potential only in its stated range. In particular it does not
apply a bounded-activity residual theorem at a polynomially reduced
degree.

## Why high-degree vertices cannot carry too many surviving books

Fix $0<c<1$, take $w=cL$ and $0\le\eta<1$. Set
$$
 W_\eta=\{x\in U:d_U(x)\ge(1-\eta)d\},\qquad
 h_\eta=1-\frac{\mathbb E|W_\eta|}{\mathbb E X}.
$$
Then
$$
 \boxed{\quad
 \mathbb E B(W_\eta)\le
 (1+o(1))\frac{nDt^2}{2}\exp(-3(1-\eta)w).
 \quad} \tag{10}
$$
This counts books in the actual residual, with no independence
assumed between contacts in different neighborhoods.

**Multiple hits.** In any graph with $\alpha<t$ and edge codegrees at
most $t$, every set $S$ of order $l\ge t^{1+\gamma}$ for fixed
$\gamma>0$ has $2e(S)/l^2\le t^{-\delta}$ for some $\delta(\gamma)>0$
and all large $t$. Indeed intersect $S$ with the open neighborhoods
of $j$ independent uniform vertices of $S$, obtaining $Z$. Jensen
gives $\mathbb E|Z|\ge l(2e(S)/l^2)^j$. Each edge survives with
probability at most $(t/l)^j$. The random-order bound gives
$|Z|^2\le t(|Z|+2e(Z))$. Therefore
$$
 (2e(S)/l^2)^j\le\frac{\mathbb E|Z|}l
 \le t/l+\sqrt t(t/l)^{j/2}.
$$
Choose an integer $j>1/\gamma$. This is the many-hit argument in the
special case of an edge cap. Here it gives a uniform estimate even
for sets chosen after seeing the entire sample.

**Mark a triangle.** Fix any triangle $xyz$. On $x,y,z\in W_\eta$,
the set $U$ misses all selected vertices and their neighbors. Choose
$\lfloor(1-\eta)d\rfloor$ vertices from each of the three available
neighborhoods. Their union $S$ has at least $3(1-\eta)d-O(t+1)$
vertices by the edge cap. Since $d=t^{2-c+o(1)}$, the multiple-hit
bound gives $\lambda^2e(S)=o(1)$. Also $\lambda^2|S|=o(1)$ and
$\lambda t=o(1)$. Sampling independently at probability
$\lambda/(1+\lambda)$ shows that
$$
 Z(G[S],\lambda)\ge(1+\lambda)^{|S|}(1-\lambda^2e(S))
 \ge (1-o(1))e^{3(1-\eta)w}.
$$
Add any independent subset of $S$ to the original sample. These
replacements from distinct samples of the event are disjoint, since
removing the union of the three full neighborhoods recovers the
original sample. Its probability is consequently at most
$(1+o(1))e^{-3(1-\eta)w}$ for each fixed triangle. Every surviving
triangle with a marked edge extends to at most $t$ ordered books
with the triangle's third vertex as first page. There are at most
$nDt/2$ triangles with a marked edge in the input. This proves (10).

## A necessary lower tail and a sufficient test

For $3c\eta<2-c$, (9) and (10) give
$$
 \boxed{\quad
 \frac{2}{C}\ \ge (1+R(cL))\big[c+(2-c-3c\eta)(1-h_\eta)\big]-o(1).
 \quad} \tag{11}
$$
In particular at $C=1$, writing $R=R(cL)$,
$$
 h_\eta\ge
 \frac{2R/(1+R)-3c\eta}{2-c-3c\eta}-o(1). \tag{12}
$$
A lower bound on $R$ from (1)–(2) or the fixed-reveal covariance
test can be substituted in both formulas.

For the proof, the same partition-function estimate as in (5) yields
$$
 \mathbb E\sum_{v\in U}\exp\left(\frac{\lambda d_U(v)}{1+\xi}\right)
 \le n .
$$
Since $\mathbb E X=A(w)n e^{-w}$ and $A(w)\ge1-o(1)$, the mean
positive part of $d_U(v)/d-1$ under the marked available law is $o(1)$.
Indeed the tail above $1+y$ is at most
$\min(1, A(w)^{-1}e^{w-(1+y)w/(1+\xi)})$ and integrates to
$O(\xi+1/w)$. Thus
$$
 \mathbb E Y_{W_\eta}\le d(\mathbb E |W_\eta|+o(\mathbb E X)).
$$
By (10),
$\mathbb E B(W_\eta)/(d^2\mathbb E X)=O(L e^{3\eta w})$.
Take $s=\log d-3\eta w-6\log L$ in (9). The hypothesis on $\eta$
makes $s$ positive of order $L$ and both errors are $o(\mathbb E X/d)$.
Consequently
$$
 t\ge\mu+\mathbb E\alpha(G[W_\eta])
 \ge \frac{\mathbb E X}{d}
 [w+s(1-h_\eta)-o(L)] .
$$
Here $A(w)$ stays bounded by (7). Division by $rL$ and the lower
bound on $A(w)$ give (11) and then (12).

**A concrete target.** At $c=1/2$ a response integral of at least
$1/20$ forces at least $19/609-o(1)$ of the marked available vertices
to have degree below $29d/30$ at equality. This uses $\eta=1/30$,
giving $(2/21-1/20)/(3/2-1/20)=19/609$. If instead the proportion is
at most $1/50$ on such a sequence, (11) gives
$C\le 2/[(21/20)(1/2+(29/20)(49/50))]<0.992$.
These thresholds illustrate the tradeoff. A proof would need to
force a sufficiently large response or a joint violation of (11).
At bounded activity, any
argument proving positivity must use information strong enough to
exclude (3) in a hypothetical equality graph. The flag example shows
why the shared graph and the three intersection scales alone cannot do
this. At polynomial activities, an excess of surviving books can pay
for a positive response, but (10)–(12) require low residual degrees
as well. The analysis does not yet exclude that joint behavior.

## Combining all thresholds improves the test

There is a stricter unconditional response bound than (8). Put
$$
 Q(c)=\frac{2/3}{2-2c}+
 \int_0^{1/3}\frac{dy}{2-c-3cy}
 =\frac1{3(1-c)}+\frac1{3c}\log\frac{2-c}{2-2c}.
$$
Then
$$
 \boxed{\quad C(1+R(cL))\left(c+\frac1{Q(c)}\right)
 \le 2+o(1). \quad} \tag{13}
$$
Indeed $Q(c)<1/(2-2c)$, since the denominator $2-c-3cy$
is strictly larger than $2-2c$ on $[0,1/3)$. At $c=1/2$ the
integral gives $Q(1/2)=2(1+\log(3/2))/3$. At equality the response
there is bounded above by
$2/(1/2+3/(2+2\log(3/2)))-1+o(1)<0.277$ for large $t$.
One can thus use $0.277$ in place of $1/3$ as a sufficient
threshold at half the logarithmic scale.

To prove (13), write $\mathbb E_*$ for expectation under the law
marking each $v\in U$ with the configuration's probability divided
by $\mathbb E X$. Put
$$
 Z_v=\min\{1/3,(1-d_U(v)/d)_+\},\qquad
 q_v=\frac1{1-Z_v},\qquad
 \nu(S)=\mathbb E_*[q_v{\bf1}_{Z_v\in S}].
$$
The finite measure $\nu$ is on $[0,1/3]$. For $0\le y<1/3$
use $W=W_y$ and the choice of $s$ from (11). At $y=1/3$
use $W=U$, the bound on $B(U)$ from (7) and
$s=\log d-w-6\log L$. In each case $W=\{v\in U:Z_v\le y\}$.

Modify the sampling proof of (9) by taking each vertex in $W$ with
probability $p q_v$ independently, conditional on $U$. This is
permitted since $q_v\le3/2$ and $p=o(1)$. The triangle and book
costs increase by factors at most $(3/2)^3$ and $(3/2)^4$ respectively.
The first two terms together become
$$
 \frac{s}{d}\left(2\sum_{v\in W}q_v-
       \frac2d\sum_{ij\in E(W)}q_iq_j\right)
 \ge\frac{s}{d}\sum_{v\in W}
       \left(2q_v-\frac{d_U(v)}d q_v^2\right).
$$
This uses $2q_iq_j\le q_i^2+q_j^2$. Each summand on the right is
at least $q_v-(d_U(v)/d-1)_+$ by construction, including the
truncation at $1/3$. The positive-part error has mean $o(1)$ under
the marked law. Thus the same argument as in (11) gives
$$
 \nu([0,y])\le
 \frac{2/(C A(cL))-c}{2-c-3cy}+o(1).
$$
All errors are uniform in $y$. In (10) for this use the marked
neighborhood sizes are at least $2d/3-O(1)$. Integrate and use
$$
 1=\int(1-y)\,d\nu(y)
 =\tfrac23\nu([0,1/3])+\int_0^{1/3}\nu([0,y])\,dy.
$$
Rearranging gives (13), in fact with $A(cL)$ replacing $1+R(cL)$.

The surviving case allows both a distribution of low degrees and
a response below this stricter bound. The unresolved issue is a
lower bound on the response from incidences of the actual books, or
a further restriction on that degree distribution which pays for the
excess in (11).

## Using both pages of each book

A stronger test is possible if pages rarely have very similar sets of
available neighbors. Everything in this section uses the actual common
neighbors in $G[U]$. For fixed $c\in(0,1)$, $\rho>0$ and
$0<b<1-c$, after observing $U$ suppose we can discard vertices to
obtain $V'\subseteq U$ such that
$$
 \mathbb E|U\setminus V'|=o(\mathbb E X),\quad
 \max_{x\in V'}
 \#\{y\in V'\setminus\{x\}: |N_U(x)\cap N_U(y)|>\rho d\}
 \le t^b. \tag{14}
$$
Assume this holds for each fixed $\rho>0$, allowing different
$b$ and choices of $V'$. Then (13) holds with
$$
 Q_{\rm pair}(c)=\frac{1/2}{2-2c}+\frac{1/4}{2-c}
              +\frac1{4c}\log\frac{2-c}{2-2c}.
 \tag{15}
$$
For example at $c=1/2$ this would force $R(cL)<0.213$ at equality.
This is conditional. A direct test can also keep the exact cost of
the discarded vertices.

Indeed consider the books on $W_y\cap V'$ for $0\le y\le 1/2$.
For the two pages with overlap at most $\rho d$, mark the entire book.
Choose $\lfloor(1-y)d\rfloor$ available neighbors of each of its four
vertices. Of the six pairwise intersections, five cost at most $t$
each. The sixth costs at most $\rho d$. For $0<\rho<1/2$, the union
has order at least $(4-4y-\rho)d-O(t+1)$. The argument of (10)
shows that the expected count of these books is at most
$$
 (1+o(1))\frac{nDt^2}2\exp(-(4-4y-\rho)w).
$$
The restriction $V'$ can depend arbitrarily on the configuration.
Removing all four neighborhoods still recovers the original sample.
For books with larger page overlap first count the triangle with
marked spine and first page. Then there are at most $t^b$ possible
second pages. The expected number of these books is at most
$t^{1+b}\mathbb E Y/2=o(d^2\mathbb E X)$ by (7) and $b<1-c$.
Thus the analogue of the normalized book bound in (10) is
$O(L e^{(4y-1+\rho)w})+o(1)$.

Repeat the argument of (13), truncating $Z_v$ at $1/2$ and using
$W=W_y\cap V'$ for $y<1/2$. The loss in the weighted mass is $o(1)$
since $q_v\le2$. Take
$s=\log d-w\min(1,(4y-1+\rho)_+)-6\log L$, using the raw bound on
$B(U)$ wherever the minimum is one. At $y=1/2$ use $U$ itself.
First take the limit along the graphs, then let $\rho\downarrow0$.
The denominator in the distribution estimate is now
$2-c-c(4y-1)_+$. Integrating it with the final mass $1/2$ gives (15).

### An unconditional restriction near complete overlap

Here is a partial substitute for (14). Given $0<b<1-c$ and fixed
$0<\zeta<1/4$, discard vertices of degree above $(1+L^{-1/2})d$.
Their expected number is $o(\mathbb E X)$ by the exponential
moment in the proof of (11). One can then achieve the maximum
bound in (14) for $\rho=1-\zeta$
by discarding at most
$$
 \left(\frac{\zeta}{b}+o(1)\right)d t/L
 \tag{16}
$$
additional vertices in **each** realization.

To see this, as long as some remaining center $x$ has more than
$t^b$ partners, remove a group of $\lfloor t^b\rfloor$ of its
partners. Use the original $N_U$ throughout. Any two members have
at least $(1-3\zeta)d$ common neighbors in $N_U(x)$ by the
intersection lower bounds and the degree upper bound at the center.
This exceeds $t$ eventually, so each group is independent. Also every
member has at most $(\zeta+o(1))d$ neighbors outside its target $N_U(x)$.
Write $M$ for the total grouped order.

Fix $0<\delta<b$. Select each group independently with probability
$p=t^\delta/d$, and delete from their union all targets of selected
groups. Before the deletions the expected order is $pM$.
A group misses its own target, because adjacent vertices have at
most $t$ common neighbors. Thus the expected number deleted is at most
$p^2(M/\lfloor t^b\rfloor)(1+\zeta)d=o(pM)$.

Every surviving directed edge goes outside its source group's target
and joins different groups. Therefore the expected ordered edge count
is at most $(\zeta+o(1))d p^2 M$. Each triangle uses three different
groups. A book uses four unless its two pages belong to one group.
For each triangle with marked edge, at most $t^b$ choices of the
second page belong to the first page's group. Consequently the
expected numbers of marked triangles and books are bounded by
$$
 O(p^3 Mdt),\qquad O(p^4 Mdt^2+p^3 Mdt^{1+b}),
$$
respectively. Upon division by $pM(pd)^2$ these are polynomially
small, since $t/d$, $pt^2/d$ and $t^{1+b}/d$ all are.

Apply the static potential directly with $d_0=\zeta p d$ and
$s=\log d_0-4\log L$ as in (9), keeping the actual marked triangle
count $T$ in the term $8s^2 T/d_0^3$ instead of bounding it by
the edge count times $t/2$. More explicitly, the independent
vertex sampling used inside (9) has probability
$p_0=16\sqrt s\,e^{s-1/2}/d_0\le1$, separate from the group selection.
The expected triangle and book penalties are $o(pM/d_0)$.
The expected linear and edge terms give
$t\ge(1-o(1))s pM/d_0=(1-o(1))M\delta L/(\zeta d)$.
First take the limit at fixed $\delta$, then let $\delta\uparrow b$
to obtain (16).

In the marked law the loss in (16) is $O_C(\zeta/b)$ since
$\mathbb E X=A(cL)rd$. This proves a uniform restriction as the
overlap approaches one. It does not give vanishing loss for a fixed
overlap fraction. The new unresolved family consists of large groups
with substantial but incomplete overlap, or a response small enough
to pass even (15).
