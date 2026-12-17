# Contact bounds for sparse subsets of overlapping residuals

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Research draft. All graphs are triangle-free, $a\to\infty$,
$L=\log a$, $p=L/a$. Use directed edge counts, so
$e^\to(U,V)=\sum_{u\in U}|N(u)\cap V|$ allows overlap and
$e^\to(U,U)=2e(U)$. Put
$$
 D(U,V)=\frac{e^\to(U,V)}{p|U||V|}.
$$
In a graph $H$ with $\alpha(H)\le(b+o(1))a$, $0<b\le1$,
call $U$ tight here if
$$
 |U|=a^{1+b+o(1)},\qquad D(U,U)=1+o(1).
$$
These are the subsets from the [completion density equivalence](completion-density.md).
There is no order assumption on the rest of $H$.

## Results

For every tight $U$ and fixed $0<\eta<1$,
$$
 \boxed{\alpha\big(H[\{v\in H:|N(v)\cap U|\le
 (1-\eta)p|U|\}]\big)=o(a).} \tag{1}
$$
In particular every independent $I$ in $H$ satisfies
$e^\to(I,U)\ge (|I|/a-o(1))L|U|$. The exceptional set in
(1) is determined by $U$ alone. A bound on its fraction of
the total order would give weaker information about independent
sets. We prove (1) by exposing a random part of $I$ and using
a bound that keeps the different order exponents of the survivors.

Given a triangle-free $G$ with $\alpha(G)=a$, write
$H_P=G-N[P]$ for independent $P$. If $P\subseteq R$,
$|P|/a\to1-b$, $|R|/a\to1-c$, $0<c\le b$, and $U,V$
are tight in $H_P,H_R$ respectively, then
$$
 \boxed{D(U,V)\ge1-o(1).} \tag{2}
$$
Even if $c<b$, all but $o(|V|)$ vertices of $V$ have at least
$(1-\eta)p|U|$ neighbors in $U$. There is no need to choose
the two tight subsets so that one contains the other.

For incomparable prefixes $P,Q$ with corresponding parameters
$b,c$, let $|P\cap Q|/a\to1-d$. For tight $U,V$ respectively,
$$
 D(U,V)\ge
 \frac{\sqrt{bc}-\sqrt{(d-b)(d-c)}}{d}-o(1). \tag{3}
$$
If their union is independent and admits a tight subset
$W$ in $H_{P\cup Q}$ with positive order parameter, (2) holds
from $W$ into each of $U,V$ simultaneously. Moreover $H_{P\cup Q}$
has no independent set of linear size made up of points failing
either of those two degree tests. These are necessary conditions.
All three normalized cross densities equal to one pass them.

## An independence bound for several order scales

Partition a graph with $\alpha(H)=O(a)$ into a fixed number
of disjoint classes $V_i$ of orders $n_i=a^{1+b_i+o(1)}$,
$b_i>0$. With $D_{ij}=D(V_i,V_j)$, for bounded nonnegative
$r_i$,
$$
 \boxed{\frac{\alpha(H)}a\ \ge\
 2\sum_i r_i\sqrt{b_i}-\sum_{ij}r_iD_{ij}r_j-o(1).} \tag{4}
$$
The same proof allows nonnegative bounded rewards $f_i$ per
vertex of class $i$, replacing $\alpha$ by maximum total
independent reward and $\sqrt{b_i}$ by $\sqrt{f_i b_i}$.
The unweighted cap is still assumed. For one class and
$f_1=1$, optimizing recovers the leading average-degree
bound. We use the [finite degree bound (8)](independent-counts.md#upper-bound-by-reducing-the-independence-cap)
to keep the optimization bounded during deletion.

### Proof by deletion

Keep the original $a,L,p$ fixed as the classes shrink. Ignore
empty classes. Fix small constants $\epsilon,h>0$ and put
$$
 y_i=\log(n_i/a)/L,\qquad
 g(y)=\sqrt{(y-\epsilon)_++h}-\sqrt h,\qquad
 g_i=\sqrt{f_i}\,g(y_i).
$$
Use the potential
$$
 \Phi=\max_{r_i\ge0}\{2\sum_i r_i g_i-r^TDr\}.
$$
Set $r_i=0$ whenever $g_i=0$, which cannot decrease the
objective. For the remaining classes $n_i>a^{1+\epsilon}$,
so $D_{ii}$ is bounded below by a positive constant by (8)
and $\alpha(H)=O(a)$. Entries of $D$ are nonnegative. Thus
a maximum exists with all $r_i$ uniformly bounded. At such a
maximum, on every class with $r_i>0$,
$$
 (Dr)_i=g_i. \tag{5}
$$
This is a first derivative condition only. No concavity in
$r$ is required.

Give each vertex in class $i$ mass $w_v=r_i/n_i$. Let
$R=\sum r_i$, $d_v^w=\sum_{u\sim v}w_u$ and
$\bar d_i$ the mean of $d_v^w$ on class $i$. If $R=0$
stop with $\Phi=0$. Otherwise pick $v$ with probability
$w_v/R$, collect its reward, and remove $N[v]$. Recompute
the maximum on the next graph. The selected vertices form an
independent set, so the process lasts $O(a)$ steps.

In evaluating the next potential from below, reuse the old
$r_i$, redistributing the same total mass uniformly over the
survivors in each active class. Write $B_i=|N[v]\cap V_i|/n_i$
for its deleted fraction. Since $\Delta(H)\le\alpha(H)=O(a)$,
uniformly on active classes $B_i=O(a^{-\epsilon})$. Also
$$
 R\,\mathbb E B_i=\bar d_i+r_i/n_i,\qquad
 \bar d_i=p g_i\quad(r_i>0),\qquad
 \max_v w_v=O(a^{-1-\epsilon})=o(p).
$$

For the quadratic term let $Z=\sum_u w_u d_u^w=p\,r^TDr$
and $Z'$ denote the new directed mass with the reused
coefficients. Before redistribution at least
$2\sum_{u\sim v}w_u d_u^w$ has disappeared. This counts each
edge incident with the open neighborhood in both directions
without duplication because that neighborhood is independent.
Redistribution multiplies the mass of a surviving ordered
edge in classes $i,j$ by at most
$1+(1+O(a^{-\epsilon}))(B_i+B_j)$. Bounding its increment
using all old edges gives
$$
 R\,\mathbb E(Z'-Z)\le
 -2\sum_u w_u(d_u^w)^2+
 2(1+O(a^{-\epsilon}))\sum_i r_i\bar d_i(\bar d_i+r_i/n_i).
$$
The mean-square terms cancel in the required direction by
Jensen within each class. Since $\bar d_i=O(p)$ on active
classes, this leaves $o(Rp^2)$ as an upper bound. In particular
the expected increase in $r^TDr$ is at most $o(p)$, which
by itself could be too large. The actual error above is
$O(R(a^{-\epsilon}p^2+p a^{-1-\epsilon}))$. After division by
$Rp$ it is $o(1/a)$.

For the linear term, $y_i$ decreases by
$-\log(1-B_i)/L=(1+O(a^{-\epsilon}))B_i/L$. Taylor expansion
on the active side, with error $O_h(B_i^2/L^2)$, gives an
upper bound on the loss of $g$ even when crossing the cutoff.
Indeed continuing the square root a short way below the
cutoff only lowers its value there. Using $2g'(y)g(y)\le1$
above the cutoff gives
$$
 \begin{aligned}
 R\,\mathbb E\left[2\sum_i r_i(g_i-g_i')\right]
 &\le\frac{2}{L}\sum_{i:r_i>0}
 r_i\sqrt{f_i}\,g'(y_i)\bar d_i+o(R/a)\\
 &\le\frac1a\sum_i r_i f_i+o(R/a).
 \end{aligned}
$$
Here $g_i'$ denotes the value after deletion.
The $r_i/n_i$ and quadratic errors are uniform even for small
$R$, by the displayed bounds on mass and $B_i$.
Consequently the expected potential drop is bounded by the
expected reward divided by $a$, plus $o(1/a)$. Sum to
termination. At the initial graph evaluate the maximum from
below at the prescribed bounded vector and then let
$\epsilon,h\downarrow0$. This proves (4).

In particular if $\alpha(H)\le(d+o(1))a$, optimization along
a ray of nonnegative coefficients gives
$$
 \left(\sum_i r_i\sqrt{b_i}\right)^2
 \le (d+o(1))\,r^TDr. \tag{6}
$$
The bound holds uniformly for a fixed number of classes
with order exponents in a fixed compact subinterval of
$(0,\infty)$, by normalization $\sum r_i=1$ and subsequence
extraction. The optimizing multiplier stays bounded by the
diagonal bound. Homogeneity then allows arbitrary nonnegative
coefficients, including coefficients depending on an outcome.

## The contact inequality

Let $\alpha(H)\le (b+o(1))a$, $0<b\le1$. Take any $U$ of
size $n\ge a^{1+b-\tau}$ with $0\le\tau<b$ and bounded
$D(U,U)$, and any independent $I$ with $|I|/a\to t$.
Put $C_v=|N(v)\cap I|/L$. For every fixed $s>0$,
$$
 \boxed{
 \left(\frac1n\sum_{v\in U}\sqrt{(b-\tau-sC_v)_+}\right)^2
 \le (b-(1-e^{-s})t)D(U,U)+o(1).
 } \tag{7}
$$
A vanishing error in the order exponent is allowed by first
increasing $\tau$ slightly and then taking the limit.

Remove $I$ itself from $U$, costing $O(a)/n=o(1)$ in the
mean. Select each point of $I$ independently with probability
$1-e^{-s}$, forming $J$. A vertex outside $I$ survives in
$H-N[J]$ with probability $a^{-sC_v}$. Adjacent vertices have
disjoint contact sets by triangle-freeness, so their survival
events are independent. This pairwise identity is essential.

Group $U\setminus I$ by $C_v$ in intervals of fixed width
$\rho>0$, rounding up to right endpoints $c_i$. Keep only
groups with $u_i=b-\tau-sc_i\ge2\rho$ and include the
zero-contact group. Take $\rho$ small enough that $b-\tau>2\rho$.
Thin the survivors within each group further by private coins
so that the overall survival probability per vertex is
$q_i=a^{-sc_i}$. Let $Y_i$ denote the resulting classes and
take
$$
 r_i=\frac{|Y_i|}{nq_i}.
$$
The expected sum of these masses is at most one. The expected
quadratic form $r^TDr$ on these classes is at most $D(U,U)$,
because each ordered edge survives with probability $q_i q_j$,
also for $i=j$. Empty classes contribute zero.

Discard classes with $|Y_i|<a^{1+u_i-\rho}$, losing at most
$a^{-\rho}$ in mass per class. Except on an event of
probability exponentially small in a positive power of $a$,
$|J|/a=(1-e^{-s})t+o(1)$, by binomial concentration.
Even the deterministic upper bounds $1/q_i$ on masses are
polynomial, so the exceptional contribution to the mean
vanishes. On other outcomes apply (6) to the remaining
classes with cap $ba-|J|+o(a)$ and exponents bounded below
by $u_i-\rho$. Take square roots and expectations, using
Cauchy-Schwarz and the quadratic bound. This gives
$$
 \sum_i \frac{|\text{original group }i|}{n}\sqrt{u_i-\rho}
 \le \sqrt{(b-(1-e^{-s})t+o(1))D(U,U)}+o(1).
$$
The omitted contact range and rounding affect the desired
mean by $O_s(\sqrt{\rho})$. Let $\rho\downarrow0$ to obtain
(7).

## A quantitative exceptional-set test

Fix $0<t\le b$ and $0<\eta<1$. Suppose some independent
$I$ of size $(t+o(1))a$ satisfies
$$
 \frac{e^\to(I,U)}{nL}\le(1-\eta)t+o(1).
$$
Define
$$
 m=\lceil24/\eta\rceil,\quad
 s_*=(\eta/2)2^{-(m-1)},\quad
 \tau_*=\frac{(s_*\eta t)^2}{256 b},\quad
 \kappa_*=\frac{s_*\eta t}{8b}.
$$
Then whenever $n\ge a^{1+b-\tau_*}$,
$$
 \boxed{D(U,U)\ge 1+\kappa_*-o(1).} \tag{8}
$$
It suffices to argue along subsequences with bounded density.
Let $Y=C_v/b$ for a uniform $v\in U$. Thus
$\mathbb E Y\le(1-\eta)t/b+o(1)$. For $z\ge0$ write
$R(z)=(1-z/2-\sqrt{(1-z)_+})_+$.
On $[0,1]$ we have $R(z)\le z^2/2$ by rationalization.
On $[1,2]$ we have $R(z)\le z/2$ and above 2 it vanishes.
For $s_j=(\eta/2)2^{-j}$, $0\le j<m$,
$$
 \sum_j R(s_j y)/s_j\le 3y\qquad(y\ge0).
$$
Indeed the terms with $s_jy\le1$ sum to at most $y$ by a
geometric series and at most two other terms can contribute.
Averaging, some $s=s_j$ has
$\mathbb E R(sY)\le s\eta t/(8b)+o(1)$. This choice is
from a fixed finite list, so the errors in (7) are uniform.

Now $\sqrt{(1-sY)_+}\ge1-sY/2-R(sY)$ and
$$
 \sqrt{1-(1-e^{-s})t/b}
 \le1-st/(2b)+s^2t/(4b)
 \le1-st/(2b)+s\eta t/(8b).
$$
Subtracting gives a gap of at least $s\eta t/(4b)-o(1)$
between the mean square root and the last display. Subtracting
$\tau_*/b$ inside the positive part costs at most
$\sqrt{\tau_*/b}=s_*\eta t/(16b)$. Divide (7) by $b$ and
take square roots. As $\sqrt{1-(1-e^{-s})t/b}\le1$, we obtain
$\sqrt{D(U,U)}\ge1+3s_*\eta t/(16b)-o(1)$, more than needed
for (8). The small constants avoid assuming any upper bound
on individual contact counts.

For tight $U$, a linear independent subset of the exceptional
vertices in (1) would violate (8). This proves (1) and its
uniform average-contact consequence.

## Low degrees in a threshold graph

Take $U=V(G)$, $a=\alpha(G)$, $n=|G|$ and $c_a=nL/a^2$.
For fixed $0<\delta<1$ suppose the vertices of degree at most
$(1-\delta)a$ contain an independent set of size $(t+o(1))a$
with $t>0$. Then
$$
 \limsup c_a\le
 \max\{1-\delta/2,\,1/(1+\kappa_*)\}<1,
 \qquad b=1,\quad\eta=\delta/2
$$
with $\kappa_*$ from (8). Indeed when $c_a\ge1-\delta/2$
the normalized mean contacts in (8) are at most
$(1-\delta)t/c_a+o(1)\le (1-\delta/2)t+o(1)$.
But $D(U,U)\le 1/c_a$ since $\Delta(G)\le a$.

Thus at $n\sim a^2/L$ one can take $\delta\downarrow0$
sufficiently slowly that the low-degree set $B$ satisfies
$\alpha(G[B])=o(a)$. Its order is $o(n)$ by (8) of the
[coefficient estimates](independent-counts.md#upper-bound-by-reducing-the-independence-cap)
or by the asymptotic mean degree. **Every** vertex loses at
most $\alpha(G[B])=o(a)$ neighbors when $B$ is removed, since
its neighborhood is independent. The remaining graph has
minimum degree $(1-o(1))a$. Every independent set of the
original graph loses at most $o(a)$ points in the same deletion.
In particular, uniformly for all independent sets $I$ of $G$,
$$
 \sum_{v\in I}(a-d_G(v))=o(a^2).
$$

## Across prefixes

For (2), apply (1) in $H_P$. If a fixed positive fraction
of $V$ were exceptional, the induced graph on that fraction
would have order $a^{1+c+o(1)}$ and bounded normalized density,
since $D(V,V)=1+o(1)$. Formula (4) for one class then gives
independence $\Omega(a)$, impossible. Let $\eta$ tend to zero
to get (2). A finite union of exceptional sets has independence
at most the sum of their independence numbers, proving the
claim for a common refinement $P\cup Q$.

For (3), work in $H_{P\cap Q}$, which has cap $(d+o(1))a$.
First assume disjoint subsets. By (6), for all nonnegative
$u,v$,
$$
 (u\sqrt b+v\sqrt c)^2
 \le(d+o(1))\big(u^2+v^2+2uvD(U,V)+o(1)\big).
$$
The same inequality holds with overlap. Give each vertex a
fair independent red or blue mark. Use the red part of $U$
and blue part of $V$ in (6), with coefficients $2u$ and
$2v$ multiplied by the respective retained fractions.
Orders concentrate at half size. Take expectations, discarding
exceptional outcomes on the left and bounding the right by
the full expectation. Each directed edge is counted with
probability $1/4$ in each specified color pattern, canceling
the rescaling. Rearranging and minimizing over $u/v>0$
gives (3), with a limiting ratio if either diagonal slack is
zero. For quarter-sets with intersection size $(z+o(1))a$
this gives $(1/2+z)/(1-z)$. For nested sets (3) would give
only $\sqrt{c/b}$, so the contact step strictly strengthens
it when $c<b$.

## Two-sided contacts with an erased block

Assume the [parabolic profile and good terminal ranks](macroscopic-erasure.md#macroscopic-random-erasure).
Draw a uniform independent set $S$ of size $(t+o(1))a$ at
such a rank, and a uniform subset $P$ of size $(u+o(1))a$,
$0<u<t<1$. Let $Q=S\setminus P$, $b=1-u$, $l=t-u$.
With high probability, for **every** tight $U$ in $H_P$,
$$
 \boxed{\sum_{v\in Q}\left||N(v)\cap U|-p|U|\right|
      =o(L|U|).} \tag{9}
$$
Use prescribed vanishing tolerances for tightness. This implies
$e^\to(B,U)=(|B|/a+o(1))L|U|$ simultaneously for every
$B\subseteq Q$, including subsets selected after seeing $U$.
The random choice of $P$ is used in the upper bound. The lower
bound (1) holds for any $P$.

To prove this let $C_z=|N(z)\cap S|$ here, in raw counts,
and $y=1-u/t$. For each fixed sufficiently small real $h$,
positive or negative, the contact estimate (3) of
[macroscopic erasure](macroscopic-erasure.md#contact-estimate)
gives
$$
 \mathbb E\sum_{z\notin S,\ z\in H_P} e^{h C_z}
 \le a^{2-t+l e^h+o(1)} .
$$
Indeed the conditional survival probability is at most
$(1-|P|/|S|)^{C_z}$. Use a fixed base just above $ye^h<1$
and let the slack decrease. At $h=0$ the exponent is $1+b$.
For each fixed $\epsilon>0$ the expected number outside
$[(l-\epsilon)L,(l+\epsilon)L]$ is smaller by a fixed
power of $a$, using $h$ of either sign and
$l(e^h-1-h)=O(h^2)$. The same saving applies to the expected
sum of $C_z/L$ over these exceptions. For the upper tail use
$r e^{-hr}\le (l+\epsilon)L e^{-h(l+\epsilon)L}$ for
$r\ge(l+\epsilon)L$ and fixed $h>0$ at large $a$.

By Markov, the exceptions have negligible total count and
total contacts on every subset of order $a^{1+b+o(1)}$ in
$H_P$. The $O(a)$ vertices of $S$ have no contacts in $S$.
Every survivor misses $P$, hence
$e^\to(Q,U)=(l+o(1))L|U|$ uniformly on these subsets,
taking $\epsilon$ to zero slowly. For tight $U$, (1) bounds
the sum of negative deviations in (9) by $o(L|U|)$ since
$Q$ is independent. The total then bounds the sum of positive
deviations as well. Uniformity follows by taking any putative
violating sequence of tight subsets.

Such $U$ exist with high probability for sufficiently slow
tolerances. Random erasure gives the order ceiling on $H_P$,
the exceptional-subset argument gives the lower completion
rate, and the density equivalence gives existence. This
argument controls a subset on the $Q$ side against each tight
$U$. It gives no analogous claim for an arbitrary subset of
$U$ whose own density may be higher.

## Implication for the counting test

Take $b=3/4$ and $H=G-N[P]$ for an independent quarter-set
$P$, with $|H|\le a^{7/4+o(1)}$. If every subset $U$ of $H$
of size at least $a^{7/4-\tau_*}$ admits an independent set
$I$ in $H$ with the contact shortfall of (8), then the
[density test](completion-density.md#quantitative-necessity)
applies with $\kappa=\kappa_*$ and $r=\tau_* /(1+\kappa_*)$.
This gives a fixed loss in the completion exponent. The
witness $I$ may depend on $U$ and need not be contained in it.

No proof here forces that shortfall frequently enough to
improve the Ramsey coefficient. In particular the numerical
pattern $D(U,V)=1$ for all the subsets, with normalized mean
contacts $t$ for each independent $ta$-set, is compatible with
the lower bounds. The prospective obstruction must use more
than these pairwise lower bounds alone.
