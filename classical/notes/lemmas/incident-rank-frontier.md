# A sharp first moment for independent incident flags

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Weighted ranks](weighted-incident-ranks.md) ·
[Growing flags](../targets/growing-flags.md). Mathematical draft. Logs are natural.

Let $P_t$ be the probability that $t$ ordered iid uniform incident flags
$(a_i,b_i)$ in $\mathrm{PG}(d,q)$ contain no pair $i<j$ with
$a_i\in b_j$ and $a_j\notin b_i$. Write $Q_j=1+q+\dots+q^j$,
$Q_{-1}=0$, $\sigma=\log q$. Suppose $d\to\infty$ and $d=o(\sigma)$.
Uniformly for $t=O(qd\sigma^2)$, with $u=\min(1,t/(qd\sigma))$,
$$
 \log P_t=-(d-1)t\sigma+
 \left(u-\tfrac12 u^2+o(1)\right)qd^2\sigma^2. \tag{1}
$$
The error is additive on the $qd^2\sigma^2$ scale, which is coarse
at small $t$. At $t\asymp qd\sigma^2$ this pins down the exponent
to $o(td)$. The same estimate holds when the event also requires
all points to be distinct and all hyperplanes to be distinct.

In particular, for $r=t/k$, $L=\log r$, $k=d+1\to\infty$ and $k=o(L)$,
the optimal base constant for the **unconditional first moment** of
the number of independent $t$-sets in the iid construction is $2/e$
in units of $r/L^2$. No change in scan direction or encoding that
only upper bounds $P_t$ can improve that constant. This leaves open
conditioning the whole list, deleting bad configurations, or changing
the construction.

## Upper bound by truncating the number of failures

Use the [sharper weighted scan](weighted-incident-ranks.md#a-sharper-base-when-the-row-grows-slowly)
with its preliminary unweighted check. For cutoff $i$ replace its bound
on the number of failures by
$$
 \min\{t,1+(q/\gamma)\log(Q_d/q^i)\},\qquad \gamma=1-o(1).
$$
Each step visits each cutoff at most once. The sum of these bounds
over $0\le i\le d$ is at most
$$
 qd^2\sigma\left(\int_0^1\min\{u,v\}\,dv+o(1)\right)
 =qd^2\sigma(u-u^2/2+o(1)).
$$
Each failure costs $\sigma$ nats. The remaining terms from that proof
are $O(t\log(d+2))+O(qd^2\sigma(\sqrt{d\sigma}+\log(d+2)))$,
which are $o(qd^2\sigma^2)$ in the stated range.

## A prefix with no forward incidences

In $\mathrm{PG}(e,q)$ with $e\to\infty$ and $e=o(\sigma)$, take
$m\le(e-6)q\sigma$ iid incident flags. Put $\rho=Q_{e-1}/Q_e$.
The probability that all point labels are distinct, all hyperplane
labels are distinct, and no earlier point lies in any later
hyperplane is at least
$$
 (1-o(1))2^{-m}(1-\rho)^{\binom m2}. \tag{2}
$$

Expose the iid points first. Let $M_j$ count hyperplanes through
point $j$ avoiding all earlier points. Conditional on point $j$,
its expectation is $\mu_j=Q_{e-1}(1-\rho)^{j-1}$. Distinct such
hyperplanes have nonpositively correlated avoidance indicators since
$Q_{e-2}/Q_e\le\rho^2$ for the intersection probability on a single
earlier point, and the earlier points are independent. Thus
$\operatorname{Var}(M_j\mid a_j)\le\mu_j$. As $\rho\le1/q$,
$$
 \mu_j\ge q^{e-1}\exp(-(e-6)\sigma-O(e\sigma/q))\ge q^5/2.
$$
Chebyshev and a union bound show that with probability $1-o(1)$
all $M_j\ge\mu_j/2$. Given these points, the independent hyperplane
choices give (2) by multiplication. No forward incidences already
implies both distinctness requirements by the diagonal incidences.

## A suffix with automatic reverse incidences across the split

Fix vector spaces $U\subset V\subset\mathbb F_q^{d+1}$ of dimensions
$s$ and $s+2$, where $s=\lfloor\sqrt d\rfloor$. Identify subspaces
with their projectivizations when testing membership. Put
$e=d-s-2$ and $m=\min(t,\lfloor(e-6)q\sigma\rfloor)$.

* In the first $m$ positions require $a\notin V$ and $V\subseteq b$.
  There are $(Q_d-Q_{s+1})Q_{d-s-3}$ such flags out of $Q_d Q_{d-1}$,
  a proportion at least $q^{-s-2}/4$. The quotient by $V$ gives
  uniform incident flags in $\mathrm{PG}(e,q)$ because each projected
  point has $q^{s+2}$ lifts and the hyperplane lifts uniquely.
  Impose the event (2) there.
* In the final $t-m$ positions require $a\in V\setminus U$ and
  $b\cap V=U+\langle a\rangle$. There are
  $$
  (Q_{s+1}-Q_{s-1})(Q_{d-s-1}-Q_{d-s-2})=(q+1)q^{d-1}
  $$
  choices per slot, a proportion $q^{1-d}\exp(O(1/q))$.
  Between two such flags, incidence in either direction means equality
  of the two projected points on the line $\mathbb P(V/U)$.
  Every suffix point is in every prefix hyperplane, so any forward
  incidence across the split has a reverse incidence.

Uniform suffix flags have uniform point and hyperplane marginals on
supports of sizes $(q+1)q^s$ and $(q+1)q^{d-s-1}$ respectively.
For hyperplanes, each trace on $V$ gives exactly $q^s$ eligible
points. Since $t=O(qd\sigma^2)$, the union bound over pairs gives
both distinctness conditions with probability $1-o(1)$.
The two parts have disjoint point supports and disjoint hyperplane
supports.

Together these events give
$$
 \log P_t\ge -(d-1)(t-m)\sigma-\frac{m^2}{2q}
 -O\big(m(s+2)\sigma + m^2/q^2 + t/q + 1\big). \tag{3}
$$
Here $\log(1-\rho)\ge-1/q-O(1/q^2)$. Since $s=o(d)$,
$m/(qd\sigma)=u+o(1)$ and the error in (3) is $o(qd^2\sigma^2)$.
This proves (1). Taking $s=0$ instead gives a literal line suffix
when distinctness is unnecessary.

## Optimizing over all field orders

Fix $c>0$, let $N=\lfloor t(c r/L^2)^{d-1}\rfloor$ and count all
independent $t$-sets $X$ in an iid list of $N$ flags. When
$x=qL^2/r\to x_0\in(0,\infty)$, we have $\sigma\sim L$ and
$t\sim qd\sigma^2/x_0$. By (1) and the elementary binomial bounds,
$$
 \frac{\log\mathbb E X}{td}=\log(c/x_0)+x_0/2+o(1).
$$
The threshold $x_0e^{-x_0/2}$ is maximal at $x_0=2$. This field
scale is attainable by the prime number theorem. To check that no
other field scale helps, pass to subsequences.

* If $x\to0$, taking only the line suffix gives
  $P_t\ge(q^{1-d}/4)^t$ even at bounded $q$.
  Thus $\log\mathbb E X/(td)\to+\infty$.
* If $x\to\infty$, then $\sigma\ge(1-o(1))L$, $d=o(\sigma)$ and
  $t=o(qd\sigma^2)$. When $t\ge(d-s-8)q\sigma$, (3) gives
  $$
  \frac{\log\mathbb E X}{td}\ge
   (1-1/d)\log(c/x)+(1/2+o(1))\frac{qd\sigma^2}{t}
   \longrightarrow+\infty,
  $$
  since $qd\sigma^2/t\ge(1-o(1))x$.
  When $t<(d-s-8)q\sigma$, use (2) directly with $e=d$ and $m=t$,
  omitting any subspace restrictions. Now $t/(qd)\le L$ if $q\le r$
  by the case condition, and $t/(qd)\le 1+1/d$ otherwise. Hence
  $\log\mathbb E X/(td)\ge (1/2-o(1))L$.

In particular for $c>2/e$ the expectation diverges for every choice
of field order. This does not imply a high probability of finding
an independent set in the list.

## Which exceptional lists to remove

For a vector subspace $W$ and a nonzero alternating bilinear form
$B$ on $W$, consider the family
$$
 \mathcal F(W,B)=\{(a,b): a\in W,\quad b|_W\sim B(a,\cdot)\ne0\}.
$$
Here $\sim$ means equality up to nonzero scalar, with $b$ viewed as
a functional. Each family is independent in every order because
the two incidences are equivalent. If $B$ has rank two with radical
$U$, this gives precisely the preceding quotient-line suffix on $W$.

At fixed $0<c<x_0$ in the preceding field regime, all these families
are sparse in the full random list with high probability.
For $w=\dim W$ there are at most $Q_{w-1}q^{d+1-w}\le2q^d$ flags
in the family, so its expected occupancy is at most
$t\exp(-\Omega(d))$. The binomial upper tail at $\lceil t/d\rceil$
is $\exp(-\Omega(t))$. There are only $q^{O(d^2)}$ subspaces with
forms. Hence with probability $1-o(1)$ all these counts are below
$\lceil t/d\rceil$, while the example requires $t-m\sim t$.

**Capping only the rank-two families does not suffice.**
In fact for $t\asymp qd\sigma^2$, (1) still holds if the counted
word must have fewer than $\lceil t/d\rceil$ flags in every family
except for one prescribed $\mathcal F(V,A)$, where $h=\dim V$ is
even, $h\sim\sqrt d$ and $A$ is nondegenerate alternating. Such an
$A$ exists over every field by pairing basis vectors into standard
alternating blocks. Use the same prefix with $s=h-2$, and take
the suffix from $\mathcal F(V,A)$. Its size $Q_{h-1}q^{d+1-h}$
has the same leading order as before. The point marginal is uniform
on $Q_{h-1}$ points and the hyperplane marginal is uniform on the
whole family of lifts, since $A$ is invertible. Thus distinctness
still costs a factor $1-o(1)$.

For a uniform suffix flag, membership in any other $\mathcal F(W,B)$
has probability at most $h/q$.

* If $V\not\subseteq W$, the point must lie in a proper subspace
  of $V$, of probability at most $1/q$.
* If $V\subsetneq W$, after fixing $a$ and normalizing $b|_V$,
  the required restriction to $W$ is either impossible or fixes at
  least one additional uniform field coordinate.
* If $W=V$ and $B$ is not proportional to $A$, the point must be
  an eigenvector of the nonscalar linear map $A^{-1}B$.
  Its at most $h$ proper eigenspaces each have mass at most $1/q$.

The prefix contributes at most $m=O(t/\sigma)=o(t/d)$ to each count.
The binomial upper tail for the suffix at $t/(2d)$ is
$\exp(-\Omega(t\sigma/d))$, which absorbs the union over all
subspaces and forms. The same lower bound (3) follows. Thus a
truncated first moment that excludes all alternating families
remains a separate opportunity. This argument concerns caps within
the counted word and does not assert a matching lower bound after
conditioning the full list.
