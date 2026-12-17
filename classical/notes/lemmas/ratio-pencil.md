# A first-moment ceiling from a pencil of hyperplanes

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Growing flags](../targets/growing-flags.md).
Mathematical draft. Logs are natural.

## What the ceiling measures

Fix $3\le k\le t$ and a prime power $q$. Sample iid uniform pairs
$(a_i,b_i)$ of a projective point and hyperplane in $\mathrm{PG}(d,q)$.
Use either of the following laws and rules for $i<j$.

* [Nonincident](flag-ratio-profile.md). Take $d=k-2$, $a_i\notin b_i$.
  Join when $a_i\in b_j$.
* [Incident](weighted-incident-ranks.md). Take $d=k-1$, $a_i\in b_i$.
  Join when $a_i\in b_j$ and $a_j\notin b_i$.

For either rule write $P_t$ for the probability that $t$ prescribed
positions are independent and define
$$
 T_q=\min\{N:\tbinom Nt P_t\ge1\}.
$$
The ordinary first moment proves $R(k,t)\ge T_q$ since both rules
exclude $K_k$. The binomial estimates give
$$
 \frac te P_t^{-1/t}\le T_q\le\lceil tP_t^{-1/t}\rceil .
$$
Our bound concerns this expectation of the **full** independent-set
count. A rare event may contribute many sets. The result gives no
upper bound on $R(k,t)$ or on the order attainable by these laws
using a bound on the probability of at least one independent set.

Put $Q=1+q+\cdots+q^d$, $p=1-1/q$ and
$F_t(Q)=\prod_{i=0}^{t-1}\max(q,p^iQ)$. For both laws,
$$
 \boxed{P_t\ge 144^{-t}q^{-dt}F_t(Q).} \tag{1}
$$
For the nonincident law the [product upper estimate](flag-ratio-profile.md#product-estimate)
gives $P_t\le12^t q^{-dt}F_t(Q)$. Thus $T_q$ for that law is
determined within an absolute multiplicative constant for all parameters.

## Saving a pencil for the suffix

Take $S\subset\mathbb F_q$ of size $\lfloor q/2\rfloor$. Use the point set
$$
 A=\{(1,u,z): u\in S,\ z\in\mathbb F_q^{d-1}\}
$$
and the pencil of $q+1$ forms in the span of $X_0,X_1$, up to scaling.
Each form outside the pencil hits exactly $|A|/q$ points of $A$, by
solving one affine equation in $z$. The forms $X_1-vX_0$ for $v\notin S$
all miss $A$.

Take the first $m$ positions as a prefix, where
$m=\#\{0\le i<t:p^i Q\ge12q\}$. Require every prefix point in $A$
and each prefix form outside the pencil and missing all previous
points. Thus there are no forward hits inside the prefix. When $d=1$,
$m=0$ and the prefix argument is unnecessary.

On the suffix require every form to be $X_1-vX_0$ for some $v\notin S$.
For nonincident pairs require the point in $A$. For incident pairs
require its first coordinate nonzero, so it can be written $(1,v,z)$.
A forward hit inside this incident suffix forces equal forms and hence
a reverse hit. No prefix point hits a suffix form. These restrictions
therefore suffice for independence.

Each suffix position costs a probability of at least $q/(6Q)$.
Indeed at least $q/2$ forms qualify, and conditional on such a form
the point restriction has probability $|S|/q\ge1/3$ for nonincident
pairs and $q^{d-1}/(1+\cdots+q^{d-1})\ge1/2$ for incident pairs.

## Paying for the prefix

Let $M$ count the still available nonpencil forms, initially
$M_0=Q-q-1$. At $M>0$, the probability of satisfying the next prefix
step is at least $M/(6Q)$. In fact, given any available form $b$,
the chance of a point in $A$ is $p|A|/q^d\ge1/6$ for the nonincident
law and $(|A|/q)/(1+\cdots+q^{d-1})\ge1/6$ for the incident law.
These probabilities are constant over the available forms.

Let $h(x)$ count available forms through $x$. Under the uniform law
on $A$ it has mean $M/q$. Conditional on passing this step, the point
law on $A$ is proportional to $M-h(x)$ for nonincident pairs and
to $h(x)$ for incident pairs. In the former case the expected number
of hits is at most $M/q$, by nonnegativity of the variance. In the
latter it equals
$$
 \frac{\sum_{x\in A}h(x)^2}{|A|M/q}
 =\frac Mq+\frac{\sum_{x\in A}(h(x)-M/q)^2}{|A|M/q}
 \le \frac Mq+\frac{q^{d-1}M}{|A|M/q}\le \frac Mq+3 .
$$
Indeed, centering at the mean on $A$ minimizes squared error there.
Centering instead at the global mean and extending the sum to all
points gives $q^{d-1}M(1-M/Q)$, by counting pairs of forms through
a point. Two distinct forms meet in $1+\cdots+q^{d-2}$ points.
Thus the next count $M'=M-h(x)$ satisfies, for either law,
$$
 \mathbb E[M'\mid\text{history, step passes}]\ge pM-3.
$$

Put $B=3q$ and
$g_s(x)=\prod_{i=0}^{s-1}(p^i(x+B)-B)_+$ with $g_0=1$.
These functions are convex and nondecreasing on the real line, as
products of nonnegative nondecreasing convex functions. Uniformly in
the available set, the probability of $s$ further prefix successes
is at least $(6Q)^{-s}g_s(M)$. This follows by induction. At $M=0$
the bound is trivial for $s>0$. Otherwise multiply the one-step
bound by the conditional induction bound and use Jensen with
$$
 M g_{s-1}(pM-3)=g_s(M).
$$

When $m>0$ we have $d\ge2$, so $M_0\ge Q/2$. For every $i<m$,
$p^i M_0\ge6q=2B$, whence the corresponding factor in $g_m(M_0)$
is at least $p^iQ/4$. The prefix probability is at least
$\prod_{i<m}(p^i/24)$. Since $Q\le2q^d$, each such factor is at
least $q^{-d}p^iQ/48$. For $i\ge m$ the suffix probability per step
is at least $q/(6Q)\ge q^{-d}\max(q,p^i Q)/144$. Multiplication proves (1).

## Optimizing over all fields

Let $k,r=t/k\to\infty$, $L=\log r$ and $n=d-1$. For either law,
$$
 \boxed{\sup_q (T_q/t)^{1/n}
       \le (2/e+o(1))\,r/L^2.} \tag{2}
$$
Write $\sigma=\log q$, $a=-\log p$ and $\alpha=n/k\to1$.
Since $\log(Q/q)\ge n\sigma$, the left sum for a decreasing function
in (1) gives
$$
 \frac1n\log(P_t^{-1/t}/144)
 \le \sigma-\frac1{nt}\int_0^t(n\sigma-ax)_+\,dx
 =
 \begin{cases}
 ta/(2n) & ta\le n\sigma,\\
 \sigma-n\sigma^2/(2ta) & ta\ge n\sigma.
 \end{cases}
$$
In the first case the bound is at most $L/2$ for $q\le r$ and
$O(1)$ otherwise, using $a\le1/(q-1)$. In the second case
$\sigma<L-3\log L$ already gives a smaller bound than needed.
For all remaining fields the second expression is at most
$$
 \log q-\frac{\alpha(q-1)\sigma^2}{2r}
 \le \log q-(1-o(1))\frac{q L^2}{2r}.
$$
The error here is uniform since $\sigma\ge L-3\log L$.
Maximizing the last expression over positive reals gives
$\log(2r/L^2)-1+o(1)$. The constant $144$ and rounding of $T_q$
cost $o(1)$ after taking logs and dividing by $n$. This proves (2).
Any field sequence attaining that base must have $q\sim2r/L^2$,
since $\log x-x$ has its unique maximum at one and tends to
$-\infty$ at both ends of $(0,\infty)$.

The [nonincident lower bound](flag-ratio-profile.md#growing-ratios)
attains (2) throughout this range with $n=k-3$. The
[weighted incident scan](weighted-incident-ranks.md#a-sharper-base-when-the-row-grows-slowly)
attains it with $n=k-2$ when $k=o(L)$. Both lower bounds use the
same full first moment as $T_q$. The
[binary compression estimate](binary-flag-compression.md#6-ramsey-comparison)
can go further by controlling existence directly.
