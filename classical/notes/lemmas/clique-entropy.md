# Charging entropy for two successive clique vertices

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Center sampling](sparse-clique-moment.md) · [Application](entropy-divisor.md) · Exact checks

**Mathematical draft for review.** A uniform ordered clique has exchangeable
coordinates. After fixing any prefix, its next two vertices have the same
marginal law and are forced to be adjacent. A bound on edge densities
therefore bounds the entropy of the next vertex after revealing the
preceding one. Iterating gives a smaller upper bound for the clique
count on the right side of the center sampling inequality.

## Setup and statement

Use open neighborhoods. Let $j\to\infty$, $t/j\to\infty$, $t\le j^3$,
$h=j/t$, $L=\log(1/h)$. Assume a finite graph has independence
number at most $t$ and every $i$-clique, including the empty clique,
has at most $M_i=M h^i$ common neighbors, where $\log M\ge jL$.
It suffices to assume these caps through $i\le(1-1/128)j$.

Inside the common neighborhood of a fixed $s$-clique, put $m=j-s$.
For a nonempty subset $U$ put $D_U=m^{-1}\log(M_s/|U|)$.
For nonempty $U,V$ in this link let $p(U,V)$ be the probability
that independent uniform vertices from $U,V$ are adjacent. Sets may
overlap. At the root, and in every link with $m\ge j/2$, we claim
$$
 \log(p(U,V)/h)\le 1.54(D_U+D_V)+O(1). \tag{1}
$$
The additive constant is absolute. Zero density needs no estimate.

Write $C_r(V)$ for the probability that $r$ independent uniform
vertices from $V$ form a clique in their given order. At the root
$m=j$, for $r=\lfloor m/2\rfloor$, the further bound is
$$
 \log\frac{C_r(V)}{h^{\binom r2}}
 \le (.2695+o(1))D_V m^2+O(m^2). \tag{2}
$$
Successive use of the raw link caps alone costs $.5$ in place
of $.2695$. The improvement concerns the coefficient of $D_V$,
which matters when it grows. The argument below can take $.2695$
exactly for sufficiently large $j$.

## The sampling step

In all steps $m$ is at least a fixed positive fraction of $j$.
Take $r=\lfloor am\rfloor$, $l=\lfloor bm\rfloor$ with $a,b$
bounded above and bounded away from zero, $a\le1/2$. All error
estimates are uniform on the closed parameter intervals used below.
Let $p=p(U,V)\ge h$ and $A=\log(p/h)\le L$. Suppose
$$
 (1-a-b)L+b A-D_V\ge K \tag{3}
$$
for a sufficiently large absolute $K$. Then $D_r(t)/|V|\le p^l/2$
for the atom penalty $D_r(t)$ of the [weighted clique
bound](sparse-clique-moment.md#sampling-centers). Indeed
$\log D_r(t)\le r L+O(m)$, $\log M_s\ge mL$ and $L=O(\log j)$.

Suppose the clique estimate available is
$$
 \log(C_r(V)/h^{\binom r2})\le m^2 J(a)D_V+O(m^2).
$$
Use $U$ for the centers and the uniform law on $V$. Each $r$-clique
in $V$ has common-neighbor fraction in $U$ at most $e^{m D_U}h^r$.
Since $\sum_{i<r}i\log(3h(t+r)/i)=O(m^2)$, taking logs of the
center inequality gives
$$
 A\le \frac{D_U}{a}+\frac{J(a)}{ab}D_V+O(1). \tag{4}
$$
Here and below we need $D_U,D_V=O(L)$ only when testing a violation
of a proposed bound, or when explicitly assumed. In this range
floor errors times either deficit are $O(L/m)=o(1)$.

For a starting estimate take $a=b=1/2$ and $J(a)=a$ by exposing
the clique using the given caps. If $A>2(D_U+D_V)+2K$ then (3)
holds. Thus, with an absolute constant enlarged if necessary,
$$
 A\le \frac c2(D_U+D_V)+O(1),\qquad c=4 . \tag{5}
$$
This holds for every link with $m\ge j/32$. Indeed its deepest
required extension uses at most $j-j/64$ vertices of the graph.

## Conditional entropy inside a clique

Assume (5) with some fixed $3\le c\le4$ holds in the links encountered
after exposing up to $r$ further vertices of a clique. We show that
the sampling step can use
$$
 J_c(a)=a-I_c(a),\qquad I_c(a)=\int_0^a(1-x)^c\,dx
       =\frac{1-(1-a)^{c+1}}{c+1}. \tag{6}
$$

First take any probability law $\nu$ in a link with remaining
dimension $m'$ and size bound $M'$, and any joint law of $(X,Y)$
with both marginals $\nu$ supported on adjacent pairs. Put
$g=\log M'-H(\nu)\ge0$. Then
$$
 I(X;Y)\ge L-\frac{c}{m'}g-O(1). \tag{7}
$$
We may assume $g\le m'L$ since otherwise the right side is
nonpositive. Group the positive atoms by
$B(x)=\lfloor\log(M'\nu(x))\rfloor$. Within a group the marginal
conditioned on that group is bounded by $e$ times the uniform law.
Conditional on a pair of groups, compare the joint law to the
product of the **two separate group marginals**, each obtained by
conditioning just on its own group. Its divergence is at least the
negative log of the product probability of adjacency by the log-sum
inequality. The latter probability is at most $e^2$ times the
uniform cross density. Apply the chain rule for divergence from
$\nu\otimes\nu$ and drop the nonnegative divergence of the group
pair. Using (5) for each pair gives a lower bound
$$
 L-\frac{c}{m'}\left(\log M'-\mathbb E\log|B^{-1}(B(X))|\right)-O(1).
$$
The expression in parentheses is at most $g+H(B(X))$ by the entropy
chain rule. To see the group entropy is harmless even for very large
$M'$, note that $\Pr(\log(M'\nu(X))<-z)\le e^{-z}$ for $z>0$ by
the size cap. Hence $\mathbb E|B(X)|\le g+3$.
Comparison to the law on integers proportional to
$\exp(-|b|/(g+4))$ gives $H(B(X))=O(\log(g+4))=O(\log j)$.
This proves (7).

Now draw an ordered $r$-clique of $V$ uniformly, assuming one exists.
Write $H_i$ for the entropy of the next vertex conditional on the
first $i$, averaged over the prefix. Set
$g_i=\log M_{s+i}-H_i$. We have $g_0\ge mD_V$.
For $0\le i<r-1$, exchangeability and (7) imply
$$
 H_i-H_{i+1}\ge L-cg_i/(m-i)-O(1),\qquad
 g_{i+1}\ge(1-c/(m-i))g_i-O(1).
$$
All the multipliers are positive for large $j$. Uniformly in
$i\le m/2$, the product over $0\le v<i$ of $1-c/(m-v)$ equals
$(1-i/m)^c+O(1/m)$ by taking logs. Therefore
$$
 \sum_{i<r} g_i\ge m^2 D_V I_c(a)-O(m^2)
$$
for $D_V=O(L)$ by a Riemann sum. Subtract $r\log|V|$ from
$\sum_{i<r}H_i$ to obtain the log clique probability and (6).
For arbitrary larger deficits the same argument keeps the error
$O(mD_V+m^2)$ explicitly. At a strict upper rounding of $J_c(a)$
the $O(mD_V)$ term is absorbed even in that case.

## Returning to the density estimate

Use (6) to upgrade (5) from $c$ to $c'$ in the following sequence.
$$
 4\ \longrightarrow\ 3.23\ \longrightarrow\ 3.12\
 \longrightarrow\ 3.09\ \longrightarrow\ 3.08 .
$$
At each update double the minimum allowed remaining dimension.
This leaves (1) for all $m\ge j/2$. Order the sets so that
$D_U\le D_V$. In testing $A>(c'/2)(D_U+D_V)+K'$ take $K'$
large enough for (3) whenever its linear coefficients suffice.
There are two cases.

* If $D_U\ge.30D_V$, take $a=b=1/2$. Condition (3) holds since
  $.5\cdot1.54\cdot1.30>1$. The coefficients in (4) are
  $2$ and $2-4I_c(1/2)$. Their sum is at most $c'$ and the larger
  coefficient multiplies the smaller deficit.
* If $D_U<.30D_V$, take $a=1/4$, $b=3/4$. Now
  $.75\cdot1.54>1$. Since $I_c(1/4)\ge I_4(1/4)>.15$, (4) costs
  at most $4D_U+(.4/.75)D_V+O(1)$, at most
  $1.54(D_U+D_V)+O(1)$ over this range.

Each case contradicts the proposed violation for a sufficiently
large fixed $K'$. The constants can grow through these four updates
and remain absolute. Finally use (6) once more at the root with
$c=3.08$, $a=1/2$. Since $I_{3.08}(1/2)>.2305$, this proves (2).

The rational check
clears the fractional powers in all integral comparisons. It also
tests the information inequality before invoking the density bound
on two finite graphs by comparing products of rational probabilities.
