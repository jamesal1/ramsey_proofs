# From a deficit of independent sets to a clique with a large link

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

16 December 2026 · Counting problem · Balanced factors · [Clique moment](sparse-clique-moment.md#sampling-centers)

**Paper draft.** Conditional on the two cited draft lemmas. All logarithms
are natural. No new numerical Ramsey bound is claimed.

## Statement and proof flow

Let $G$ be a simple graph of order $n$. Write $p=(2e(G)+n)/n^2$,
$I_j(W)=j!i_j(G[W])/|W|^j$, where $i_j$ counts independent sets,
and $N(K)$ for the common **open** neighborhood of a clique.
Suppose $p\le q=o(1)$, $T=tq$, $L=\log(1/q)$. Fix
$0<\epsilon\le1$ and allow a possibly growing gain $A\ge1$. Assume
$$
 R=T/L,\qquad
 \log(t/q)=o(R),\qquad A^{12}tq^3L^9=o(1).
$$
This includes $q=t^{-a}$ for each fixed $1/3<a<1$, even with
$A=q^{-\beta}$ for $0<\beta<(3a-1)/(12a)$. Suppose
$$
 n\ge e^{(p+\epsilon q)t},\qquad
 I_t(V(G))\le \exp[-(p+\epsilon q)\tbinom t2]. \tag{1}
$$

Eventually, for $r=\lfloor\epsilon R/256\rfloor$, there is an
ordered independent prefix $P$ of some length $0\le s\le t-2$.
In the common nonneighborhood $W=V(G)\setminus N[P]$ there is an
$r$-clique $K$ with
$$
 \boxed{|N(K)\cap W|\ge n\exp-s(p+\epsilon q/4)^r.} \tag{2}
$$
Here $N[P]$ is the union of closed neighborhoods.
For this same $s$ there are at least
$$
 \frac{c_\epsilon}{t} n^s
 \exp[-(p+\epsilon q/4)\tbinom{s}{2}-o(r)s]
$$
different ordered prefixes with the conclusion. At $q=t^{-2/5}$
the rank is of order $t^{3/5}/\log t$.

A stronger count hypothesis gives a **global** conclusion. Let
$8/L\le\gamma\le1$, put $B=Ae^{64/\gamma}$ and assume
$\log(t/q)=o(T)$ and $B^{12}\gamma^{-6}tq^3L^2=o(1)$
in place of the conditions on $R,A$ above. Assume instead of (1) that
$$
 \log n\ge\gamma TL,\qquad I_t(V(G))\le e^{-\gamma tTL}. \tag{3}
$$
Then for $r=\lfloor\gamma T/16\rfloor$ some $r$-clique has at least
$n(Aq)^r$ common neighbors. In particular this applies
when $\alpha(G)<t$ and the other conditions hold.

For $q=t^{-a}$ as above, take $A$ fixed and
$\gamma=D/L$ with any fixed $D>768a/(3a-1)$. Then (3) asks for
$\log n\ge DT$ and $I_t\le e^{-DtT}$, and the rank is
$\lfloor DT/(16L)\rfloor$. Indeed the smallness test becomes a
constant times $t^{1-3a+768a/D} L^8=o(1)$. Keeping $\gamma$
constant instead gives rank proportional to $T$.

**Flow.** Stop balanced deletion at the first *current* dense
rectangle. Keep the list diffuse by a moving squared-mass penalty.
Charge completed paths and prefixes admitting many completions to
the same initial count. On a surviving prefix this gives both a dense
rectangle and an upper bound on the independent count on either side.
Sample one side down to a graph of independence number below the
remaining target. Use the ordinary Ramsey recurrence backwards from
a hypothetical cap at **one specified rank** to control all earlier
links. Then use the clique moment across the rectangle. This avoids
assuming either a hereditary independence cap or a family of link
caps at the outset.

## The stopped process

Use $B=2A$, $C=100 B^2 L$ in (1) and the stated $B$ with
$C=10^6 B^2/\gamma$ in (3). Choose $H$ with
$\log(t/q)+(C^3tq^2L)^2=o(H)$ and $H=o(R)$, or
$H=o(T)$ for (3). The respective smallness tests ensure this and
$C^2q=o(1)$, by cubing the latter expression.
Set $\delta=\epsilon/16$, $b=p+3\delta q$,
using $\epsilon=1$ under (3). At stage $s$, with probability law $\mu$ on
remaining vertices, put
$$
 F_s=p(\mu)+\lambda_s\sum_x\mu(x)^2,\qquad
 \lambda_s=n e^{-H-bs},
$$
with $p(\mu)$ the looped density for independent draws from $\mu$.
Start uniformly. Stop unsuccessfully at $F_s>p+\delta q$. Otherwise
if $s=t$ record completion. At $s<t$ trim one positive atom $w=\mu(x)$
at a time if its looped degree exceeds $p+2\delta q$ or
$w>e^{2H+bs}/n$. Renormalize after each deletion.

Indeed $\lambda_s\gg1$, so $F_s\le p+\delta q$ precludes a single
atom. The new potential is
$$
 (F_s-2wd_x+(1-\lambda_s)w^2)/(1-w)^2\le F_s,
$$
since in the second trim test $\lambda_s w>e^H$. Thus trimming ends.
Test looped density under every pair of independent laws bounded by
$e^{10H}\mu$. If any density exceeds $Cq$, record a rectangle exit.
Otherwise apply the two-sided factors (5)–(6)
to this one mask, with identical future laws, and pivot $i\sim\mu$.
Replace $\mu(x)$ by $\mu(x)f_x(i)$. This is normalized and supported
on nonneighbors distinct from the pivot.

For clarity apply the local factor input at **fixed** rectangle
constant two and **new scale** $q'=Cq=o(1)$. Degrees are at most
$2q'$, the tilt budgets $10H,H/2$ are available, and
$\log(1/q')\le L=o(H)$. Its exact marginal identities and (6) with
the looped adjacency as test give
$$
 \mathbb E p(\mu')\le p(\mu)+O(C^3q^3L/\sqrt H).
$$
Moreover $\mathbb E f_x^2=1+d_x+O(C^2q^2)\le e^b$, from its mean one,
zero on conflicts and $1+O(Cq)$ elsewhere. Hence the expected
increment of $F$ is at most the same error. Summing up to the bounded
stop gives expected terminal potential at most
$p+e^{-H}+O(C^3tq^3L/\sqrt H)=p+o(q)$. Nonnegativity bounds the
probability of unsuccessful stops by $(p+o(q))/(p+\delta q)$.
So a positive mass depending only on $\epsilon$ completes or exits.
Crucially $b$ is independent of $C$.

## Keeping the count information

An ordered prefix of length $s$ has probability at most
$n^{-s}\exp[2Hs+b\binom{s}{2}]$, by the atom test before each
pivot. This bound also applies to a specified exit at that prefix.
By (1), completion costs at most
$\exp[2Ht-(\epsilon q-3\delta q)\binom t2]=o(1)$.

Write $u=t-s$, $m_s=\lfloor ne^{-bs-12H}\rfloor$. At any rectangle
exit there are sets $U,V\subseteq W$ of size $m_s$ with looped density
above $Cq$, by convex decomposition of each tilted law into uniforms
on sets of that size. To see this, its atoms are at most $1/m_s$, and
a vertex of the capped probability simplex cannot have two intermediate
entries. Since $\log m_s\ge (\epsilon/2)T$ eventually, the open cross
density $d$ is at least $(C-1)q$, even with overlap.

Let $J(P)$ be the number of ordered independent $u$-tuples in $W$.
At fixed $s$ the sum over all ordered independent prefixes is exactly
$t!i_t(G)$. Therefore the expectation of $J(P)/m_s^u$ on exits at
$s$, counting all other outcomes as zero, is at most
$$
 I_t(V(G))\exp\left[b\left(\tbinom t2-\tbinom u2\right)
                   + 13Ht\right]\le e^{-\epsilon tT/3}
$$
eventually. Here we used $\binom s2+su=\binom t2-\binom u2$.
By Markov and summing over $s$, all but $o(1)$ exit mass has
$$
 I_u(V)\le J(P)/m_s^u\le e^{-\epsilon tT/4}. \tag{4}
$$
In particular $u\ge2$. Some $s$ has such mass at least
$c_\epsilon/t$. The prefix probability bound gives the stated
multiplicity. Under (3) the same proof gives $\log m_s\ge\gamma TL/2$
and (4) with exponent $-\gamma tTL/2$. Indeed $bs+12H+1\le2T$
and $b\binom t2+13Ht\le tT$, while $\gamma L\ge8$.

## A single rank controls the earlier links

Use $1\le r\le T$, $B\ge1$ and $h=(Bq)^r$. Suppose that every
$r$-clique in $V$ has at most $h|U|$ neighbors common to it in $U$
and at most $h|V|$ in $V$. Let $M\le |V|$ be an integer such that
$$
 M^u I_u(V)=o(1),\quad M h\gg r\log M+1,\quad
 M d^2\to\infty,\quad D_r(t)/M\le (d/2)^\ell/2, \tag{5}
$$
where $\gg$ here means the ratio tends to infinity,
$D_r(t)=3^{r-1}\binom{t+r}{r-1}$ and $\ell\ge1$ is an integer.
In our applications $M\gg t^2$.

Take a uniform $M$-subset $Y$ of $V$. The expected number of ordered
independent $u$-tuples is at most $M^u I_u(V)$ by sampling without
replacement. The cross density to $U$ is at least $d/2$ with high
probability by the variance bound $1/M$ for a sample mean in $[0,1]$.
Condition on any $r$ sample positions forming a given clique. The
remaining common-neighbor count has hypergeometric law with mean at
most $(M-r)h|V|/(|V|-r)\le Mh$. Its exponential moment at $\log2$
is at most $e^{Mh}$, by expanding the product of one plus each success
indicator and bounding each joint success probability by the matching
power of the population fraction. Thus exceeding $2Mh$ costs
$e^{-(2\log2-1)Mh}$. Union over at most $M^r$ position choices.
Fix $Y$ satisfying all three conclusions.

For any $i$-clique in $Y$, $i<r$, its link has order at most
$$
 (2Mh+1)\binom{t+r-i}{r-i}-1.
$$
In fact, if independence is at most $a$ and links of $j$-cliques
have order at most $H_0$, the order plus one is at most
$(H_0+1)\binom{a+j}j$. For $j=0$ use the empty clique. For $a=0$
the graph is empty. At a vertex use parameters $(a,j-1)$ on neighbors
and $(a-1,j)$ on other nonneighbors, then add by Pascal's identity.

Write $C_r(Y)$ for the ordered clique probability under iid uniform
draws. Successive exposure and the [lower clique coefficient](sparse-clique-moment.md#a-lower-bound)
$c_r(t)=\prod_{i<r}(i/(3(t+r)))^i$ give
$$
 \begin{aligned}
 \frac{C_r(Y)}{c_r(t)}
 &\le (3h)^{r-1}\prod_{i=1}^{r-1}
           \left(\frac{3e(t+r)^2}{i^2}\right)^i \\
 &\le \exp\left[r^2\log(1000 B T/r)\right].
 \end{aligned} \tag{6}
$$
The first line reindexes $r-i$ as $i$ in the binomial estimates.
For the second use $r(r-1)=2\sum_{i<r}i$, $q(t+r)\le2T$ and
$\sum i\log(r/i)\le r^2$. This cancellation keeps the cost at
$O(r^2\log(BT/r))$ for $r=o(T)$.

Use the proof of [center sampling (2)](sparse-clique-moment.md#sampling-centers)
with $\ell$ iid centers in $U$ and weights uniform on $Y$.
Only the intersection of their common neighborhood with $Y$ needs
independence at most $t$, since that is where the lower clique
coefficient is used. Its expected relative order is at least
$(d/2)^\ell$ by Jensen. On the other hand each clique in $Y$
survives with probability at most $h^\ell$. By Jensen and (5),
$c_r(t)((d/2)^\ell/2)^r\le C_r(Y)h^\ell$. Thus
$$
 \log\frac{d}{2Bq}\le
 \frac{\log 2}{\ell}+\frac r\ell\log(1000 B T/r). \tag{7}
$$

## Parameters and checks

* Under (1) choose $M=\lfloor e^{\epsilon T/8}\rfloor$
  and $\ell=\lfloor\epsilon T/(32 L)\rfloor$. Use the rank in (2).
  Then $\log D_r(t)\le r\log(O(t/r))\le(\epsilon/256+o(1))T$,
  $\ell\log(2/d)\le(\epsilon/32+o(1))T$,
  $\log(Mh)\ge(31\epsilon/256+o(1))T$ and
  $M^u I_u(V)\le e^{-\epsilon tT/8}$. These verify (5).
  The right side of (7) is at most
  $(1/8+o(1))\log(BL)+O_\epsilon(1)$, while the left exceeds
  $\log(BL)$.
  Hence some clique violates one of the two caps. Its common
  neighborhood in $W$ exceeds $m_s(2Aq)^r$, giving (2) since
  $12H+O(1)=o(r)$.
* Under (3) take $r=\ell=\lfloor\gamma T/16\rfloor$,
  $M=\lfloor e^{\gamma TL/4}\rfloor$. Here $\log D_r(t)\le
  (1/16+o(1))\gamma TL$ since $\log(1/\gamma)=o(L)$, and
  $\ell\log(2/d)\le(1/16+o(1))\gamma TL$.
  Also $\log(Mh)\ge(3/16+o(1))\gamma TL$ and
  $M^u I_u(V)\le e^{-\gamma tTL/4}$, verifying the sampling margin.
  The right side of (7) is $\log(16000 B/\gamma)+o(1)$,
  strictly below the left. Finally $bs+12H\le 2T$ while
  $r\log(B/A)=(4+o(1))T$ since $T/L\to\infty$,
  so the violated cap implies the global claim.

As a boundary check, a union of $1/q$ equal cliques (integral $1/q$)
has looped density $q$ and $I_t=0$ when $T>1$. At the orders above,
its $r$-cliques have links of size $nq-r$, exceeding the required
bounds for large $r$. The estimates use open neighborhoods in (5)–(7),
so a loop cannot supply a repeated clique vertex. These are paper
checks. No machine verification is claimed.

## What remains

At the ordinary count deficit (1), an exit near $s=t$ costs order
$T$ in the logarithm of the link size. A fixed gain per clique
vertex only repays order $r=o(T)$. The stronger hypothesis (3) pays
for the larger sample by making the expected independent count tiny
on it. A next step is to bound how many distinct successful prefixes
can yield the same or overlapping large links. Charging a single
exit in isolation discards the prefix multiplicity in (2).
