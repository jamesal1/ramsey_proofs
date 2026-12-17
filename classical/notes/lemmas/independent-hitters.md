# Independent hitters versus random hitters (lemma L2)

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026. **Mathematical draft. No new bound is claimed.** This note works
through lemma L2 of the factorial walls page. It
separates proved statements (elementary, or resting on named portfolio drafts) from
heuristics. Nothing here is checked in Lean or by machine.
Coefficient page ·
[Uniform links](uniform-links.md) · [Rare contacts](rare-contacts.md) ·
[Two labels](shared-root-tests.md#how-much-adaptation-is-possible-at-one-root)

Notation: $m=k-2\ge2$, $L=\log t$, $s_j=t^{j+1}/(j!L^j)$, so $n\sim s_m$, $U\sim s_{m-1}$,
$U'\sim s_{m-2}$, $n/U=t/(mL)$, $U/U'=t/((m-1)L)$. $G$ is $K_k$-free with $\alpha(G)<t$.
$H_v=G[N(v)]$. For independent $A$ put $R(A)=V\setminus N[A]$ (vertices outside $A$ with no
neighbour in $A$) and, for $v\in R(A)$, $F_A=F_A^{(v)}=N(v)\cap R(A)$. For independent
$J\subseteq N(v)$, $R_v(J)=R(J)\setminus N[v]$. "Ambient" means the density of the
surrounding graph: $mL/t$ in $G$, $(m-1)L/t$ in a link.

## Summary

1. **The existential form of L2 is the original problem.** For every graph and every $v$,
   $\max_A\,(|A|+\alpha(F_A))=\alpha(G-v)$ exactly (Proposition 1). So "some $v$ and some
   independent $A$ with $\alpha(F_A)\ge(1-a+\epsilon)t$" is literally
   "$\alpha(G)\ge(1+\epsilon)t$". L2 has content only as a statement about a *restricted*
   class of $A$ (typical, nibble-built, or oblivious to $v$).
2. **Formulas.** Budget: exact. Density $t^{-ma}$: true only on average over $v\in R(A)$,
   and it is the first W3 invariant of $R(A)$ (Proposition 2). Nibble value: correct when
   $F_A$ has ambient density. The honest statement is a window for the density of $F_A$
   (Proposition 3). Random-subset value: only the upper bound is proved. The extension
   variance bound does **not** give the matching lower bound (Section 2.4). A partial
   replacement is proved at $k=4$ (Proposition 4).
3. **Transference, pinned and tested.** Any transference statement whose hypotheses are
   one-sided (link, traces, clique-freeness, first-moment contact laws) is false in the
   uniform form "every independent family". The two-label model, before outside edges are
   supplied, contains independent families that sit exactly at the nibble value
   $(1-\frac{am}{m-1})t$, strictly below the budget (Section 3.3). The mechanism: one
   outside hitter does the work of $m/(m-1)$ inside hitters.
4. **Reduction.** A gain follows from a thinned link that is sparser than ambient by the
   factor $\frac{m-1-am}{(m-1)(1-a)}$ (a triangle deficit in the residual $R(A)$), or from
   fair-share containment past total size $t$. The obstruction is the label mechanism.
   A proof must use the outside graph on $A$ jointly with the traces.

## 1. The exact content of L2

**Proposition 1 (exact, any graph).** Fix $v$. Then
$$
 \max_{A}\big(|A|+\alpha(F_A^{(v)})\big)=\max_{J}\big(|J|+\alpha(G[R_v(J)])\big)=\alpha(G-v),
$$
with $A$ over independent sets disjoint from $N[v]$ and $J$ over independent subsets of $N(v)$.

*Proof.* If $J\subseteq F_A$ is independent then $A\cup J$ is independent in $G-v$.
Conversely split an independent $I\not\ni v$ as $J=I\cap N(v)$, $A=I\setminus N(v)$. Then
$A$ is independent and outside $N[v]$, and $J\subseteq F_A$. The middle expression is the
same split read from $J$: $J\subseteq F_A$ iff $A\subseteq R_v(J)$. $\square$

Consequences. (a) $\alpha(F_A)\le t-1-|A|$ for every independent $A$ outside $N[v]$: the
budget line of L2 is exact and needs no hypothesis. (b) For every independent
$J_0\subseteq N(v)$ and a maximum independent $A\subseteq R_v(J_0)$, $\alpha(F_A)\ge|J_0|$.
At a graph where W3 holds, the two-stage nibble (first row of the W3 table) gives
$|J_0|=yt$, $|A|=(1-y-o(1))t$, so this adapted $A$ already has
$\alpha(F_A)\ge(1-a-o(1))t$ with $a=1-y$: **budget equality, far above the nibble value of
$F_A$**. The inequality "nibble $\le\alpha(F_A)\le$ budget" in L2 is therefore not a
two-sided window for adapted $A$. Adapted $A$ start at the top of it, and the only question
is the last $\epsilon t$. (c) The "relative gain $\frac{a}{m-1}/(1-\frac{am}{m-1})$ over the
nibble value" is the right figure only for $A$ chosen without reference to $v$.

**Residual form.** Since $v\in R(A)$, $F_A$ is the link of $v$ in the residual graph
$G_A=G[R(A)]$. At the W3 profile $G_A$ has order $nt^{-ma}$, degree $q=Ut^{-ma}$, link
degree $U't^{-ma}$ and $\alpha(G_A)=(1-a)t$. L2 asks for a link of $G_A$ with a larger
independent set than $G_A$ is allowed to have. For $a<(m-1)/m$ the residual is **not**
locally tree-like: its links have $q$ vertices and internal degree $t^{m-1-ma+o(1)}$. This
is the one structural difference from the late residuals in "The object to exclude".

## 2. The displayed quantities

### 2.1 Density of $F_A$

**Proposition 2 (exact).** For independent $A$,
$\sum_{v\in R(A)}|F_A^{(v)}|=2e(G[R(A)])$.

So "$F_A$ has density $t^{-ma}$ in $H_v$" is equivalent, on average over $v\in R(A)$, to
the two W3 invariants $|R(A)|=nt^{-ma+o(1)}$ and $|R(A)|/\deg R(A)=n/U$. It is not a
statement about a fixed $v$ and an arbitrary $A$: $F_A$ can be empty, and by 1(b) it can
contain a prescribed independent set of size $(1-a)t$.

What the portfolio supplies:

| Claim | Source | Status |
|---|---|---|
| Mean contact count $mL\lvert A\rvert/t$, $L^1$ concentration, every independent $A$ | [Uniform links, statement 2](uniform-links.md#statements) | Draft (rests on biased deletion). Says nothing about zero contacts |
| Zero-contact set of density $t^{-2s+o(1)}$, ambient density, $\alpha=(1-s+o(1))t$ | [Rare contacts (1)](rare-contacts.md#statement), $k=4$ | Draft. Only for a hard-core sample of size $st$ inside one link, $s<1/6$, and only for a subset $B$ of the zero-contact set (a lower bound on its size) |
| That set meets almost every other link in its fair share | [Rare contacts (5) and its proof](rare-contacts.md#what-almost-every-original-edge-sees) | Draft. This is the L2 configuration with $A$ inside a second link $H_x$ and $v$ typical after $A$ |
| Poisson law for contacts, every nibble-built $A$, all $m$ | W3 on the walls page | Heuristic. I found no portfolio proof for $m\ge3$, nor of the profile $\Phi(x)=m(x-x^2/2)$ for $m\ge2$ |

So at $k=4$ the density claim is a draft for $a<1/6$, $A$ hard-core in a second link, $v$
typical, in the lower-bound direction. Otherwise it is a heuristic.

### 2.2 Nibble value and the density window

Write $\kappa=\kappa(A,v)$ for the edge density of $G[F_A]$ divided by the ambient link
density $(m-1)L/t$, and suppose $|F_A|=Ut^{-ma+o(1)}$ with $a<(m-1)/m$.

**Proposition 3.** (i) For $m=2$: $F_A$ is triangle-free, so by Shearer's bound
$\alpha(F_A)\ge(1-o(1))(1-2a)t/\kappa$. (ii) For $m\ge3$ the same holds with $1-2a$
replaced by $1-\frac{am}{m-1}$, *provided* the edge codegrees inside $F_A$ satisfy the
hypothesis of the [two-hit estimate (3)](two-hit.md#independence-estimate) at degree
$\kappa|F_A|(m-1)L/t$. (iii) Hence, with the budget,
$$
 \boxed{\ \kappa\ \ge\ \frac{m-1-am}{(m-1)(1-a)}-o(1)\ }\qquad\text{whenever }\alpha(G)<t,
$$
and a thinned link violating this by a fixed margin (with (ii)'s proviso) is a
contradiction.

*Proof.* (i) The mean degree of $F_A$ is $d=\kappa|F_A|L/t=t^{1-2a+o(1)}$ when
$\kappa=t^{o(1)}$, and $\alpha\ge(1-o(1))|F_A|\log d/d$. For larger $\kappa$ the claim is
weaker than $\alpha\ge0$ to leading order. (ii) is the same computation with
$\log d=(m-1-am+o(1))L$. (iii) Combine with $\alpha(F_A)\le(1-a)t$. $\square$

So the L2 lower bound $t(1-\frac{am}{m-1})$ is correct exactly when $\kappa\le1+o(1)$. This
holds for $A$ oblivious to $v$ by the first-moment count below, and is not guaranteed for
adapted $A$. The cap permits $\kappa$ anywhere in $[\frac{m-1-am}{(m-1)(1-a)},\infty)$.
The value $\kappa=1$ is not forced by any portfolio statement: for the reversed
configuration, rare contacts records that the common neighbours *inside* the sample are
known only to the exponent ("leaving the leading factor undetermined").

*Why $\kappa=1$ for oblivious $A$ (heuristic).* A uniform hitter $u$ kills a triangle
$vxy$ with probability $|N(v)\cup N(x)\cup N(y)|/n=(3U-O(U'))/n$. The correction to
independence over $at$ hitters is $\exp(O(atU'/n))=\exp(O(L^2/t))$, which is negligible.
Adjacent vertices are negatively correlated under one hit (codegree $U'$ on edges against
$U^2/n=\frac{m}{m-1}U'$ on typical pairs), but only at relative size $L/t$ per hitter.

### 2.3 Budget and the comparison

Exact by Proposition 1. The comparison $(1-a)<2(1-\frac{am}{m-1})$ iff $a<\frac{m-1}{m+1}$
is correct. The random value is $t$ for $a\le\frac{m-1}{2m}$. The count exponent in L5 is
consistent: with
$\Psi(x,y)=m(x-\tfrac{x^2}2)+(m-1)(y-\tfrac{y^2}2)-mxy$ the heuristic number of pairs
$(A,J)$, $|A|=xt$, $|J|=yt$, $A\cup J$ independent, is $e^{\Psi tL}$ for $x+y\le1$. It
is the same from either side: $i_{xt}(G)$ times the nibble count in $F_A$, or
$i_{yt}(H_v)$ times the profile of $R(J)$. $\Psi(a,1-a)-m(a-a^2/2)=(1-a)(m-1-a(m+1))/2$,
as on the walls page. Note $\Psi(x,1-x)=\frac{m-1}2+\frac{x^2}2>0$ on the whole cut-off
line. Status: heuristic for all $m$ (needs the profile of $G$ and of $R(J)$).

### 2.4 The random-subset value and the second moment

Let $W\subseteq V(H_v)$ keep each vertex with probability $p=t^{-\beta}$ ($\beta=ma$), and
let $N_x$ count independent $xt$-sets in $W$.

*Upper bound.* $\mathbb EN_x=i_{xt}(H_v)p^{xt}$. For $m=2$ the link is triangle-free with
$\alpha<t$, and [the coefficient bound (1)](independent-counts.md#main-consequence) gives
$\log i_{xt}\le(x-x^2/2+o(1))tL$ with no order hypothesis. Hence
$\alpha(H_v[W])\le(\min\{2(1-\beta),1\}+o(1))t$ with high probability. **Proved at $k=4$**
(given that draft). For $k\ge5$ it needs an upper count for $K_{k-1}$-free graphs with
$\alpha<t$, which I did not find in the portfolio.

*Lower bound. What the extension variance bound is.*
[Fixed-size residuals (6)](fixed-size-residuals.md#variance-across-ranks) says
$\sum_j\log(1+\operatorname{Var}_jX_j/R_j^2)=o(L)$, where $X_j$ is the number of
**one-vertex** extensions of a **uniform** independent $j$-set of a **triangle-free**
graph with the parabolic profile. The second moment of $N_x$ needs something else:
$$
 \mathbb EN_x^2=\sum_{y}P_y\,p^{(2x-y)t},\qquad
 P_y=\#\{(I_1,I_2):|I_1\cap I_2|=yt\}\le\sum_{|K|=yt}\operatorname{ext}(K)^2,
$$
where $\operatorname{ext}(K)$ counts independent supersets of size $xt$. One needs
$P_y\le i_{xt}^2\,p^{yt}e^{o(tL)}$ for every $0<y\le x$. Since
$\sum_K\operatorname{ext}(K)=\binom{xt}{yt}i_{xt}$, this is a bound on the mean of
$\operatorname{ext}(K)$ under the **completion-weighted (erasure) law** of $K$, on the
scale $e^{o(tL)}$, for a **macroscopic** extension. Bound (6) controls a one-step variance
under the uniform law on the scale $o(L)$ in total. It gives neither: the weighted mean
can be dominated by sets $K$ of uniform probability $e^{-\Theta(tL)}$, about which (6) and
[residual statement (2)](fixed-size-residuals.md#result) (convergence in probability) are
silent. The coefficient page's own open item, the Hellinger affinity
$\mathbb E\sqrt{C_m}/\sqrt{\mathbb EC_m}$ at $m\asymp a/\log a$, is the same gap at a
much shorter range. **So the walls page's "with equality if extension counts concentrate
(the portfolio's extension-variance bound)" is not supported.**

**Proposition 4 (partial replacement, $k=4$).** Let $H$ be triangle-free with $\alpha(H)<t$
and $|H|\sim t^2/L$. Let $0<\beta<1$ and $0<x<1$ with
$$
 \beta<1-\tfrac x2\quad\text{and}\quad\beta\le\tfrac12\big(1+(1-x)^2\big).
$$
Then $\mathbb EN_x^2\le e^{o(tL)}(\mathbb EN_x)^2$, so
$\Pr\big(\alpha(H[W])\ge xt\big)\ge e^{-o(tL)}$. In particular this holds for every $x<1$
when $\beta\le1/2$, and for $x<1-\sqrt{2\beta-1}$ when $\beta>1/2$. That threshold is at
least the nibble value $1-\beta$, with equality only as $\beta\to1$.

*Proof.* For independent $K$ with $|K|=yt$, the residual $H-N[K]$ is triangle-free with
independence at most $r=(1-y)t$ and order at most $t^2$. By
[the upper count (7)](independent-counts.md#upper-bound-by-reducing-the-independence-cap)
with $l=(x-y)t\le r$, **every** $K$ has
$\log\operatorname{ext}(K)\le\big((x-y)-\frac{(x-y)^2}{2(1-y)}+o(1)\big)tL$. Then
$P_y\le\max_K\operatorname{ext}(K)\cdot\binom{xt}{yt}i_{xt}$. With $h(x)=x-x^2/2$ and the
profile $\log i_{xt}=(h(x)+o(1))tL$ at this order, the requirement
$P_yp^{-yt}\le i_{xt}^2e^{o(tL)}$ reads
$$
 \beta y\le h(x)-(x-y)+\frac{(x-y)^2}{2(1-y)}=y\,\frac{(1-x)^2+1-y}{2(1-y)} .
$$
The right side divided by $y$ is $\frac12+\frac{(1-x)^2}{2(1-y)}$, increasing in $y$, so
the binding case is $y\to0$. The first condition makes $\mathbb EN_x\ge e^{\Omega(tL)}$,
which covers the diagonal term. There are $O(t)$ values of $y$. Paley–Zygmund finishes.
$\square$

Limits of Proposition 4. (a) The probability is $e^{-o(tL)}$, not $1-o(1)$. Talagrand's
inequality upgrades a probability $e^{-\epsilon tL}$ only at a cost $O(t\sqrt{\epsilon L})$
in the size, so "with high probability" needs the second-moment ratio to $e^{o(t)}$, finer
than the profile is known. (b) It does not reach the first-moment line for
$1/2<\beta<1$. (c) It is about a uniformly random subset of the link, the comparator on
the walls page. It is **not** about $F_{A'}$ for a uniformly random family $A'$ of outside
vertices, where the corresponding first moment is $\sum_J\rho(J)^{at}$,
$\rho(J)=|R_v(J)|/n$, and the second moment needs $\rho(J\cup J')$: a joint statement
about two independent sets of one link, not in the portfolio. (d) Triangle-free links only.

## 3. Transference

### 3.1 The statement

Three hitting laws must be kept apart: (i) a random subset $W$ of $H_v$; (ii) $F_{A'}$ for
$A'$ a uniform $at$-subset of the outside vertices; (iii) $F_A$ for independent $A$.

Data: the link $H=H_v$ on $X$, the outside graph $Q=G-N[v]$ on $Y$, traces
$T_u=N(u)\cap X$. Hypotheses that the ceiling forces (drafts, via uniform links) and that
do not mention $\alpha(G)$:

* (H1) $H$ is $K_{k-1}$-free with $\alpha(H)<t$ and $|X|\sim s_{m-1}$.
* (H2) $G[X\cup Y]$ is $K_k$-free. At $k=4$: every trace is triangle-free, traces of
  adjacent outside vertices meet in an independent set, and no trace contains an edge
  together with a common neighbour.
* (H3) First-moment contact laws: for every $B\subseteq X$ fixed before $u$,
  $|T_u\cap B|\approx(mL/t)|B|$ and the degrees into $T_u\cap B$ are as in
  [shared-root (1)](shared-root-tests.md#one-fixed-side-and-one-arbitrary-side). Typical
  $|T_u|\sim(mL/t)s_{m-1}$.
* (H4) Two-sided: $Q$ has uniform density $mL/t$, and adjacent outside vertices have the
  reduced trace overlaps ($2L$ against $4L$ at $k=4$).

**Target T (fair share).** For independent $A\subseteq Y$ with $|A|=at$ and all $y\le1$,
$$
 i_{yt}(F_A)\ \ge\ e^{-o(tL)}\,i_{yt}(H)\,t^{-may\,t}.
$$
Equivalently, by Proposition 1's symmetry and averaging, for independent $J\subseteq X$
with $|J|=yt$, $R_v(J)$ contains at least $\rho(J)^{at}e^{-o(tL)}i_{at}(Q)$ independent
$at$-sets. **T-uniform** asks this of every independent $A$. **T-some** asks it of one $A$
per typical $v$. For $a<\frac{m-1}{m+1}$ and $y=1-a+\epsilon$ the right side is at least
one (given the link profile), so either form contradicts $\alpha<t$.

At the W3 profile, T holds for typical $A$ exactly for $y\le1-a$: there
$i_{at}(R(J))/i_{at}(G)=e^{-(may+o(1))tL}=\rho(J)^{at}$, and beyond $y=1-a$ the left side
is zero. For $y<1-a$, T is the nibble count in $R(J)$ and uses only its ambient density.
So T is the statement that the nibble count in a residual continues past the tower bound.
It is the cut-off profile again, read from the link.

### 3.2 Controls

| Control | Hypotheses | Conclusion | Reading |
|---|---|---|---|
| Disjoint copies of a ceiling graph ($c$ copies, $t=ct_0$) | H1, H2 hold. **H3 fails** (traces from other copies are empty), order is $c^{-m}$ of the ceiling | **Fails** for $A$ inside $v$'s copy against a random family | H3 is necessary: where independent sets can concentrate on the large traces they out-hit random families |
| [Words on ordered flags](flag-link-cuts.md#a-construction-matching-the-three-intersection-scales), $k=4$ | H2, H3-type counts, H4 densities hold. **H1 fails**: a coordinate class meets $H_v$ in $\sim U/q\gg t$ points | Holds with room: for $A$ inside a coordinate class $(c,\ell)$, $\ell\ne w_v(c)$, $F_A\supseteq H_v\cap(c,\ell)$ whatever $\lvert A\rvert$ is | Counts, ceilings and macroscopic uniformity do not produce alignment. Independent families there are *anti*-aligned. Alignment comes only from the cap |
| [Spherical](spherical-links.md), [label](label-links.md) graphs, growing $m$ | Extension profile and cut densities hold. $\alpha>t$ through hidden or colour classes | Not violated | Same reading. They do not test fixed $m$ |
| [Two labels](shared-root-tests.md#how-much-adaptation-is-possible-at-one-root), $k=4$, outside edges not yet supplied | **H1 (conditional on a ceiling triangle-free graph), H2, H3 all hold.** H4 is void | **T-uniform fails** | Next subsection |

### 3.3 The two-label control: independent families at the nibble value

Let $H$ be triangle-free at its ceiling, and give each outside vertex $u$ two uniform
labels $a_u,b_u\in V(H)$ with $T_u=N_H(a_u)\cup N_H(b_u)$, as in the shared-root note.
With no outside edges the graph is $K_4$-free and satisfies the trace sizes, vertex, edge
and pair multiplicities and (H3) uniformly in $B$ (that note, first three bullets).

For any family $A$ with label set $\Lambda_A$, $F_A=V(H)\setminus N_H(\Lambda_A)$. Hence,
by the cap **inside $H$ alone**,
$$
 \alpha(F_A)\le\alpha(H)-\alpha(H[\Lambda_A]) .
$$
Take an independent $\Lambda\subseteq V(H)$ with $|\Lambda|=\lambda t$. About $\lambda^2t/2$
outside vertices have both labels in $\Lambda$, and they form a random multigraph of mean
degree $\lambda$ on $\Lambda$. For small $\lambda$ a matching in it uses all but an
$O(\lambda)$ fraction of them, so there is a family $A$ with $|A|=at$,
$a=(1-O(\lambda))\lambda^2/2$, and $2at$ distinct labels forming an independent set of
$H$. Every family is independent in this control. For this one
$$
 \alpha(F_A)\le(1-2a)t=\Big(1-\frac{am}{m-1}\Big)t\quad(m=2):
$$
**the nibble value, a fixed factor below the budget $(1-a)t$.** A uniformly random family
of the same size has $\mathbb E\alpha(F_{A'})\ge(1-2a-o(1))t$ (Shearer and convexity, using
$\mathbb Ee(F_{A'})\approx t^{-4a}e(H)$ and near-regularity of $H$), and at most the
first-moment value. So in this control independent families can be exactly as efficient as
the nibble predicts and no less efficient. If random families reach their first-moment
value (unproved, see 2.4(c)) this is a strict violation of T-uniform by the full factor
$\min\{2,\frac1{1-2a}\}$. Even without that, it shows no one-sided hypothesis set can
give $\alpha(F_A)>(1-\frac{am}{m-1})t$ for every independent $A$, let alone the budget.

**The mechanism.** An outside vertex deletes a fraction $mL/t$ of the link and a link
vertex deletes $(m-1)L/t$ of it. A family of $at$ outside vertices whose traces are
together the link-neighbourhood of an independent set of $\frac{m}{m-1}at$ link vertices
has $\alpha(F_A)\le t-\frac{m}{m-1}at$. So **the nibble value of $F_A$ is the fully
aligned value**, and the L2 window $[1-\frac{am}{m-1},\,1-a]$ runs from "outside hitters
act as $\frac m{m-1}$ inside hitters each" to "outside hitters act as one each". This also
corrects the walls page's remark that L2 has no analogue at $k=3$: inside a triangle-free
ceiling graph, independent sets $\Lambda$ against random sets $\Lambda'$ is the same
question with nibble value equal to budget, and the label model maps L2 at $k=4$ onto it.

**What a completion would have to do.** In a completion at the ceiling the cap gives
$|A|+\alpha(H-N_H(\Lambda_A))<t$ for every $Q$-independent $A$, so a gain needs a
$Q$-independent $A$ with $\alpha(H[\Lambda_A])\le(a-\epsilon)t$ on $2at$ labels: label
sets of independent outside families must have independence ratio below $1/2$ in $H$. The
only link between $Q$ and labels the portfolio forces is
[shared-root (8)–(9)](shared-root-tests.md#what-changes-on-edges-outside-the-link):
outside edges need label codegrees summing to $L$ instead of $2L$. That constrains
codegrees of labels, not adjacency of labels, and does not decide the ratio.

## 4. Attempts at a proof

*Adaptive $A$ in a common neighbourhood of an edge $xy$ of $H_v$ ($k=4$).* Then
$A\cup\{v\}\subseteq N(x)\cap N(y)$, so $A$ and $v$ lie in the triangle-free link $H_x$
and $N(v)\cap N(x)$ is hit by $A$ at the inside rate $L/t$, not $2L/t$. This is the second
row of the W3 table. I get no inequality beyond it.

*$A$ in a second link $H_x$.* This is the rare-contacts configuration with roles reversed
(Section 2.1). Its outputs are the density of $F_A$ and the forced ambient density of the
*whole* zero-contact set. Both are balanced. The density of the piece $F_A$ of that set
inside $H_v$ is the undetermined leading factor $\kappa$.

*Clique-freeness and trace overlaps ($k=4$).* For adjacent $u,u'$,
$T_u\cap T_{u'}\subseteq N(u)\cap N(u')$ is independent, of typical size $2L$. For
non-adjacent it is $4L$ and unconstrained. An independent family therefore has the same
pairwise overlaps as a random one up to relative $O(L/t)$, and inclusion–exclusion to any
bounded depth cannot separate them. The separation in 3.3 lives in which *independent
sets of $H$* the traces cover, invisible to overlap counts.

*Pair counts at total size just above $t$.* By Proposition 1 the count of pairs $(A,J)$
at sizes $(a,1-a+\epsilon)t$ is the number of independent $(1+\epsilon)t$-sets with
$(1-a+\epsilon)t$ points in $N(v)$. Summed over $v$ it is
$\sum_I\#\{v:|N(v)\cap I|=(1-a+\epsilon)t\}$, a large-deviation contact count of single
independent sets: W3-type. A lower bound not of that type would be the second moment over
random families in 2.4(c). I could not prove it. By 3.3 it would in any case still need a
transfer step that uses $Q$.

**Proved here:** Propositions 1–4. None is a gain.

## 5. Reduction

**Sufficient additional hypotheses** (each contradicts $\alpha<t$ for the family where it
holds on a positive fraction of $v$; no numerical coefficient is claimed).

* (S1) *Sparse thinned link.* An independent $A$, $|A|=at$, $a<\frac{m-1}m$, and $v$ with
  $|F_A|\ge Ut^{-ma-o(1)}$ and $\kappa\le\frac{m-1-am}{(m-1)(1-a)}-\epsilon$ (for $m\ge3$
  also the codegree proviso of Proposition 3). By Proposition 2 and
  $\sum_{v\in R(A)}e(F_A^{(v)})=3\,\#K_3(G[R(A)])$, the averaged form is: **$G[R(A)]$ is
  nearly regular and has at most $\frac{m-1-am}{(m-1)(1-a)}-\epsilon$ times the ambient
  number of triangles.** This is the weakest hypothesis I found. It is a statement about
  edges both of whose ends miss $A$ inside a common link, hence about three contact sets
  at once. The threshold factor tends to $1$ as $a\to0$ and to $0$ as $a\to\frac{m-1}m$.
* (S2) *Fair share past the cut* (Target T) for one $a<\frac{m-1}{m+1}$ and one class of
  $A$ realised at the ceiling.
* (S3) *Label form ($k=4$, exact two-label representation).* A $Q$-independent family whose
  $2at$ labels span independence at most $(a-\epsilon)t$ in $H$.

**Obstruction.** The two-label control of 3.3, conditional on triangle-free ceiling graphs
existing: all one-sided hypotheses hold and independent families sit at the nibble value.
It is not a counterexample to S1–S3, since it has no outside graph, and the portfolio's
completions ([many marked links](coordinated-exchanges.md#many-marked-links-can-coexist),
octahedral patterns) have too small an order. The obstruction is to the *method*: a proof
of L2 cannot be a transference from random to independent families through properties of
the link and the traces alone. It must use how $Q$-independence constrains the traces,
which at the ceiling is exactly where the cap enters.

## 6. Corrections to the walls page

1. *L2, honest status.* Stronger than "the residual problem again": the existential form
   equals $\alpha(G-v)\ge(1+\epsilon)t$ (Proposition 1). The displayed lower bound
   "nibble in $F_A$" requires $\kappa\le1$ and $a<\frac{m-1}m$. It fails as a description
   of adapted $A$, which reach budget equality.
2. *L2, density.* "$F_A$ has density $t^{-ma}$" holds on average over $v\in R(A)$ and is
   the first W3 invariant of $R(A)$. Portfolio support is rare contacts at $k=4$, $a<1/6$.
3. *"Subsamples saturate … with equality if extension counts concentrate (the portfolio's
   extension-variance bound)".* The cited bound is one-step, uniform-law, triangle-free and
   on the scale $o(L)$. The second moment needs completion-weighted, macroscopic control
   on the scale $e^{o(tL)}$. Not delivered. Proposition 4 gives a partial statement at
   $k=4$ with probability $e^{-o(tL)}$.
4. *"It has no analogue at $k=3$".* It has: independent against random hitter sets inside
   one triangle-free ceiling graph, with nibble value equal to budget.
5. *L2, target.* "Traces of an independent family cannot be more aligned … than traces of
   a random family" is false under one-sided hypotheses (3.3).
6. *L5.* The exponent $c$ and $\Psi$ agree. "Mean over $A$" rests on the general-$m$
   profile, a heuristic here.
7. Checked and found consistent: the comparison threshold $\frac{m-1}{m+1}$, the relative
   gain formula for oblivious $A$, and the L4 identities ($\operatorname{tr}A^3=nUU'$,
   $U^3=\frac m{m-1}nUU'$, the bound on $\lambda_{\min}$, the Hoffman value $U/m$).

## Next lemmas

* **Triangle count of $G[R(A)]$ at the ceiling** for hard-core $A$ in a second link
  ($k=4$): is the leading factor forced to be ambient? Rare contacts stops at the
  exponent. A forced value below $\frac{1-2a}{1-a}$ is S1. A forced value of $1$ closes
  S1 for that class.
* **Pair decoupling in one link:** $|R(J)\cap R(J')|$ against $|R(J)||R(J')|/n$ for two
  independent sets of $H_v$ under the completion-weighted law. This decides the random
  family value in 2.4(c).
* **Independence ratio of label sets** of outside independent families in the two-label
  model with the codegree constraint (9). This decides S3 in the one model where L2 is
  explicit.
