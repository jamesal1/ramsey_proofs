# Neighborhood deletion with single-vertex discards

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Research draft, 14 December 2026. This modifies the process in [integrated triangle compensation](integrated-triangles.md). A [separate finite Lean proof](../../../off-diagonal/README.md) verifies $R(4,t)\le(1/2+o(1))t^3/\log^2 t$ without an external clique-free independence input. The general statement below remains a draft. Independent review and priority are open.

## Statement

The [finite proof](discard-finite.md) derives (1) with an explicit error using only finite distributions, the same triangle count and a different stopping condition.

Let $U\to\infty$ and fix $0<\lambda\le1$. Suppose a nonempty finite simple graph has order $n$, average degree at most $U$, and every edge has at most $A\le U^{1-\lambda+o(1)}$ common neighbors. Then

$$
\boxed{\displaystyle
 \alpha(G)\ge (b_*-o(1))\frac{n\log U}{U},
 \qquad b_*=\min\{1,2\lambda\}.} \tag{1}
$$

If additionally every nonempty induced subgraph of sufficiently large average degree $d$ has independence ratio at least $c\log d/d$ for fixed $0<c\le1$ with uniform cutoff, the factor $b_*$ can be replaced by

$$
 b_*+c(1-b_*). \tag{2}
$$

No bound on codegrees of nonedges or on individual residual degrees is assumed. The first part does not require clique avoidance. In the Ramsey application the forbidden clique gives both initial bounds.

**Idea.** At first, edge codegrees are small compared with the current mean degree. A triangle then disappears at roughly three times the mean degree or faster if one discards low-degree vertices to compensate for their missing neighbors. The degree variance pays for that discard in the edge-density derivative. Later a large shared neighborhood may effectively merge two of the three deletion hazards. To keep at least two hazards on average, charge triangles with two large overlaps to their common endpoint. An extra discard rate proportional to the number of triangles at that vertex suffices. Its cost is small as long as normalized triangle density is small.

## Process and exact derivatives

Use physical time $s$. In the random remainder $H$ write $N=\mathbb E|H|$, $M=2\mathbb E e(H)$, $T=\mathbb E\,\#K_3(H)$ and

$$
 \langle g\rangle=\frac{\mathbb E\sum_{v\in H}g_v}{N},\quad
 q=M/N,\quad f=n/N,\quad P=6T/N,\quad
 X_v=d_v-q,\quad V=\langle X^2\rangle.
$$

Here $d_v$ is current degree. For each current edge write $c_{uv}$ for its current codegree. Put $R_v=\sum_{u\sim v}c_{uv}$, twice the number of triangles at $v$, so $\langle R\rangle=P$. Fix $0<\epsilon<1/2$ and $K=2/\epsilon^2$. While $q>0$ use these transitions at each current vertex.

- At rate one, **select** $v$ and remove its closed neighborhood.
- At rate $h_v=(q-d_v)_++K R_v/q$, **discard** just $v$ without selecting it.

The value $q$ is deterministic and common to all outcomes. For existence, take the finite forward equations on induced vertex subsets with $q=M/N$ computed from their probability vector. The right side is locally Lipschitz for $N,q>0$, preserves total mass and has nonnegative inflow at every zero coordinate. Thus a probability solution exists and continues while $N,q$ stay bounded away from zero on bounded time intervals. The resulting deterministic rates define an ordinary time-dependent deletion chain with this law. Selected vertices are independent and can be combined with any independent set in the remainder.

Dots denote derivatives in $s$. A vertex disappears at rate $1+d_v+h_v$. An edge $uv$ disappears at rate $d_u+d_v-c_{uv}+h_u+h_v$. Consequently

$$
 \dot N=-N(1+q+\langle h\rangle),\qquad
 \dot M=N(-2\langle d^2\rangle+P-2\langle dh\rangle).
$$

The density quantity is $f q=nM/N^2$. Differentiating gives

$$
\begin{aligned}
 \frac{d(f q)}{ds}
 &= f(2q+P-2V-2\langle Xh\rangle)\\
 &= f\left(2q+P-2\langle X_+^2\rangle
                 -\frac{2K}{q}\langle XR\rangle\right)\\
 &\le f\left(2q+(1+2K)P-2\langle X_+^2\rangle\right).
\end{aligned} \tag{3}
$$

Indeed $X(-X)_+=-(-X)_+^2$ and $X\ge-q$. Also $\langle X\rangle=0$, so

$$
 \langle h\rangle=\langle X_+\rangle+KP/q
 \le\sqrt{\langle X_+^2\rangle}+KP/q. \tag{4}
$$

Thus the positive part of the variance still controls the mean discard rate.

## Two bounds on triangle loss

For a current triangle $abc$, the selection hazard is the size of the union of its three closed neighborhoods. This is at least $\sum d_v-\sum c_{uv}$ over its vertices and edges. Indeed, each closed pair intersection has size $c_{uv}+2$ and the triple intersection contains at least the three endpoints. Adding just the first discard term gives hazard at least

$$
 \sum_{v\in abc}\max(q,d_v)-\sum_{uv\in E(abc)}c_{uv}.
$$

This proves the first of two bounds in physical time.

$$
 \boxed{\displaystyle -\dot T\ge(3q-3A)T,\qquad
                   -\dot T\ge(2-2\epsilon)qT.} \tag{5}
$$

For the second, fix an outcome. Call an edge heavy if $c_{uv}>\epsilon q$. If a triangle has at most one heavy edge, subtract its largest codegree from one incident endpoint's $\max(q,d_v)$. The result is nonnegative, leaving two terms at least $q$ and two subtractions at most $\epsilon q$.

Every other triangle contains a pair of heavy edges meeting at some $v$. There are at most $R_v/(\epsilon q)$ heavy edges at $v$, and such a pair determines at most one triangle. The number of exceptional triangles is at most $\sum_v R_v^2/(2\epsilon^2q^2)$. Using only nonnegative hazard for them leaves a shortfall at most $2q$ per exceptional triangle. The extra discard hazard summed over **all** triangles in the outcome is

$$
 \sum_v\frac{K R_v}{q}\frac{R_v}{2}
 =\frac{1}{\epsilon^2 q}\sum_v R_v^2 .
$$

This covers the entire shortfall. Average over outcomes to prove (5). No independence of survival events is used.

## Continuing through the second interval

Let $L=\log U$ and fix $0<b<b_*$. Choose $\epsilon$ sufficiently small that

$$
 0<\epsilon<\min(\lambda,1-b,1/2),\qquad
 (1+2\epsilon)(b-\lambda+\epsilon)_+<\lambda .
$$

Such a choice exists since $b<2\lambda$. Use time $x=\int_0^s q(u)\,du$, with primes now denoting $x$ derivatives. Define

$$
 y=fq/U,\qquad z=f^2P/U^2=\frac{6 f^3 T}{n U^2},
 \qquad v=\frac{\langle X_+^2\rangle}{q^2},\qquad w=\log f-x .
$$

Initially $y\le1$, $w=0$, and $z\le A/U\le U^{-\lambda+o(1)}$ by $P\le Aq$. Equations (3)–(5) give

$$
\begin{aligned}
 (\log y)'&\le 2/q+(1+2K)z/y^2-2v,\\
 0\le w'&\le 1/q+\sqrt v+Kz/y^2,\\
 (\log z)'&\le 3w'+\min\{3A/q,1+2\epsilon\}.
\end{aligned} \tag{6}
$$

Here $z/y^2=P/q^2$ and $w'=(1+\langle h\rangle)/q$. The last line uses $z\propto f^3T$. If initially triangle-free, put $z=0$ throughout and omit that line. Otherwise the no-transition path has positive probability on every finite interval with bounded rates.

Stop at $x=bL$ or the first of the following events, including at time zero.

$$
 y\le L^{-2},\qquad w\ge\epsilon L/2,\qquad z\ge L^{-10}.
$$

Up to the first event, unless $y$ is initially too small,

$$
 q=yU/f\ge L^{-2}U^{1-b-\epsilon/2},\qquad z/y^2\le L^{-6}.
$$

These bounds ensure continuation to a stopping point. For fixed $U$, $N\ge n U^{-b-\epsilon/2}$ and physical time is bounded by $bL$ divided by the lower bound for $q$.

Integrate the first line of (6). Since $L^{-2}\le y$ and $y(0)\le1$,

$$
 y\le1+o(1),\qquad \int_0^x v\,du\le\log L+o(1).
$$

Cauchy in the second line gives $w\le O(\sqrt{L\log L})=o(L)$ uniformly. Thus the $w$ event cannot be first.

Until $x=(\lambda-\epsilon)L$ or stopping, $A/q\le U^{-\epsilon/2+o(1)}$ by $q\ge L^{-2} U e^{-x-\epsilon L/2}$. Use the first hazard bound there and the second thereafter. The last line of (6) yields, uniformly through stopping,

$$
 z\le \exp\left\{\left[-\lambda+(1+2\epsilon)(b-\lambda+\epsilon)_++o(1)\right]L\right\}.
$$

The exponent has a fixed negative coefficient. Thus the $z$ event also cannot be first. All errors here allow $b,\epsilon$ fixed before taking the limit.

## Independence at stopping

At a small-$y$ stop, the random-order bound on each remainder and Jensen weighted by order give

$$
 \alpha(G)\ge \mathbb E\alpha(H)\ge \frac{N}{1+q}
 =\frac{n}{f+Uy}\ge(1-o(1))\frac{nL^2}{U}.
$$

This also works at time zero, including $q=0$. We used $f\le U^{b+\epsilon/2}=o(U/L^2)$.

Otherwise the expected number of selections is

$$
 \int N\,ds=\frac nU\int_0^{bL}\frac{dx}{y(x)}
 \ge (b-o(1))\frac{nL}{U}.
$$

Let $b\uparrow b_*$ after taking the limit. This proves (1).

For (2), use the [convex continuation](independence-transfer-check.md#application-and-input-check) of $c\log d/d$ on the remainder. At $x=bL$, $f=U^{b+o(1)}$ and $q=U^{1-b+o(1)}$ by the two bounds on $y$. Jensen adds at least

$$
 \frac{n}{U}\frac{c\log q}{y}\ge(c(1-b)-o(1))\frac{nL}U
$$

to the expected selections. This proves (2) by the same limit. Empty remainders have zero weight in each Jensen step.

## Ramsey consequences

Let $G$ be $K_4$-free, $\alpha<t$. Each neighborhood is triangle-free, so by [Shearer's bound](https://doi.org/10.1016/0012-365X(83)90273-X) one may use $U\sim t^2/\log t$ as a maximum degree ceiling. Alternatively (1) with $\lambda=1$, $U=t$ and $A=0$ proves this triangle-free input directly. Each edge has an independent common neighborhood, so $A=t-1=U^{1/2+o(1)}$. Apply (1) with $\lambda=1/2$. Since $\log U\sim2\log t$,

$$
 t>\alpha(G)\ge(2-o(1))\frac{n\log^2t}{t^2},\qquad
 \boxed{\displaystyle R(4,t)\le(1/2+o(1))\,\frac{t^3}{\log^2t}.}
$$

The proof never needs a near-extremal link assumption. It changes the process, so it leaves the corresponding survival question for unmodified deletion open.

For fixed $k\ge4$, take $U=(C_{k-1}+\delta)t^{k-2}/(\log t)^{k-3}$ for any fixed $\delta>0$ with $C_{k-1}$ an upper coefficient. The binomial recursion on common neighborhoods gives $A=O_k(t^{k-3})$ (use $A=t-1$ at four). Thus $\lambda=1/(k-2)$. Equations (1) and (2), respectively without and with a clique-free independence coefficient $c_k$, give after $\delta\downarrow0$

$$
 C_3=1,\qquad C_k=\frac{C_{k-1}}{2+(k-4)c_k}.
$$

One can take $c_k=0$ throughout and obtain $C_k=2^{-(k-3)}$. The same calculation at $U=R(k-1,t)=t^{k-2+o(1)}$ gives the normalized comparison in both directions. This last choice uses the known polynomial exponents.

## Checks and scope

Exact generator check recomputes order, edges and triangles after each possible event, using rational arithmetic on seven controls and 100 mixtures, each at three thresholds. The VM run `r4_discard_check_1214` passed 321 checks, 294 with triangles. The controls include a book, complete tripartite graphs, a clique, a wheel, a star and a cycle. They check pooled normalization, (3), (4) and (5). The continuation and limiting steps rely on the proof above.

For a scale check, an edgeless graph stops immediately. A large clique has $A$ comparable to $U$ and violates the fixed positive $\lambda$ hypothesis. A book can have a single edge shared by every triangle, so the second hazard estimate deliberately allows the loss of one full endpoint rate. No estimate for growing forbidden clique size or numerical finite Ramsey cell follows from (1).
