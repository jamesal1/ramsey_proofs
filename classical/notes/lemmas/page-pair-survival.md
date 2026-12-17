# The survival of pairs of pages at four and five

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft, 15 December 2026. See the proof flow. This uses the continuous arguments for [four-cycles](four-cycle-variance.md), [adaptive degree targets](adaptive-degree.md) and [the minimum triangle cover](book-cover.md). It has not been independently reviewed or verified in Lean.

## Claim

Let $L=\log t$ and $\kappa=1/40$. The proposed bounds are
$$
 \begin{aligned}
 R(4,t)&\le\frac{t^3}{2L^2}
 \left(1+\frac{41}{80}\frac{\log L}{L}+O(1/L)\right),\\
 R(5,t)&\le\frac{t^4}{6L^3}
 \left(1+\frac{19}{16}\frac{\log L}{L}+O(1/L)\right).
 \end{aligned} \tag{1}
$$
The leading coefficient at five remains $1/6$. The previous draft relative correction was $2+5(\sqrt2-1)^2/24$. The main saving below comes from following the **two different pages** of each pair of triangles through the same edge. If both pages have substantial overlap in their neighborhoods, four-cycle counts in triangle-free links bound their initial number. Otherwise tracking their actual common neighborhood makes simultaneous survival expensive. The last part of the proof also adjusts the late discard rate.

## Setup and induction

Use the real ceilings
$$
 V=\frac{t^2}{L-4},\qquad
 D_4=V,\qquad D_5=\frac{tV}{\log V-\kappa\log\log V-C_4}.
$$
Here $V$ is the [triangle-free order ceiling](../../../off-diagonal/Discard/HitThree.lean), and $C_4$ will be fixed by the four-clique step. At $k=4,5$ write $D_*=D_k$, $H_*=\log D_*$. For $K_k$-free $G$ with $\alpha(G)<t$, the induction hypothesis gives maximum degree at most $D_*$ and edge codegrees at most $t,V$ respectively. For mean degree $U\ge0.9D_*$ put
$$
 H=\log U,\qquad \delta=1-U/D_*,\qquad B_0=UH/t .
$$
The edge cap is at most $B_0$ for large $t$, since $D_*H_*/t$ is asymptotic to $2t$ or $3V/2$, respectively. We will prove
$$
 \boxed{\quad\alpha(G)\ge\frac nU
 \big[H-\kappa\log H-\log(1+H\delta)-O(1)\big].\quad} \tag{2}
$$

Here is how to use (2) **at each step before going to the next**. When $U<0.9D_*$, the [earlier independence bound](book-cover.md#statement-and-ramsey-consequence) at $0.9D_*$ gives $n\le(0.9+o(1))tD_*/H_*$. Otherwise, putting $h=H_*-\kappa\log H_*$, we have
$$
 n\le tD_*\frac{1-\delta}{h-\log(1+H_*\delta)-O(1)} .
$$
Since $\log(1+x)\le x/2+O(1)$ for $x\ge0$, this implies for a sufficiently large fixed $C_k$
$$
 n\le \frac{tD_*}{h-C_k}=:N_k,\qquad
 \delta=O(1-n/N_k+1/L). \tag{3}
$$
Indeed the denominator minus $(1-\delta)(h-C_k)$ is at least $H_*\delta/3$ for large $t$ after choosing $C_k$ to cover the constants. The second bound also holds in the low-degree case by the fixed order gap. This proves $N_4=D_5$ is available at five and gives quantitative mean-degree control inside the vertex links there. Expanding $N_4,N_5$ and allowing one unit for the Ramsey number gives the correction coefficients $(1+\kappa)/2$ and $(1+\kappa)/2+(2+\kappa)/3$ in (1).

## The initial count of pairs with large overlap

For each triangle-free link $J$ of order $l\le V$ in this paragraph put
$$
 S(J)=\sum_{z\ne w\in J}|N_J(z)\cap N_J(w)|^2
$$
with ordered pairs. We use
$$
 S(J)\le C Vt^3(1-l/V+1/L). \tag{4}
$$
For $l<V/2$ use $S(J)\le lt^3$. Otherwise $d$, the mean degree of $J$, is at least $l/t-1$. By the ordinary triangle-free bound $t\ge l(\log d-1)/d$, so $d=\Theta(t)$. To keep the error in (4) at $O(1/L)$ use the [finite comparison](four-cycle-variance.md#finite-comparison) with $Q_0=S(J)/l$ and $\Delta\le t$. Write $F_0(x)=e^x(1+d(e^x-1))$. In that comparison $w(u)\ge c Q_0/t$ for $1/t\le u\le2/t$, by integrating its nonnegative forcing on $[0,1/t]$. Hence $F_0(x)-F(x)\ge c' Q_0 x/t^2$ on $4/t\le x\le1$, by the displayed kernel there. Since $F_0(x)=O(tx)$ on this interval, integrating $1/F-1/F_0\ge(F_0-F)/F_0^2$ gives
$$
 t\ge\alpha(J)\ge l\left(\frac{L-O(1)}t+
                c''\frac{Q_0 L}{t^4}\right).
$$
Here the first term uses the original integral at degree at most $t$. Rearranging gives (4).

At four sum (4) over vertex links. At five sum over edge links. The respective bounds for the total are
$$
 O\big(n Vt^3(\delta+1/L)\big),\qquad
 O\big(n D_* Vt^3(\delta+1/L)\big). \tag{5}
$$
At four this just averages the link orders. At five apply (3) at four to $G[N(x)]$ of order $d_x$. If $d_x>0$ its mean degree is the average of the edge codegrees $c_{xy}$ over $y\in N(x)$. Thus $\sum_{y\sim x}(1-c_{xy}/V)\le C d_x(1-d_x/D_*+1/L)$. Sum and use $d_x\le D_*$.

A book with two ordered pages consists of an unordered edge $ij$ and distinct $z,w$ adjacent to both $i,j$. Write $l_{zw}=|N(z)\cap N(w)|$ in the initial graph, $J_{zw}=G[N(z)\cap N(w)]$, $m_{zw}=e(J_{zw})$. There are $m_{zw}$ choices of edge given the pages. If $0<d_0<1$ and $\log(1/d_0)=o(L)$, the number with $l_{zw}\ge d_0 U$ is at most
$$
 O\big(d_0^{-2}(\delta+1/L)n U B_0 t\big). \tag{6}
$$

At four, $J_{zw}$ is triangle-free of order at least $d_0 U$ and mean degree at least $c d_0t$ by the greedy bound followed by the triangle-free bound. Its contribution to the first sum in (5) is $\sum_{x\in J_{zw}}d_{J_{zw}}(x)^2\ge 2c d_0 t m_{zw}$ by [recounting the pairs](shared-neighborhoods.md#counting-the-same-overlaps-in-two-directions).

At five, $J_{zw}$ is $K_4$-free. Its mean degree $d$ is at least $c d_0 V$. Indeed, at a proposed ceiling $|J_{zw}|L/t=t^{2+o(1)}$ and with edge cap $t$, the [discard bound](discard-deletion.md#statement) would give independence at least $(2-o(1))t$. In this graph the mean edge codegree is at least $c' d_0t$. To see this, sum twice the edge counts in the triangle-free vertex links of degrees $k_x\ge d/2$. Each contributes at least $c k_x^2 L/t$ by the greedy bound and triangle-free estimate since $k_x\ge t^{2-o(1)}$. These vertices carry at least half the sum of degrees. Dividing by the total degree yields the claim. Now the contribution of the ordered pair $z,w$ to the second sum in (5) is exactly
$$
 \sum_{ij\in E(J_{zw})}|N_{J_{zw}}(i)\cap N_{J_{zw}}(j)|^2
 \ge (c'd_0 t)^2 m_{zw}.
$$
This proves (6) in both cases. No assumption of independence of the pages is used.

## The process and two times

Use the [book-cover process and notation](book-cover.md#common-setup), with $s(0)=X=H-\kappa\log H-\log(1+H\delta)-C$, where $C$ is sufficiently large. To specify the changes precisely, $N,M,T$ are the expected remaining order, twice expected edge count and expected triangle count. Brackets average the expected sum over vertices by dividing by $N$. Use
$$
 F(0)=U,\quad q=FN/n,\quad P=1/q,\quad v=s+100,\quad \eta=v^{-4},
 \qquad y=M/(Nq),\quad z=6T/(Nq^2).
$$
Select each vertex at rate $P$ and remove its closed neighborhood. For current $r_i=d_i/q$ and $R_i$ twice the number of triangles at $i$, discard $i$ alone at rate $h(r_i)+K R_i/q^2$. Put $D=\langle r+h\rangle$, $b=P+Kz$, and
$$
 E=\min\{1,2\langle(r-1)(r+h(r)-1-\beta/2)\rangle\},
 \qquad F'/F=\eta-E,\qquad s'=-1+s(\eta-E).
$$
Use the following rates with $Q=t/H$.
$$
\begin{array}{c|ccc}
 &\beta&h(r)&K\\ \hline
 q>Q &0&(1-r)_+&H^{10}\\
 q\le Q&1/(24v)&\max\{0,(1+\beta-r)/2,3/4-r\}&8192
\end{array}
$$
The change in the centering of $E$ preserves nonnegativity since $r+h$ is nondecreasing and takes value $1+\beta/2$ at one. At $y=1$ the centering cancels. Thus the [same differential inequalities](book-cover.md#common-setup) and stopping rules give
$$
 -N'/N=D+b,\quad \rho=(\log P)'=D+b+E-\eta,\quad
 y\le1,\qquad 1/2<\rho<4.
$$
Explicitly stop at $s=0$, at $z=H^{-30}$ before the switch $\tau$ defined by $q=Q$, or at $\max(P,z)=v^{-10}$ after it. At $y=1$ one has $y'\le z+2b-\eta<0$. The rates have the same finite-state existence argument, and $(s/F)'=-1/F$ pays for $nX/U$ selections if $s$ reaches zero. The [scalar estimates](book-cover.md#common-setup) apply, in particular $\int E=O(\log H)$, $\int(b+s\eta+v^{-2})=O(1)$ and $x\le X+O(1)$. Before $\tau$ write $D=1+a$, $0\le a\le\sqrt E$. Consequently $\log P=-H+x+o(H)$ and $\rho\ge1-\eta$ there.

Set
$$
 \sigma=\log(B_0 H/t),\qquad T_*=\frac{nUB_0}{6}.
$$
At four $\sigma=\log H+O(1)$ and at five $\sigma=L+O(1)$. Up to $\sigma$ or an earlier stop, $P\le t^{-2+o(1)}$, so the switch cannot have occurred yet. Put
$$
 A=\int_0^\sigma(a+b+E)\,dx=O(\sqrt{H\log H})=o(H)
$$
when this time is reached. The quantities $A$ and all degree targets are deterministic functions of the evolving probability law.

## Tracking all pairs and counting surviving books

For every original pair $z,w$, including nonedges, track the number of surviving vertices of its initial common neighborhood, even after either root is removed. Use the barrier
$$
 B_{zw}(x)=C_0\max(l_{zw}e^{-x},tH^2),\qquad C_0=10^8 .
$$
Up to $\sigma$, except for paths of probability at most $e^{-40H}$, no count exceeds its barrier. Here is the check needed to extend the [stopped power argument](two-hit.md#keeping-the-edge-cap-until-the-final-interval). Before the first crossing all current **edge** codegrees are bounded by $B=C_0\max(B_0e^{-x},tH^2)$, with $BP\le t^{-1+o(1)}$. The [two-hit bound](two-hit.md#two-random-hits) on the monitored set needs only that edge cap and $\alpha\le t$. During the moving part of its own barrier, for a count at least half that barrier, the mean hit fraction is at most
$$
 \frac{\sqrt{2/C_0}}H e^{-(x_{zw}-x)/2}+t^{-1/4+o(1)},
 \qquad x_{zw}=\log(l_{zw}/(tH^2)).
$$
A constant barrier cannot be crossed. Stop each moving ratio also at its own freezing time. Vertex loss rate is at least one, so the same power $\lceil100H\rceil$ works, with integrated bound times the power below $1/10$. There are at most $n^2\le e^{4H}$ ratios by the greedy order bound. This proves the stated exception estimate. A crossing here is just an event for analysis, with no change in the actual rates.

On paths before a crossing the hazard of a triangle is at least $3-3BP$. For an original book on $ij,z,w$ the hazard that one of its four vertices disappears is at least
$$
 4-\min(1,B_{zw}(x)P)-5(B+2)P. \tag{7}
$$
Use only open-neighborhood hits and singleton discards. Each individual hazard is still at least one, every adjacent joint hazard is at most $BP$, and the two pages together cost at least $\max(1,2-B_{zw}P)$. Subtract the other five overlaps. This proves (7) even when the four vertices form a clique.

Write $W=\mathbb E\sum_{ij\in E} c_{ij}^2$ for current unordered edges. We claim
$$
 W(\sigma)\le O(1)e^{2A}(1+H\delta)\, Q\, T_* e^{-3\sigma}. \tag{8}
$$
Survival estimates below are on paths not yet crossing. Killing a path at a crossing only decreases the mass, so deterministic hazard lower bounds can be integrated on this stopped law. The omitted contribution is at most $n^4e^{-40H}$. Triangles give $T(x)=O(T_* e^{-3x})$ through $\sigma$, excluding the early stop on $z$ there since $z\le O(H/t)\exp(o(H))$. The diagonal part of $W$ is $3T$. For the ordered distinct pages put $d_0=e^{-A}/(4C_0)$. We have $P(x)\le e^{x+A}/U$ up to $\sigma$. At five split by $l=l_{zw}$.

* If $l\le d_0 U/H^2$, (7) gives survival $O(e^{-4\sigma})$ since $\sigma=O(H)$. There are at most $3B_0T_*$ such books. Use $B_0e^{-\sigma}=Q$.
* If $d_0 U/H^2< l< d_0 U$, survival is at most $O(e^{-(3+3/4)\sigma})$. There are only $O(e^{2A}H^4 tT_*)$ such books. Indeed for fixed $z$ take the set of such $w$. Two independent uniform draws in $N(z)$ have a common neighborhood in this set of expected order at least $(d_0/(2H^2))^2$ times its size, since $d_z\le D_*\le2U$. Each edge in the set survives with probability at most $(B_0/d_z)^2$ and $d_z\ge d_0 U/H^2$. The random-order bound on the intersection gives expected order at most $t+\sqrt t(B_0/d_z)|\{w\}|$. The latter coefficient is $t^{-1/2+o(1)}$, so there are $O(e^{2A}H^4t)$ choices of $w$. Each pair has at most $D_* B_0/2$ choices of edge, since $J_{zw}$ lies in a vertex link of maximum degree $B_0$. At five $\sigma\sim L$, so the survival saving absorbs the polynomial in $H$.
* If $l\ge d_0 U$, use survival $O(e^{-3\sigma})$ and (6). This costs at most $O(e^{2A}(\delta+1/L)tT_*e^{-3\sigma})$.

At four bypass the split entirely. In (7) use the original order $l$ instead of its barrier. Integrating $\min(1,l e^{x+A}/U)$ to $\sigma$ costs at most $1+\log_+(l e^{\sigma+A}/U)$, with zero cost at $l=0$. Survival is therefore at most
$$
 O(e^{-4\sigma})+O(e^{-3\sigma}e^A l/U).
$$
The initial sum of $l/U$ over ordered books is $O((\delta+1/L)tT_*)$. For $l<U/H$ use the total count. For $l\ge U/H$, the proof of (6) at four gives a contribution at least $c (l/U)t m_{zw}$ to the first sum of (5). This proves (8) at four as well.

## From the second moment to the later switch

On good paths at $\sigma$ label each triangle by the maximum $l$ of its three current edge codegrees. Keep its label until it dies. Here $l\le C_0 t H^2$ and the sum of labels is bounded by the sum of squared codegrees. Use the [weighted triangle comparison](book-cover.md#carrying-the-average-to-the-switch) with $Q$ replacing $t$ in the weight, that is
$$
 f_l(x)=\exp\{g(3l/Q)-g(3lP(x))\},\qquad
 g(u)=\begin{cases}u&u\le1,\\1+\log u&u>1.\end{cases}
$$
Until $\tau$ this lies between one and $O(1+l/Q)=O(H^3)$. By (8) its initial weighted total in expectation is at most $O(e^{2A}(1+H\delta)T_*e^{-3\sigma})$. The weight decreases at relative rate $\rho\min(3lP,1)$. Except for triangles with two edges of codegree above $H^{-2}q$, the hazard without the triangle discard is at least $3-\min(3lP,1)-2H^{-2}$. Counting pairs of such edges bounds the weighted shortfall by $O(H^7)\sum R_i^2/q^2$, paid by the $H^{10}$ discard term. This comparison is made separately on each good path, where all surviving triangles have labels. Since $\rho\ge1-\eta$, the total weighted mass decays at rate at least $3-2H^{-2}-\eta$. The bad paths still cost at most $n^3 e^{-40H}$. Consequently through $\tau$ or an earlier stop,
$$
 z(x)\le O(1)(1+H\delta)e^{2A}\frac Ht
 \exp\left(\int_0^x(3a+2E)\right)
 \qquad (x\ge\sigma). \tag{9}
$$
This uses the logarithmic derivatives of $N,q$ and the bounded integral of $b$. The bound is $\exp(-L+o(H))$, so an early contact with $H^{-30}$ is impossible.

If reached, $\tau\le H-L+\log H+O(1)\le(1-1/5)X$ since $\rho\ge1-\eta$ and $H\sim2L$ or $3L$. Multiply (9) by $1=QP(\tau)=(t/H)e^{-H}\exp\int_0^\tau\rho$. Since $A=\int_0^\sigma(a+b+E)$, the resulting exponent apart from $-H$ is at most $\int_0^\tau(1+6\sqrt E+5E)+O(1)$. Apply the [prefix estimate](book-cover.md#common-setup) to obtain
$$
 z(\tau)\le O(1)(1+H\delta)e^{-H+X-s(\tau)},\qquad
 P(\tau)\le O(1)e^{-H+X-s(\tau)} . \tag{10}
$$
The second bound follows by integrating $\rho$ directly. The constants are independent of the fixed stopping offset $C$ for sufficiently large $t$. This step absorbs the factor $e^{2A}$ even if the mean excess accumulated before labeling is large.

## A shifted discard rate after the switch

Write $Z=6\mathbb E\Phi_q/(Nq^2)$ with the [same minimum cover](book-cover.md#a-minimum-cover-after-the-switch), in which an edge costs $\max(q,c_e/8)/32$ and each uncovered triangle costs one. Thus $z/256\le Z\le z$. The proof of its drift bound applies with the following change. The chosen edge hazard is now at least
$$
 \max(r_i,r_j)+h(r_i)+h(r_j)\ge 1+\beta.
$$
For $c_e\ge8q$ the hazard alone exceeds $1+\beta+\rho$. Below this threshold the price also decreases at relative rate $\rho$. The uncovered triangle estimate $2+1/16$ still holds because the new discard rates only increased at fixed $q$. Hence
$$
 Z'\le\big(D+b+2\rho-\min(1+\beta+\rho,2+1/16)\big)Z .
$$

Here is a joint bound for this rate and $P'/P$. Put $u=r-1$ and $J=\langle(u-\beta)_+\rangle$. When $E<1$,
$$
 2D\le 2+\beta+J+O(E).
$$
To see this use $\langle u\rangle\le0$ and $2(r+h)=2+\beta+u+(u-\beta)_+$ off the floor. On the floor $u\le-1/2$ and $2u(r+h-1-\beta/2)\ge1/4$, so its mass is at most $4E$. In particular $J\le\sqrt E$ and $(\rho-1+\beta-1/16)_+\le O(E)+b$ since $\beta\le1/2400$. Thus the coefficients for $Z$ and $P$, respectively, are at most
$$
 1+J+O(E+b),\qquad 1+\beta/2+J/2+O(E+b). \tag{11}
$$
If $E=1$ the actual rates are bounded by an absolute constant, so this case is harmless.

For $c_0=1/24$ the two rows of the table satisfy the following scalar inequality for every real $w$.
$$
 a_0+j(w-c_0)_+-w^2-w(w-c_0)_+
 \le \kappa+\theta w,\qquad
 \begin{array}{c|ccc}
 &a_0&j&\theta\\ \hline
 Z&0&1&5/16\\
 P&1/48&1/2&1/9
 \end{array} . \tag{12}
$$
For $w\le c_0$ the maximum after subtracting $\theta w$ is at most $a_0+\theta^2/4$. For $w\ge c_0$ it is at most $a_0-jc_0+(j+c_0-\theta)^2/8$. Both bounds are below $1/40$ in each row.

Use $w=vu$ and divide by $v$. Off the floor the quadratic terms moved to the right give precisely $v$ times the local integrand of $E$. On the floor, instead of using (12), bound the left reward $a_0/v+j(u-\beta)_+$ minus $\theta u$ by an absolute constant, paid by $O(1)$ times the local integrand. Averaging uses $\theta\langle u\rangle\le0$. It follows that each rate in (11) is at most
$$
 1+\kappa/v+v E+O(E+b).
$$
For the integrated estimate one must avoid accumulating an $O(\int E)$ logarithm. To do so apply (12) with a slightly smaller fixed coefficient of both negative quadratic terms. This is valid since both completed-square bounds are **strictly** below $\kappa$ and depend continuously on that coefficient. Explicitly for coefficient $\gamma$ the bounds become $a_0+\theta^2/(4\gamma)$ and $a_0-jc_0+(j+\gamma c_0-\theta)^2/(8\gamma)$. Fix $\gamma<1$ sufficiently close to one. This replaces $v E$ by $\gamma v E$ with the same bounded error. Where $s$ is sufficiently large, $\gamma(s+100)E+O(E)\le sE$. The remaining bounded values of $s$ take bounded time. Using $-s'=1+sE-s\eta$, integration from $\tau$ to $x$ therefore costs at most
$$
 s(\tau)-s(x)+\kappa\log\frac{v(\tau)}{v(x)}+O(1).
$$
Combining with (10) and $v(\tau)=O(H)$ gives
$$
 \max(z,P)\le O(1)(1+H\delta)e^{-H+X-s}(H/v)^\kappa
 = O(1)e^{-C-s}v^{-\kappa}.
$$
Taking $C$ sufficiently large rules out both late stops since $e^{-s}(s+100)^{10-\kappa}$ is bounded. This proves (2) and closes the induction.

## Checks and limitations

The exact local diagnostic ran on eight controls and 32 seeded graphs. job pagepair_drift_1215 exited zero. The script and its imported cover routine matched the workspace SHA-256 digests. It checked 80 recounts, 2,870 book hazards and 2,160 shifted cover drifts, including 1,620 at positive cover price. It also verified both quadratic bounds in each row at $\gamma=1$ and $\gamma=999/1000$, so the latter is one explicit choice. These tests do not check the time integration, exceptional-path estimates or induction.

* A book made of an edge and independent pages has $W=l^2+2l$ for $l$ pages. Its diagonal contribution is $3l$ and its ordered distinct-page contribution is $l(l-1)$. Every page pair has initial common order two, so counting it as a large-overlap pair at a large degree scale would be wasteful.
* In a complete tripartite graph, two pages in the same part have identical neighborhoods. Their joint survival can cost only one vertex hazard. The use of the minimum with one in (7) and the separate initial count (6) are essential.
* In the last phase the four completed-square bounds in (12) are $25/1024$, $457/18432$ for $Z$ and $1/48+1/324$, $961/41472$ for $P$. These tests concern the scalar drift. The argument does not give a strict leading improvement or a finite threshold for $t$. It relies on the cited draft continuous deletion comparisons.
