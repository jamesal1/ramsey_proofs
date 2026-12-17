# Two selections when adjacent neighborhoods nearly coincide

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. Problem and proof flow. This replaces the late phase of [balanced discard](balanced-cover.md). It relies on the early estimates of [survival of pairs of pages](page-pair-survival.md) and the [minimum triangle cover](book-cover.md#a-minimum-cover-after-the-switch). These continuous arguments are outside Lean and need independent review.

## Result and limitation

Put $L=\log t$. The draft gives the unconditional estimates
$$
 \begin{aligned}
 R(4,t)&\le\frac{t^3}{2L^2}
 \left(1+\frac12\frac{\log L}{L}
       +O\left(\frac{\log\log L}{L}\right)\right),\\
 R(5,t)&\le\frac{t^4}{6L^3}
 \left(1+\frac76\frac{\log L}{L}
       +O\left(\frac{\log\log L}{L}\right)\right).
 \end{aligned} \tag{1}
$$
The previous correction at five was $7/6+5(\sqrt2-1)^2/48$. The saving concerns the $\log\log t/\log t$ term. The leading constant remains $1/6$. Keeping the next term in the expansion below gives $\tfrac5{12}(\log\log L)/L+O(1/L)$ for the error term at five.

The obstruction in the old scalar optimization is a population of low degrees for which the proof must protect every edge against a slow removal rate. An edge needing protection has nearly coincident endpoint neighborhoods. Along a path of two such edges, if the outer vertices are nonadjacent we can select both of them at little additional cost. If this fails, the remaining slow edges have bounded degree. Their contribution becomes an additive error proportional to the inverse target degree.

## Input at the switch

Use the [page-pair setup through (10)](page-pair-survival.md#from-the-second-moment-to-the-later-switch) at four and five. For clarity take $D_*$ the preceding order ceiling, $U$ the initial mean degree, $U\ge0.9D_*$, $H=\log U$, $\delta=1-U/D_*$. At four $D_*=t^2/(L-4)$ and at five use the resulting order ceiling at four. Take
$$
 X=H-\tfrac12\log\log H-\log(1+H\delta)-C
$$
with a sufficiently large constant $C$. Use the same initial rates and equations until the target degree $q$ reaches $t/H$ at time $\tau$, or until the remaining reward parameter $s$ reaches zero, which already suffices. Initially $s=X$, $F=U$. Write $N,M,T$ for expected surviving order, twice expected edges and expected triangles, $n$ for initial order. Put
$$
 q=FN/n,\quad P=1/q,\quad y=M/(Nq),\quad z=6T/(Nq^2),\quad
 v=s+100,\quad \eta=v^{-4}.
$$
At the switch $y\le1$ and
$$
 P(\tau)e^{s(\tau)}=O(e^{-H+X}),\qquad
 z(\tau)e^{s(\tau)}=O((1+H\delta)e^{-H+X}). \tag{2}
$$
The prefix argument there uses only $X=H-O(\log H)$, $X\le H$, the original $\sigma=\log(UH^2/t^2)$ and $\tau\le(1-1/5)X$ when reached. In particular the scalar comparison on this fixed initial fraction costs $O(1)$, irrespective of the coefficient of $\log H$ subtracted in $X$. At five the only use in the book count of the four-clique correction is the degree deficit bound (12) below. All constants in (2) are independent of the fixed offset for sufficiently large $t$.

## Pair rule

Work on one current graph. Brackets denote expected sums over current vertices divided by $N$, also averaging over graphs. Put
$$
 r_i=d_i/q,\quad w_i=(1-r_i)_+,\quad
 h_i=\frac{v w_i^2}{1+v w_i},\quad A=\langle h\rangle .
$$
Use closed neighborhoods $C_i$. For each $i$ find a distinct nonneighbor $k$ minimizing $l_i=|C_k\setminus C_i|/q$, breaking ties by fixed vertex order. With no such vertex set $a_i=0$. Otherwise set
$$
 a_i=\max(0,\min(1,3-vw_i,20(2/5-vl_i))),\qquad \mu=\langle a\rangle . \tag{3}
$$
A pivot at $i$ rings at rate $P$. Always select $i$ and remove $C_i$. With probability $a_i$ also select $k$ in the same jump and remove $C_k$. No consistency between different rings is needed. The extra removed fraction in units of $q$ is at most $2/(5v)$ on a double selection. Discard vertex $i$ alone at rate
$$
 h_i+a_i/(5v)+8192 R_i/q^2,
$$
where $R_i$ is twice its current triangle count. Only a vertex with $w_i<3/v$ can receive the middle discard. All selections together are independent.

### A finite estimate for the exceptional edges

For an edge $ij$ write $b_{ij}=|C_i\cup C_j|/q+h_i+h_j$. This lower bounds the rate of losing at least one endpoint, even before using the last two discards. Call the edge slow if $b_{ij}<1$. Since its union contains both closed neighborhoods, both $w_i,w_j$ are positive and
$$
 1-b_{ij}\le\min(w_i,w_j)-h_i-h_j\le \frac{3-2\sqrt2}{v}<\frac1{5v}. \tag{4}
$$
Indeed $h(w)$ increases and $v(w-2h(w))=x(1-x)/(1+x)$ for $x=vw$, maximized at $\sqrt2-1$. Also $h_i<w_j-h_j<1/v$, so $vw_i<2$ and likewise for $j$.

For two slow edges $ij,jk$ with $i,k$ distinct and nonadjacent, orient so $w_i\le w_k$. Then
$$
 \begin{aligned}
 |C_k\setminus C_i|/q
 &\le |C_k\setminus C_j|/q+|C_j\setminus C_i|/q\\
 &\le w_j-h_j-h_k+w_i-h_i-h_j\\
 &\le(w_j-2h_j)+(w_i-2h_i)
 \le 2(3-2\sqrt2)/v<7/(20v).
 \end{aligned} \tag{5}
$$
Consequently $a_i=1$. Call an edge exceptional if $b_{ij}+(a_i+a_j)/(5v)<1$. Two exceptional edges meeting at a vertex must have their other ends adjacent, by (4)–(5). Those ends form a clique in the current graph. In a $K_5$-free graph each vertex has at most **three** exceptional neighbors. Only this last assertion uses clique avoidance in the late phase.

## Keeping the degree bound

Let $B=P+8192z$, $E=2A/v+A^2$ and run
$$
 F'/F=\eta-E+0.82\,\mu/v,\qquad
 s'=-1-0.95\mu+s F'/F. \tag{6}
$$
The selection rate is $(1+\mu)n/F$ and $(s/F)'=-(1+0.95\mu)/F$. We bank the remaining $0.05\mu n/F$ as extra reward. Stop at $s=0$ or $\max(P,z)=v^{-10}$. Formula (2) starts the phase below the latter threshold for large $C$. The finite-state law is locally Lipschitz before stopping. The minimizing partner depends just on integer counts in each graph, and (3) is a continuous clipping of locally Lipschitz functions.

Write $D=\langle r+h\rangle$ and $c=\langle a/(5v)+a l\rangle$ with $a l=0$ at a missing partner. Then
$$
 0\le c\le0.6\mu/v,\quad -N'/N=D+B+c,\quad
 \rho=(\log P)'=D+B+c+E-\eta-0.82\,\mu/v.
$$
At $y=1$ the ordinary single-pivot and $h$ terms in $y'$ give
$-2\langle(r-1)(r+h-1)\rangle+z$ or less, before the $F$ change and the other vertex losses. This follows by summing the edge death rate $(d_i+d_j-|N(i)\cap N(j)|)/q$ and the individual discards. Here
$$
 2\langle(r-1)(r+h-1)\rangle
 =2\langle(r-1)_+^2\rangle+2A/v\ge E,
$$
since $\langle(r-1)_+\rangle=\langle w\rangle\ge A$ at the boundary. The extra deletion on a double selection costs at most $0.8\mu/v$ in $y'$ by ignoring all additional edge losses. The middle discard costs at most $2\langle w a\rangle/(5v)\le 1.2\mu/v^2$ **including** its edge losses. Thus
$$
 y'\le z+2B-\eta+(0.8+1.2/v-0.82)\mu/v<0 .
$$
It follows $y\le1$, $1-1/v\le D\le1+A$, $1/2<\rho<4$, and
$-s'\ge1+0.13\mu+sE-s\eta\ge0.99$. These bounds give continuation up to a stop.

## Accounting for uncovered triangles and exceptional edges

Use $Z=6\mathbb E\Phi_q/(Nq^2)$ for the [minimum cover](book-cover.md#a-minimum-cover-after-the-switch), so $z/256\le Z\le z$. Each selected cover edge costs $\max(q,c_{ij}/8)/32$ where now $c_{ij}$ is its open codegree. Keep the old cover on survivors. Above or at $c_{ij}=8q$ the removal rate alone is at least $8>1+\rho$. Below that threshold the price decreases at rate $\rho$ relative to itself. For nonexceptional edges the endpoint rate is at least one. For an exceptional edge charge its shortfall separately using $1-b_{ij}\le\min(w_i,w_j)$. The total shortfall before normalization is at most $3q\sum_i w_i/32$ in one graph, by the degree bound on those edges. The rate of losing uncovered triangles in aggregate remains at least $33/16$ by the same cover argument, since $r+h\ge1-1/v\ge3/4$, and the double selections only increase removal. Therefore
$$
 Z'\le \big(D+B+c+2\rho-\min(1+\rho,33/16)\big) Z
                + (18/32)P\langle w\rangle . \tag{7}
$$
This uses the unnormalized upper derivative of the old cover before averaging. No derivative of the optimum cover or partner choice is needed.

### Integration

For some absolute $c_0>0$ and nonnegative function $e$ with $\int_\tau^x e=O(1)$ up to any stop,
$$
 \begin{aligned}
 (\log P)'&\le -s'-c_0(A+\mu)+e,\\
 D+B+c+2\rho-\min(1+\rho,33/16)&\le -s'-c_0\mu+e .
 \end{aligned} \tag{8}
$$
For details, $\rho\le1+A+E+B+0.6\mu/v$. The second left side equals $D+B+c+\rho-1+(\rho-17/16)_+$. The last term is $O(A^2+B+\mu/v)$ by the fixed margin and $E=2A/v+A^2$. Thus the two left sides are at most $1+jA+O(A^2+A/v+B+\mu/v)$ with $j=1,2$ respectively. Compare with $-s'\ge1+0.13\mu+2A-200A/v+sA^2-s\eta$. For sufficiently large $s$, absorb the $\mu/v$ and $A^2$ terms and complete the square in $A$ at cost $O(v^{-2})$. For bounded $s$ add a bounded constant supported on that interval. These errors are integrable since $-s'\ge0.99$ and $B=O(v^{-10})$.

Put $J(x)=c_0\int_\tau^x\mu$ and $P_0=P(\tau)e^{s(\tau)}$. The first estimate gives
$$
 P e^{s+J}\le O(P_0)\exp\left(-c_0\int_\tau^x A\right). \tag{9}
$$
For $w\ge1/v$ one has $w\le2h$, and otherwise $w\le\sqrt{2h/v}$. Hence $\langle w\rangle\le 2A+\sqrt{2A/v}$. Integrating (9) times this bound and applying Cauchy to the square root gives
$$
 \int_\tau^x P e^{s+J}\langle w\rangle
 \le O(P_0)(1+\sqrt{\log H}),
$$
since the integral of $A\exp(-c_0\int_\tau^x A)$ is bounded and $\int_\tau^x 1/v=O(\log H)$. Apply the second estimate in (8) to (7) with the same factor $e^{s+J}$ and use (2). This yields
$$
 \max(P,z)\le O(1)e^{-H+X-s-J}\big(1+H\delta+\sqrt{\log H}\big). \tag{10}
$$
With the chosen $X$, the right side is $O(e^{-C-s})$. Since $v^{10}e^{-s}$ is bounded, a large fixed $C$ excludes both error stops. Thus the process reaches $s=0$ and earns
$$
 \alpha\ge n X/U. \tag{11}
$$

## Passing through the two rows

At each step put $H_*=\log D_*$ and $h_*=H_*-\tfrac12\log\log H_*$. For large fixed $K_k$, set $N_k=tD_* /(h_*-K_k)$. We have
$$
 n\le N_k,\qquad
 \delta=O(1-n/N_k+1/L). \tag{12}
$$
For $U<0.9D_*$ use the [earlier bound](book-cover.md#statement-and-ramsey-consequence) with ceiling $0.9D_*$, whose edge cap $0.9D_*\log(0.9D_*)/t$ suffices at both steps. It gives $n\le(0.9+o(1))N_k$. Otherwise $X\ge h_*-\log(1+H_*\delta)-O(1)$. Since $\log(1+x)\le x/2+O(1)$,
$$
 X-(1-\delta)(h_*-K_k)\ge H_*\delta/3
$$
for large enough $K_k$. This and $n\le tU/X$ give (12). First use it at four and then take $D_*=N_4$ at five, so the degree deficit in the page count is available. The two values of $H_*$ are $2L-\log L+O(1)$ and $3L-2\log L+O(1)$. The two relative corrections therefore add to $(1/2+2/3)\log L/L$, proving (1) after allowing rounding.

More precisely, at each of these two steps $j=2,3$ the denominator is
$$
 jL-(j-1)\log L-\tfrac12\log\log L+O(1).
$$
Expanding the reciprocal gives the additional coefficients $1/4$ and $1/6$ for $\log\log L/L$, since $(\log L)^2/L^2=o(1/L)$. The triangle-free base has relative error $O(1/L)$.

The same late argument works for any fixed $K_{m+2}$ exclusion, replacing three by $m$ in the exceptional degree bound. Using the [general early count](balanced-cover.md#transferring-the-early-survival-estimate) gives relative correction $(m-\sum_{j=1}^m 1/j)\log L/L+\tfrac12(\sum_{j=2}^m1/j)\log\log L/L+O_m(1/L)$. Use the early threshold $1-1/(2m)$ there instead of $0.9$. Its weaker $P(\tau)$ estimate, with the extra factor $1+H\delta$, also suffices since the choice of $X$ pays that factor even when multiplying $\sqrt{\log H}$. The four and five results need only the two original early counts.

## What a leading improvement would require

Let $M_*=\int_\tau^{x_{\rm end}}\mu$ with zero for an absent late phase. In fact
$$
 \boxed{\alpha\ge (n/U)\big(X+M_*/120\big).} \tag{13}
$$
By (6) we earn $0.05n\int\mu/F$ in addition to (11). During the first half of the integrated mass, $s\ge0.99 M_*/2$ by the remaining time and $\mu\le1$. Hence up to that halfway point $\log(F/U)\le 0.82/0.99+\int\eta<1$, using the early bound on $F'/F$ as well. This gives at least $0.025 M_*/e>M_*/120$ in units $n/U$ when the mass is positive. Thus approaching the factorial ceiling forces $M_*=o(H)$ in the parent and similarly in typical links at four by (12). A uniform $M_*/H\ge\gamma>0$ on the high-degree branch would replace $1/6$ by at most $\max(0.9,(1+\gamma/120)^{-1})/6$.

There is a real obstruction to forcing this mass from the degree, triangle and order tests alone. For any fixed $0<b<1$ let $q_0=t^b$, $n_0=\lfloor q_0 t/(3L)\rfloor$ and join each pair independently with probability $3L/t$. With probability tending to one all degrees are $(1+o(1))q_0$ and all distinct pair codegrees are $o(q_0)$ by binomial tails and a union bound (the mean codegree is $O(q_0 L/t)$). Also the expected triangle count is $O(q_0^3)$, so the normalized triangle count is $O(L^2/t)$ with high probability. To ensure clique avoidance use $0<b<1/2$, where the expected number of four-cliques is $O(t^{-2+4b} L^2)=o(1)$. Even the expected number of independent $t$-sets is at most $\exp((b-3/2+o(1))tL)=o(1)$. At the actual average degree $q\sim q_0$, every possible second choice costs $(1+o(1))q$ extra vertices and (3) gives zero. These are single remainders at the correct order per degree. They need not meet the much smaller independence budget after a long selection history or be reached by the process. This example blocks a proof from those static inputs. The next missing ingredient concerns the **remaining** independence budget or an additional constraint from the earlier history. No positive universal $\gamma$ follows.

### Testing the reduced independence budget

**Follow-up.** The two-continuation argument now excludes the disjoint copies below as a frequent outcome at the actual switch at equality. The example still tests what can be inferred from the static scales alone.

There is a more restrictive comparison if the triangle-free ceiling is sharp along a subsequence. This is a necessary premise for sharpness at five by coefficient transfer. Suppose there are triangle-free graphs $J_a$ with $\alpha<a$ and $\ell\sim a^2/\log a$ vertices. Their mean degree $d$ is asymptotic to $a$, by the degree ceiling and triangle-free independence estimate. Fix any $0<b<1$, take $t=\lceil a^{1/b}\rceil$, $L=\log t$ and form $r=\lfloor bt/(3a)\rfloor$ disjoint copies. The resulting graph $F_0$ has
$$
 |F_0|\sim dt/(3L),\qquad
 \alpha(F_0)<bt/3,\qquad
 \Delta(F_0)\sim d=t^{b+o(1)} .
$$
The order per degree and the cap now match a late remainder at five with $s\sim bL$ and $n/U\sim t/(3L)$. Even spending $\lceil(1-b/3)t\rceil$ earlier selections can be accommodated by reducing $r$ by one. This last assertion concerns only the numerical cap.

Start the late process directly on $F_0$ with $U=d$, $s(0)=\log d-C$, $F(0)=d$. Since $z=0$ and $P(0)e^{s(0)}=e^{-C}$, (9) alone excludes the inverse degree stop for a large constant $C$. No early phase or transfer hypothesis is needed for this run. Equations (6) and (13) then give
$$
 \log d-C+M_*/120\le \alpha(F_0)d/|F_0|\le ad/\ell=(1+o(1))\log d.
$$
Thus even **integrating over the remaining evolution**, $M_*=o(\log d)$. This avoids assuming a two-sided neighborhood separation theorem controls the one-sided difference in (3).

The example also works at the **start** of the late phase. Take $t=\lceil3a\log a\rceil$ and $r=\lfloor\log a\rfloor$. Then $d\sim t/(3L)$, $|F_0|\sim d^2$ and $\alpha(F_0)<t/3$. These agree to leading order with the target degree $t/H$, order $q n/U$ and remaining independence budget at the switch when $H\sim3L$, $n/U\sim t/(3L)$ and $F\sim U$. The same proof of vanishing integrated mass holds since the number of copies cancels. A strictly positive rate for all graphs specified only by these asymptotic scales and the cap would itself imply a strict triangle-free improvement. The example supplies no embedding into the original parent, nor does it ensure the required scales coincide on a chosen parent subsequence. The distinction is important when trying to use inherited constraints on residual cuts or their contacts with deleted vertices.

## Checks

An in-memory check evaluated the orientation bound on the mesh $0,0.05,\ldots,2$ for the three scaled deficits, subject to the two strict slow-edge inequalities and the orientation. All 871 admissible triples passed, with largest upper bound $12/35$. The exact algebra in (5) covers off-grid values.

For the boundary check take $v=100$, $q$ the actual mean degree. Sum the exact losses of order and twice-edge count over the two pivot outcomes and the single discards, omitting the $8192R_i/q^2$ term whose order cost is separate. With positive total loss rates $N_-,M_-$ check
$$
 -M_-/(nq)+2N_-/n+E-0.82\mu/v\le z+2/q .
$$
This passed on 72 graphs including seven complete bipartite graphs with equal parts of sizes 251, 264, 280, 286, 290, 300 and 333 which exercised the additional selections. Other controls used the five-vertex path, complete four, Petersen, complete bipartite $(4,4)$, complete tripartite $(3,3,2)$ and 60 NetworkX random graphs with ten vertices, seed $i=0,\ldots,59$ and edge probability $((i\bmod7)+1)/10$. The first check mixed integer division returning floats with rational arithmetic. After using rational operations throughout, the rerun passed.

A further 30 tests used the centers of the four-vertex path, five-cycle, five-leaf star, triangle and complete bipartite $(2,4)$ with $q=10000$. Give the centers a common set of $q-b-30$ pages and nested sets of $30-2i$ more pages at center $i$ (numbered from zero), $b=12,25,40,60,100,175$. Permit only other centers as partners. Across all checks there were 96 slow edges, 84 protected by the extra discard. Every remaining two-edge path had adjacent ends. The checks concern finite inequalities, not a simulation or verification of the limiting bound.

Finally, recomputing the minimum cover after each jump gave 1,944 rational checks of the unnormalized inequality behind (7), including 1,404 with positive cover price. Use the control list of that file with $K_4$ replacing $K_5$, omit inputs containing $K_5$, and take its nine degree scales, $v=100,1000$ and $\rho=1/2,17/16,4$. The small-order test checks the cover and its change of slope. The larger center examples above exercise the exceptional edges.
