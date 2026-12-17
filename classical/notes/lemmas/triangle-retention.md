# How many eligible edges can survive the forbidden triangles?

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. The counting inequalities below are finite. Their application to simultaneous choices uses the draft [uniformity](uniform-links.md#statements) and [pruning](shared-root-tests.md#general-form-for-all-clique-sizes) arguments. No Lean verification is claimed.

## The tradeoff

Use the [candidate graph without labels](reversed-labels.md#a-joint-budget-for-forbidden-cliques) at a typical first root $x$. Write $H=G[N(x)]$, $Y$ for the $N$ outside vertices and $S_y=N(y)\cap H$. Put $L=\log t$, $q=L/t$, $U=t^2/L$. Thus $|H|\sim U$, $N\sim U/(2q)$. Write $P$ for the pruned candidate graph on $Y$. It contains a retained graph $J$ with $(1+o(1))qN^2$ edges from the avoiding parent. The remaining $o(qN^2)$ actual outside edges are immaterial to this application.

Weight any collection of candidate triangles whose three supports share a point of $H$. Each is forbidden in $J$. The weights are nonnegative with total $T>0$. Let $b_e$ be the total weight through edge $e$ of $P$, let $B=\max_e b_e$, and put
$$
 r=\frac{3T}{B e(P)}.
$$
Thus $r$ is the ratio of average to maximum load. At each $y$ make a weighted graph $D_y$ on $N_P(y)$ by giving $zw$ the weight of the triangle $yzw$, zero if absent. Put
$$
 \phi=\frac{\sum_y\operatorname{MaxCut}(D_y)}{3T},
 \qquad b=\min(2/3,\phi).
$$
Here MaxCut counts each crossing edge once. The necessary bound for **any** choices of supports, independent subsets and triangle weights is
$$
 \boxed{\qquad \frac{2e(P)}{N^2}\ \ge\
 \left(\frac{2}{1-r(1-b)}-o(1)\right)q.\qquad} \tag{1}
$$
The cut in $D_y$ concerns retention of edges at $y$. Uniform cuts in the actual triangle-free links do not imply $\phi\sim1/2$ for these candidate graphs.

| Average load divided by maximum | Counting alone | If $\phi\le 0.60$ | If $\phi=1/2+o(1)$ |
|---|---:|---:|---:|
| $1/2$ | $2.4$ | $2.5$ | $8/3$ |
| $1$ | $3$ | $10/3$ | $4$ |

Entries are lower bounds on the leading multiplier of $q$ in the candidate density. They are not improvements to the Ramsey coefficient.

### Finite proof and exact slack

In any graph $P$ with retained subgraph $J$, suppose no selected triangle is wholly retained. Let $T_i$ be the weight of triangles with $i$ retained edges, $0\le i\le2$. Put $A_y=N_J(y)$ and $K=\sum_y\mathrm{cut}_{D_y}(A_y)$. Counting the same triangle at its three centers gives
$$
 M=\sum_{e\in J}b_e=T_1+2T_2,\qquad
 K=2T_1+2T_2=M+T_1.
$$
A triangle with one or two retained edges contributes two crossings. One with no retained edge contributes none. Consequently $M\le\min(2T,3T\phi)$. The lost load $3T-M$ is at most $B(e(P)-e(J))$, proving (1). More precisely,
$$
 \begin{aligned}
 B(e(P)-e(J))&=T+2T_0+T_1+E,\\
 &=3T(1-\phi)+T_1+
 \sum_y(\operatorname{MaxCut}(D_y)-\mathrm{cut}_{D_y}(A_y))+E,\\
 E&=\sum_{e\in P\setminus J}(B-b_e).
 \end{aligned} \tag{2}
$$
In particular a graph asymptotically saturating the old counting price with $E+2T_0+T_1=o(T)$ has two retained edges on almost all the triangle weight. Saturating the improved cut price requires almost maximum cuts **simultaneously**, and almost no triangles with just one retained edge.

The same proof applies when the $b_e$ fit variable capacities $w_e$. The missing capacity is at least $3T(1-b)$, and any packing of forbidden four-cliques in the residual capacities $w_e-b_e$ contributes its full mass in addition. Thus in [the earlier weighted budget](reversed-labels.md#a-joint-budget-for-forbidden-cliques) one can replace the triangle term $T$ by $3T(1-b)$ without double charging an edge.

## Requiring the cuts to come from one graph

The local MaxCut sum permits unrelated choices at both ends of each edge. A stronger finite bound makes the choice at both ends identical. Form a weighted graph $D$ with one vertex for each candidate edge. Each selected triangle contributes the three sides of a triangle on its three edge indices, each of the original weight. Its total edge weight is $3T$. Color each index according to retention. Its cut has weight exactly $K$. Therefore (1) remains valid with
$$
 \phi_*=\operatorname{MaxCut}(D)/(3T)\ \le\ \min(2/3,\phi)
$$
in place of $b$. This quantity never needs an upper cap of $2/3$ since every index triangle has a monochromatic edge. In particular if $\phi_*\le 2/3-\delta$, even the best two-coloring leaves at least $3\delta T/2$ weight of monochromatic triangles. All monochromatic triangles in a feasible retention have zero retained edges.

There is a useful check when the cut price is almost attained. On a selected triangle, **odd** retained parity means exactly one retained edge. For any vertex bipartition of $P$ its crossing edges have even parity on every triangle. Define
$$
 h_{\rm odd}=\inf_{R\subseteq E(P)}
 \frac{\sum_{\tau} w_\tau\,{\bf1}_{|R\cap E(\tau)|\ {\rm odd}}}
      {\min_{C\text{ a cut of }P}|R\triangle C|},
$$
omitting zero denominators. Here $w_\tau$ is the selected triangle weight. The numerator is unchanged on toggling a cut. For the actual retained set the denominator is at least $(1/2-o(1))qN^2$ since parent uniform cuts allow at most $(1/2+o(1))qN^2$ retained edges to cross any bipartition. Thus (2) also gives
$$
 B(e(P)-e(J))\ge 3T(1-\phi_*)+
 (1/2-o(1)) h_{\rm odd}\,qN^2. \tag{3}
$$
The constant can be zero, for example if some noncut has even parity on the whole family. An unconditional positive lower bound is not used. One can always restrict the infimum to sets at distance at least $(1/2-\epsilon)qN^2$ for any fixed $\epsilon>0$ and sufficiently large $t$.

## A spectral test

On each nonempty $D_y$ suppose the normalized adjacency matrix after deleting isolated points has all eigenvalues at least $-\sigma$ with $0\le\sigma\le1$. Write $W_y$ for total edge weight and $a_y$ for the fraction of weighted degree on $A_y$. The normalized quadratic form on the centered indicator gives
$$
 \mathrm{cut}_{D_y}(A_y)\le 2W_y(1+\sigma)a_y(1-a_y).
$$
Indeed the numerator in the degree-weighted Rayleigh quotient of the centered indicator equals its squared norm minus the cut, and the squared norm is $2W_ya_y(1-a_y)$. Now $\sum_y W_y=3T$ and $\sum_y W_ya_y=M$. With $a=M/(3T)$, concavity and the exact cut identity give
$$
 a+\frac{T_1}{3T}\le 2(1+\sigma)
 \left(a(1-a)-\frac{\sum_y W_y(a_y-a)^2}{3T}\right).
$$
In (1) we may therefore use
$$
 b=\min\left(2/3,\,1-\frac1{2(1+\sigma)}\right).
$$
This also works with the single normalized matrix of $D$, or with $o(1)$ loss if the omitted centers carry $o(T)$ total weight. In particular $\sigma=1/4$ gives the $0.60$ column. The argument keeps the actual weighted degree fractions, so it can improve the bound $(1+\sigma)/2$ from unconstrained cuts.

## A density bound with no hypothesis on triangle loads

The maximum load may be much larger than the mean. We can remove this parameter by keeping the sizes of the retained neighborhoods. Write $Y_v=\{y\in Y:v\in S_y\}$ for $v\in H$. For this section put
$$
 F=P[Y_v],\quad m=|Y_v|,\quad c_v=\frac{2e(F)}{qm^2}.
$$
At a typical $v$, $m\sim U$. Let $D_y=N_F(y)$ in this section. Write $e_F(R,S)$ for the **ordered** edge count, including both orientations inside $R\cap S$. Define
$$
 \begin{split}
 Z_y(R)&=e_F(R,D_y\setminus R)-e_F(R,R)
           -c_vq\,|R|(|D_y|-2|R|),\\
 \Delta_v&=\frac{\sum_{y\in Y_v}
    \max_{R\subseteq D_y,\ |R|\le t} Z_y(R)}{m t^2 q}.
 \end{split} \tag{4}
$$
This uses only the candidate graph in the link. The empty set gives zero. The first two terms count crossing edges minus twice the internal edges of $R$ among candidate triangles centered at $y$. The last term subtracts the prediction from constant density $c_vq$, allowing diagonal entries in the prediction. For atypical sizes one can still use (4), setting $\Delta_v=0$ if $m=0$.

For almost all $v$, whenever $c_v$ is bounded,
$$
 \boxed{\qquad \Delta_v\ \ge\ c_v(2-c_v)-o(1).\qquad} \tag{5}
$$
In particular a link at $1.5$ times its required density needs discrepancy at least $0.75-o(1)$. At the parent level, use a slowly vanishing tolerance in the total overlap test, or the fixed tolerance correction below. Then
$$
 \boxed{\quad
 \frac{2e(P)}{N^2}\ \ge\
 2q\left(1+\frac1{|H|}\sum_{v\in H}
    \sqrt{(1-\Delta_v)_+}-o(1)\right).\quad} \tag{6}
$$
Consequently, if the candidate density is $(2+o(1))q$, almost every link must have $\Delta_v\ge1-o(1)$. If instead $\Delta_v=o(1)$ on a fraction $\theta$ of the links, the density is at least $(2+2\theta-o(1))q$. This conclusion requires no upper bound on the number of forbidden triangles at one edge.

### Proof of the link estimate

The actual graph $J_v=J[Y_v]$ is triangle-free, has maximum degree at most $t$ and, at almost every $v$, has average degree $(1+o(1))t$. Indeed the original link at $v$ is tight, and omitting vertices in $H\cup\{x\}$ loses only $O(t)$ vertices and $O(t^2)$ link edges. By [mean absolute overlap control](reversed-labels.md#a-test-without-labels), the total loss of link edges from the omitted outside edges, summed over $v$, is $o(N^2qL)=o(|H|Ut)$. Thus the surviving links also inherit uniform cuts at density $q$ with additive error $o(Ut)$.

Take $R_y=N_{J_v}(y)$ and $s_y=|R_y|$. Count the first two terms of (4) over the centers of a triangle. They sum to zero when two edges survive, to two when one survives and to zero when none survive. All three cannot survive. If $T_1(v)$ counts triangles of $F$ with exactly one retained edge, then
$$
 m t^2q\,\Delta_v\ge
 2T_1(v)+c_v q\left(2\sum_y s_y^2-\sum_y s_y|D_y|\right).
$$
The first sum of squares is at least $(1-o(1))mt^2$. Also $\sum s_y|D_y|\le t\cdot c_vqm^2$. Since $qm\sim t$, this proves (5), even with $2T_1(v)/(mt^2q)$ added to its right hand side. In particular the candidate degrees need not be regular.

### Aggregation

For typical $v$ we have $c_v\ge1-o(1)$. Inequality (5) yields
$$
 c_v\ge1+\sqrt{(1-\Delta_v)_+}-o(1)
$$
when $c_v\le2$, and this is immediate otherwise. The right hand side is bounded, so we can omit exceptional links. Each candidate edge $yz$ is counted exactly $|S_y\cap S_z|$ times by the link edge counts. With total-overlap tolerance $\epsilon L$,
$$
 (2+\epsilon)L e(P)\ge\sum_{v\in H} e(P[Y_v])
 \ge \frac{qU^2}{2}\left(\sum_{v\in H}
 (1+\sqrt{(1-\Delta_v)_+})-o(|H|)\right).
$$
Use $|H|\sim U$, $Uq^2=L$ and $N\sim U/(2q)$. This gives (6) with the right side multiplied by $2/(2+\epsilon)$ for fixed tolerance. A slowly vanishing tolerance preserving the $o(N^2q)$ exceptional-edge estimate exists by mean absolute convergence. The discrepancies always refer to the graph made at that tolerance.

### A simpler sufficient test

If $F[D_y]$ differs from constant density $c_vq$ on every ordered rectangle by at most $\delta_y t^2 q$ in absolute count, then $\Delta_v\le2\mathbb E_y\delta_y$. This is sufficient, not necessary. One only needs the one-sided differences in (4), for subsets of size at most $t$. Moreover one may replace unit triangle weights in the two edge counts by **any** common nonnegative weight per triangle, keeping the baseline term fixed. The proof still works since the same weight appears at all three centers. Hence even the infimum of (4) over such reweightings satisfies (5).

## Comparing two sides of a tripartition

In a typical link use any disjoint sets $A,B,C\subseteq Y_v$ of size $\Omega(U)$. Suppose the candidate densities between $A,C$ and $B,C$ are $a q$ and $b q$ with $a,b=O(1)$. There is no density hypothesis on $A,B$. Write $D_i^X=N_F(i)\cap X$. For $i\in A$ define
$$
 Z_i(E,R)=e_F(E,D_i^C\setminus R)-e_F(E,R)
       -bq|E|(|D_i^C|-2|R|),\qquad
 E\subseteq D_i^B,\quad R\subseteq D_i^C .
$$
Let $\Delta_A$ be the sum over $i\in A$ of the maxima for $|E|,|R|\le t$, divided by $q^3|A||B||C|$. Define $\Delta_B$ with $A,B$ and $a,b$ exchanged. Then
$$
 \boxed{\qquad \frac1a+\frac1b\le1+\frac{\Delta_A+\Delta_B}{2ab}+o(1).\qquad} \tag{7}
$$
In particular if both discrepancies vanish, a surplus on $A,B$ alone cannot compensate for a shortage on the other two sides. If $a=1.5$ then $b\ge3-o(1)$ in this regime.

For the proof use the actual retained $A,B$ edges, omitting those incident to the $o(U)$ centers on either side with degree into the opposite side above $(1+o(1))q$ times its order. Uniform cuts give this exception bound and the degree cap makes the lost edge count $o(Ut)$. At each center take $E$ to be the opposite neighbors in this trimmed edge set, and $R$ all retained neighbors in $C$. For each trimmed edge $ij$, the vertices of $D_i^C\cap D_j^C$ retained as neighbors of $i$ and those retained as neighbors of $j$ are disjoint by triangle-freeness. Thus the sum of the two uncentered differences at its ends is nonnegative. This remains true for any common nonnegative weights on the tripartite triangles.

On the $A$ side $\sum_i |E_i||R_i|=(1+o(1))q^2|A||B||C|$ by uniform cuts and the degree cap. Also $\sum_i |E_i||D_i^C|\le(1+o(1))q|B|\cdot aq|A||C|$ by the trimming. The corresponding bounds hold on the $B$ side. Subtracting the two baselines gives $\Delta_A+\Delta_B\ge b(2-a)+a(2-b)-o(1)$, which proves (7) since $a,b\ge1-o(1)$.

## Checks at the two ends

* For a family of edge-disjoint triangles covering the candidate edges, retaining two edges of each attains the finite counting price. At the other extreme take all triangles in a complete graph, and retain a balanced complete bipartite graph. The load is constant and each center sees a complete graph, so the limiting cut fraction and retained fraction are both $1/2$. The finite inequalities alone cannot improve either endpoint.
* At the link scale, take a triangle-free $F$ of order $m\sim U$, maximum degree at most $t$ and mean degree asymptotic to $t$. Then $c_v\sim1$ and $\Delta_v\sim1$. Indeed all edges in $F[D_y]$ are absent and the maximum in (4) is attained at $D_y$ itself, giving $c_vq|D_y|^2$. This applies even to a hypothetical tight triangle-free link with uniform macroscopic cuts. Those cuts alone cannot establish small discrepancy on its much smaller neighborhoods.
* Conversely take an independent-edge candidate graph on $\lfloor U\rfloor$ points with edge probability $2q$. With high probability $c_v\sim2$ and $\Delta_v=o(1)$. All degrees are $(2+o(1))t$ by binomial concentration. Conditional on each neighborhood, the induced edges still have independent probability $2q$. For each ordered rectangle the centered count is a sum of independent centered variables with coefficients at most two and variance $O(tL)$. The probability of error exceeding $tL^{3/4}$ is at most $2\exp(-\Omega(t\sqrt L))$ by the bounded-sum exponential inequality. Union bound over $\exp(O(t))$ rectangles and all centers, then replace $2q$ by $c_vq$ and pay $O(tq)$ for the diagonal. Retaining just the edges across a fixed bisection gives a triangle-free subgraph with mean degree $(1+o(1))t$ and maximum degree at most $(1+o(1))t$. Scaling the sampling probability down by a relative $t^{-1/4}$ makes the maximum at most $t$ with high probability. This example fails the independence cap and uniform retained cuts.

Thus the outstanding requirement for a universal gain is a restriction connecting these local tests to the joint realization of the supports. The examples only test a single layer of the argument.

The [comparison across roots](overlapping-cuts.md) keeps one edge decision on all layers and measures the necessary overlap of their local cuts. It also identifies a limit of the discrepancy test at minimal supply.
