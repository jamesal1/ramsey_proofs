# Shared neighborhoods under deletion

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft. The first counting identity is general. The application assumes average degree at the triangle-free link ceiling and uses the portfolio's [four-cycle correction](four-cycle-variance.md). Approaching the transfer bound would force that degree hypothesis. No improvement in the leading constant is asserted.

## Counting the same overlaps in two directions

In a finite graph write $C_{xy}=N(x)\cap N(y)$, $h_{xy}=|C_{xy}|$, $m_{xy}=e(G[C_{xy}])$ for distinct vertices. Use unordered pairs. For $L_v=G[N(v)]$ define
\[
 S=\sum_v\sum_{\{x,y\}\subseteq N(v)} |N_{L_v}(x)\cap N_{L_v}(y)|^2.
\]
Then
\[
 S=\sum_{\{x,y\}}\sum_{v\in C_{xy}} d_{G[C_{xy}]}(v)^2
 \ \ge\ 4\sum_{h_{xy}>0}m_{xy}^2/h_{xy}.
\]
Indeed the triple intersection is the same in both sums. Apply Cauchy to the degrees. Also
\[
 \sum_{uv\in E}\sum_{\{x,y\}\subseteq C_{uv}}g(x,y)
 =\sum_{\{x,y\}}m_{xy}g(x,y)
\]
for any function of a pair. Consequently if every pair with $h_{xy}\ge H>0$ and $m_{xy}>0$ has $2m_{xy}/h_{xy}\ge b>0$, at most $S/(2b)$ occurrences on the left have $h_{xy}\ge H$. This controls sampling biased by the number of edges witnessing a pair.

## A consequence at the triangle-free link threshold

Let $G$ be $K_4$-free with $\alpha(G)<t$, $U=t^2/\log t$, $n=|G|$, and $d(G)\sim U$ as $t\to\infty$. Then $\Delta\le(1+o(1))U$ by the triangle-free bound, so almost all vertices have degree $(1+o(1))U$. For those vertices $L_v$ is triangle-free of maximum degree below $t$, and its average degree is $(1+o(1))t$ by the link argument. Thus $\alpha(L_v)\sim t$ and the four-cycle correction gives an inner sum $o(Ut^3)$ in $S$. For exceptional vertices it is $O(Ut^3)$ since each codegree is at most $t$ and the sum of codegrees is at most $|L_v|t^2/2$. Hence $S=o(nUt^3)$.

Fix $\epsilon>0$. If $h_{xy}\ge\epsilon U$, then $G[C_{xy}]$ is triangle-free (it lies in $L_x$) with independence below $t$. Its average degree $d$ is at least $h_{xy}/t-1$ by the greedy bound and at most $t$. Thus $\log d\sim\log t$ and the triangle-free independence estimate forces $d\ge(\epsilon-o(1))t$. Use $b=\epsilon t/2$ above. We obtain
\[
 \#\{(uv,\{x,y\}): uv\in E,\ \{x,y\}\subset C_{uv},\
 h_{xy}\ge\epsilon U\}=o(nUt^2).
\]
Here two-element sets may equal the whole common neighborhood. Almost every edge has $h_{uv}\sim t$ by summing the link degrees, so there are asymptotically $nUt^2/4$ occurrences in total. Since $h_{xy}\le\Delta$, the mean of $h_{xy}/U$ over these occurrences tends to zero. This conclusion concerns two vertices sampled together from an edge's common neighborhood. A bound for a uniform vertex pair would not suffice.

## The initial graph already controls short-time variance

In fact $\sum_{\{x,y\}} h_{xy}^2=o(nU^3)$. Pairs with $h_{xy}<\epsilon U$ contribute at most $\epsilon U\sum h_{xy}=O(\epsilon nU^3)$. On larger pairs the same link bound gives $h_{xy}\le4m_{xy}/(\epsilon t)$. Since $\sum m_{xy}=\sum_{e\in E}\binom{h_e}2=O(nUt^2)$ and $h_{xy}\le\Delta$, their contribution is $O(nU^2t/\epsilon)=o(nU^3)$ for fixed $\epsilon$. Now send $\epsilon$ to zero.

Use the deletion notation and let angle brackets denote the expected sum over surviving vertices divided by $N$. Uniformly up to time $B/U$ for fixed $B$, $N\ge n\exp(-(\Delta+1)B/U)$ by avoiding all initial closed-neighborhood rings. Use current quantities in the next display. Write $X_w=d_w-q$, $c_{wv}=|N(w)\cap N(v)|$ and $R_w=\sum_{u\sim w} c_{wu}$. The exact variance equation is
\[
 V'=-\langle X_w^3\rangle+
 \left\langle\sum_{v\notin N[w]} c_{wv}^2\right\rangle
 -2\left\langle X_w\left(\sum_{u\sim w}(d_u-1)-R_w\right)\right\rangle .
\]
Indeed the removal and normalization terms leave the cubic, and the derivative of the center cancels. A ring outside $N[w]$ loses $c_{wv}$ neighbors of $w$. Summing these losses counts all length-two walks with distinct ends except those ending next to $w$.

The square term is $o(U^3)$ by monotonicity of individual codegrees and the initial estimate. The cubic is bounded in magnitude by $\Delta V$. Expanding $d_u-1=X_u+q-1$ and applying $2|X_w X_u|\le X_w^2+X_u^2$ bounds the corresponding terms by $O(UV)$. Finally $R_w\le\Delta t$, so its contribution is $O(U^2t)=o(U^3)$. Since $V(0)=o(U^2)$ by degree concentration, Gronwall gives $\sup_{s\le B/U} V(s)=o(U^2)$. This argument uses no assumption of tightness in the transfer proof.

## Survival of an edge and its common neighbors

The preceding estimate gives for every fixed $B>0$
\[
 \int_0^{B/U} V(s)\,ds=o(U).
\]
Thus the initial hypotheses alone suffice. In particular they hold under tightness at the transferred coefficient for $r=4$ by the stability argument. Write $p(z)=(1+z)^{-1}$.

For $0\le z\le B$ let $H$ be the remainder at time $z/U$, with $h^H_e$ its current edge codegrees. Then uniformly
\[
 \frac{\mathbb E|E(H)|}{|E(G)|}=p(z)^2+o(1),\qquad
 \boxed{\quad\frac1{|E(G)|}\mathbb E\sum_{e\in E(H)}
 (h_e^H/t-p(z))^2=o(1).\quad}
\]
In particular, choosing an initial edge uniformly and conditioning on survival, its common neighborhood retains fraction $p(z)+o_{\mathbb P}(1)$ of the original $t$ scale.

**Proof.** With $q,N,V$ as in the deletion note, $q'=q-q^2-2V+6\mathbb E\tau_s/N$ where $\tau_s$ counts triangles. The final term lies between zero and $tq$. Thus $q(z/U)/U$ solves $y'=-y^2$ up to integrated absolute error $o(1)$ on $[0,B]$ since $t=o(U)$. Its initial value tends to one and it is bounded by $\Delta/U$. Gronwall gives $q(z/U)/U=p(z)+o(1)$ uniformly.

For $j=0,1,2$ count surviving configurations consisting of an unordered edge and $j$ ordered distinct common neighbors. Call the expected count $F_j(z)$ and its initial value $K_j=\sum_{e\in E(G)}(h_e)_j\sim |E(G)|t^j$, using falling factorials. Survival means all $j+2$ vertices remain. The loss rate in original time is the size of the union of their current closed neighborhoods.

Replace this union size by the sum of the current degrees. The absolute error is at most $j+2$ plus the sum of pairwise closed-neighborhood intersections. Adjacent pairs contribute at most $t+2$ each. For $j=2$ the two common neighbors are nonadjacent and their current intersection is at most their original $h_{xy}$. The previous counting result bounds the total error by $o(UK_j)$ even if every initial configuration is charged.

Next replace each degree by $q$. A fixed vertex lies in $O(Ut^j)$ initial configurations. As an endpoint this follows from the degree and edge codegree caps. As a common neighbor it has $O(Ut)$ choices of an edge in its link and at most $t^{j-1}$ choices for the other positions, up to ordering. Hence after division by $UK_j$ the expected error is $O(\sqrt{V(z/U)}/U)$ by Cauchy, using $N\le n$. Its integral in $z$ is $o(1)$ by the variance assumption.

It follows that $F_j/K_j$ has derivative $-(2+j)p(z)F_j/K_j$ up to an error tending to zero in $L^1[0,B]$. Integration gives $F_j/K_j=p^{2+j}+o(1)$. Expand the square using $h^2=(h)_2+h$ to conclude. The same proof works for each fixed $j$, charging each pair of common neighbors at most $O_j(t^{j-2})$ times.

## Limitation

At bounded $z$ the first two moments agree with independent thinning at the level tested. This agreement does not imply independence of the deletion events throughout the graph. In particular it supplies no fixed loss in the transfer coefficient. At the transfer stopping time $z$ is of order $U/D$ with $D=t\log^2 t$, which diverges. The error estimates above are absolute and cannot be substituted there. The next question is whether the pair bound can be renewed inside a remainder, relative to its current degree and codegree scales. The original triangle-free link estimate used near equality and does not automatically renew.
