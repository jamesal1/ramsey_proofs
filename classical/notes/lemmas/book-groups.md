# Paired priorities and reconstruction for books versus cliques

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft, 15 December 2026. See the proof flow. This uses the ideas of [paired reconstruction](paired-reconstruction.md) and [group capture](group-capture.md). The argument starts again from the book cap and independence bound. It does not assume the clique-free stability theorems in those notes.

Let $G$ have order $N$, average degree $d$, independence number at most $t$ and at most $t$ common neighbors on every edge. Write $L=\log t$, $h_{ij}=|N(i)\cap N(j)|$ and $d_i=|N(i)|$.

## Results and scope

* If a fixed positive fraction of the vertices can be grouped in classes of size at least $k$, with one predicted neighborhood per class and total symmetric difference at most $\epsilon$ times their total degree (both measured inside their union), then
$$
 N=O\left(\frac{t^3}{L^2}+
       \sqrt{1/k+\epsilon}\,\frac{t^3}{L^{3/2}}\right). \tag{1}
$$
  In particular $k\ge\sqrt L$ and $\epsilon=O(1/\sqrt L)$ give the $7/4$ exponent. At $k\ge L$ and $\epsilon=O(1/L)$ this gives the conjectured order. This is a **sufficient condition**.
* If $N\sim t^3/(\sqrt8\,L^{3/2})$, then outside a set of $o(N)$ vertices **every pair** has $h_{ij}=o(d)$, uniformly. Even a list of $o(N)$ arbitrary targets of size $O(d)$ cannot capture a fixed positive fraction of the neighbors for a positive fraction of the rows. Here capture allows the best target on the list for each row.
* At that same coefficient, almost every book must contain many exceptional nonadjacent page pairs with $t^{1-o(1)}$ common neighbors inside the book. This comes from combining pair separation with the [degree-normalized count](book-fibers.md#a-stronger-path-test-by-normalizing-the-hits). A separate test below uses the exceptional pairs alone throughout the exponent gap.

The last two results describe the extreme coefficient. They do not give uniform separation below it.

## Counting classes in two-root intersections

Fix any partition into classes $C_i$. For each ordered root pair $x,y$ including repeats, start with $H=G[N(x)\cap N(y)]$. Drop both ends of each edge inside one class of $H$ to obtain $H'$. Write $m=|H'|$ and, for $v\in H'$, let $b_v$ count the distinct classes containing neighbors of $v$ in $H'$. Give each class a single independent uniform priority. Keep $v$ if its class precedes all its neighboring classes. No edge survives, so
$$
 \sum_{v\in H'}\frac1{1+b_v}\le t,
 \qquad m^2\le t\left(m+\sum_{v\in H'}b_v\right).
$$
Write $W=\sum_v d_v^2$, $W'=\sum_{x,y}m$, $R=\sum_{x,y}\sum_{v\in H'}b_v$ and $I=\sum_i e(C_i)$. Then
$$
 W-2t^2 I\le W'\le W,\qquad (W')^2\le N^2 t(W'+R). \tag{2}
$$
Indeed the initial order sum is $W$. Each internal edge $uv$ costs at most $2h_{uv}^2$ lost memberships. The second inequality sums the order estimate and uses Cauchy. All priorities can be drawn anew for each root pair.

### Charging prediction errors

Pick any representative $r_i\in C_i$. We claim
$$
 R\le t^2\left(\sum_i d_{r_i}+
             3\sum_i\sum_{u\in C_i}|N(u)\setminus N(r_i)|\right). \tag{3}
$$
A contact between $v$ and class $i$ has a witness $u\in C_i$ adjacent to $v,x,y$. If $v,x,y$ all see $r_i$, count this contact once using $v\in N(r_i)$ and $x,y\in N(v)\cap N(r_i)$. This costs at most $t^2d_{r_i}$, regardless of whether $r_i$ was dropped. Otherwise charge one failure of the representative. For a fixed $u$ and $v\in N(u)\setminus N(r_i)$ there are at most $t^2$ root pairs. For $x\in N(u)\setminus N(r_i)$ there are at most $t$ choices of $v\in N(u)\cap N(x)$ and then at most $t$ choices of $y\in N(u)\cap N(v)$. Interchange $x,y$ for the third case. This proves (3).

Let $T_i$ be arbitrary predictions and $E=\sum_i\sum_{u\in C_i}|N(u)\triangle T_i|$. For uniform representatives, the expected sum of directed misses within a class is at most the class error (one can also use the looser bound of twice that error). Indeed a miss is either an extra entry of $u$ or a missing entry of the representative. Thus if all sizes are at least $k$,
$$
 R\le t^2(Nd/k+3E). \tag{4}
$$
The templates need not be neighborhoods or independent sets. The same proof works for a **list** of templates shared by assigned rows, provided each used template has enough rows.

### Deriving the order bound

Work in the induced graph on the union of the classes and here denote its order and mean by $N,d$. This changes the claimed order bound by only a constant. We can assume $k$ is an integer between 1 and $\lceil L\rceil$, splitting larger classes into parts of size between $k$ and $2k$ using the same predictions. Capping $k$ at $\lceil L\rceil$ adds only the first term of (1). Then $I\le Nk$.

It suffices to work on sequences $NL^2/t^3\to\infty$, where the [degree lower bound](book-pairs.md#counting-only-nonadjacent-roots) gives $d\ge(2-o(1))NL/t$ and $d\gg t^2/L$ with diverging ratio. Thus $W'\ge(1-o(1))Nd^2$ by (2). Since $d^2/N\gg t$ with diverging ratio, $N^2tW'=o((W')^2)$. Substituting (4) in (2) yields
$$
 (1-o(1))\frac{d^3}{Nt^3}\le 1/k+3\epsilon .
$$
Using the degree lower bound proves (1). In the special case of independent classes and identical rows, the original two-root edge budget is divided by the class size.

## What pairs alone force

For any matching $\mathcal M$ of nonedges use the matched pairs as classes and leave all other vertices single. No internal edges occur. Write $B_{ij}=N(i)\cap N(j)$, $q_{ij}(u)=|N(u)\cap B_{ij}|$, and
$$
 Z(\mathcal M)=\sum_{\{i,j\}\in\mathcal M}\sum_{u\in B_{ij}}q_{ij}(u)^2 .
$$
Then the class cost satisfies an exact identity,
$$
 R=\sum_{(u,v)\ {\rm oriented\ edge}} h_{uv}^2-Z(\mathcal M). \tag{5}
$$
Indeed a repeated neighbor class at $u$ saves one precisely when both $i,j$ are present and see $u$. The roots must then lie in $N(u)\cap B_{ij}$ and every such ordered pair works. The savings for different pairs add.

For any set $B$ write $w_B=\sum_{u\in B}d_u$. Intersect $B$ with one uniform neighborhood. The expected order is $w_B/N$ and the expected twice-edge count is at most $2t e(B)/N$. The random-order independence bound and Cauchy give
$$
 2e(B)\ge \frac{w_B^2}{Nt^2}-\frac{w_B}{t}.
$$
Consequently if $|B|=a>0$ and the degrees in $G$ on $B$ are at least $D$ with $aD\ge Nt$, then
$$
 \sum_{u\in B}d_B(u)^2\ge a\left(\frac{aD^2}{Nt^2}-\frac{D}{t}\right)^2 . \tag{6}
$$
We can use any such subset of $B_{ij}$ for a lower bound on the corresponding contribution to $Z$.

### Quantitative separation

Put $U=2NL/t$, $\lambda=U^3/(Nt^3)=8N^2L^3/t^6$ and
$$
 \Delta=|1-\lambda|+L^{-1/2}.
$$
Assume $\lambda\to1$. Write $y=d/U$ and $w=W/(NU^2)$. By (2) and (5),
$$
 \lambda w^2+\frac{Z(\mathcal M)}{NUt^2}\le y+\frac{U}{t^2}w,
 \qquad y\le\sqrt w . \tag{7}
$$
Also $y\ge 1-O(\log L/L)$ by the [finite independence comparison](book-pairs.md#the-finite-comparison) applied with degree ceiling $(1-C\log L/L)U$ for a sufficiently large constant $C$ if the mean were below it. The edge cap fits since this ceiling times its logarithm divided by $t$ is asymptotic to $4NL^2/t^2\gg t$. As $U/t^2=O(L^{-1/2})$, (7) first gives $w=O(1)$, then $w\le1+O(\Delta)$. In particular
$$
 \sum_v(d_v-U)^2=O(\Delta NU^2),\qquad
 Z(\mathcal M)=O(\Delta NUt^2)
$$
uniformly in the matching.

For $\Delta^{1/3}\le a\le1$ we can remove $O(\Delta N/a^3)$ vertices so all remaining degrees **in the original graph** are in $[U/2,2U]$ and every remaining pair has $h_{ij}<aU$. Indeed, first set aside the degree outliers. These have total degree $O(\Delta NU)$ by the variance bound. Also set aside vertices with at least $aU/2$ neighbors of degree below $U/2$, costing $O(\Delta N/a)$ vertices. Take a maximal matching of pairs of overlap at least $aU$ among the rest. They are nonedges since $t=o(aU)$. Each has at least $aU/2$ common neighbors of ambient degree at least $U/2$. In (6) the first term inside parentheses is at least $aU^3/(8Nt^2)=a\lambda t/8$, and $U/(2t)=o(at)$. Thus each matched pair costs $\Omega(a^3Ut^2)$ in (7). Removing the endpoints of the matching proves the assertion. In particular $a=\Delta^{1/4}$ gives the claimed uniform separation outside $o(N)$ vertices.

### Capturing neighborhoods with a list of predictions

Fix $K,\gamma>0$. If a set $T$ of size at most $KU$ captures at least $\gamma U$ neighbors of each of $j$ remaining vertices, counting loads on $T$ gives
$$
 j^2\gamma^2U/K \le 2jU+j(j-1)aU .
$$
The upper bound counts the diagonal and off-diagonal contributions separately. Taking $a=o(1)$ gives $j=O_{K,\gamma}(1)$. This proves the assertion about a list of $o(N)$ predictions. In particular, even when each row can pick its own target after seeing the graph, it cannot share one short list with a positive fraction of all rows and retain constant recall. For classes of size tending to infinity and targets of size $O(U)$, this also bounds the total captured incidences by $o(NU)$, since the outliers have negligible total degree and $\gamma$ is arbitrary.

## Returning to induced paths

For a page graph $J$ and threshold $q$ let $B_q(J)$ count ordered distinct nonadjacent pairs with at least $q$ common neighbors **in $J$**. Write $P_q(J)$ for the sum of those common-neighbor counts, so each pair contributes all its induced paths. For every fixed $0<\eta<1$, when $\lambda\to1$, there are positive constants $c_\eta,K_\eta$ such that all but at most an $\eta$ fraction of edges satisfy, at $q=t\exp(-11K_\eta\sqrt L)$,
$$
 \boxed{\quad B_q(J_e)\ge c_\eta\,\frac{t}{\Delta^{1/3}},\qquad
 P_q(J_e)\ge c_\eta\,\frac{t^2}{\sqrt L\,\Delta^{1/3}}.\quad} \tag{8}
$$
Here $p$ counts ordered induced three-vertex paths on the pages. Choose $a=A_\eta\Delta^{1/3}$ in the separation result with $A_\eta$ sufficiently large. Edges incident with removed vertices are at most an $\eta/2$ fraction for large $t$: use the degree sum of the outliers and the $2U$ degree bound on the remaining deletions.

Work in the induced graph on the retained set for the local deletion step, but continue to measure ambient degrees and common-neighbor counts in $G$. Take $X=K_\eta\sqrt L$ and $D=U/2$. The degree cutoff $D$ exceeds the required $\max(8N/b,2\sqrt{Nt})$ eventually, where $b=t/(200X)$. The [local path proof](book-paths.md#applying-the-lemma-without-a-clique-size-hypothesis) still gives at most $3Nt^2/X$ exceptional retained edges: at each root use only its retained neighbors failing the dichotomy, and all dense sets produced are then within the retained vertices. Take $K_\eta$ large enough to make this at most an $\eta/2$ fraction of all edges. Paths in the retained page graph also count in the original one.

In the many-path case $p(J_e)>t^3e^{-10X}$, pairs below $q$ contribute at most $t^2q=o(t^3e^{-10X})$. Each remaining pair contributes at most $t$ paths, so both claims follow. Otherwise the [normalized missing-pair bound](book-fibers.md#a-stronger-path-test-by-normalizing-the-hits) gives an ordered sum of $h_{ij}/\max(d_i,d_j)$ at least $m^2D/(32N)$ in a dense set of size $m\ge b/2$. Each summand is now at most $2a$, since both endpoints were retained. Every counted pair contributes at least $m/2>q$ paths. This yields
$$
 B_q(J_e)\ge m^2D/(64aN),\qquad
 P_q(J_e)\ge m^3D/(128aN)=\Omega_\eta(t^2/(\sqrt L\,a)),
$$
as claimed. For example, if $|1-\lambda|=O(1/\sqrt L)$, the respective thresholds are of order $tL^{1/6}$ and $t^2/L^{1/3}$. This is a quantile bound. It concerns a tail far beyond the [typical value](book-pairs.md#when-the-two-root-estimate-is-tight) $\sqrt{2L}$. Counting all paths without restricting the endpoints would lose this distinction.

### A test below the upper coefficient

Fix $1/2<\theta\le 1$. Either one of the following bounds, if it holds for a fixed positive fraction of edges, suffices for $N=O(t^3/L^{1+\theta})$:
$$
 B_{t\exp(-L^\theta)}(J_e)=O(tL^{1-2\theta}),
 \qquad
 P_{t\exp(-L^\theta)}(J_e)=O(t^2 L^{1-3\theta}). \tag{9}
$$
Indeed, on a putative sequence with diverging ratio, take $D=\epsilon NL/t$ and $X=cL^\theta$ as in the [normalized path test](book-fibers.md#a-stronger-path-test-by-normalizing-the-hits). Choose $\epsilon$ smaller than half the given edge fraction, then $c<\min(\epsilon/1600,1/12)$ arbitrarily small. The many-path case again suffices since $10c<1$ and $t^2e^{-10X}\gg t$. In the dense case use the upper bound one on each normalized overlap in place of $2a$. The same counting gives lower bounds of order $\epsilon c^{-2}tL^{1-2\theta}$ and $\epsilon c^{-3}t^2L^{1-3\theta}$ respectively with absolute implied constants, since $m/2$ exceeds the test threshold. Choose $c$ small enough to beat the assumed constant. This is an extra consequence of the earlier normalization independent of the separation argument.

## The gap between the two results

The path argument gives large ambient codegree relative to $t$. At $X=L^{3/4}$ its threshold $te^{3X}$ is still $t^{1+o(1)}$, far below degree $t^{2-o(1)}$. Even constant fractional overlap would not guarantee the vanishing neighborhood error in (1).

Here is a local obstruction to such an inference. Take $X=L^{3/4}$, $q=\lfloor t/(4L)\rfloor$, $r=\lceil L/X\rceil$, and use a complete $q$-partite page graph with parts of size $r$ on an edge $wv$. For each part separately use $2^r$ vertices per batch, one for each subset of the part, adjacent just to that subset. Use the same number of whole batches per part so the outside order is asymptotic to $t^3/L^{7/4}$, possible since $2^r=t^{o(1)}$. No outside vertices see $w$ or $v$ or one another. All edges respect the book cap for large $t$. The page order is $m=qr=\Theta(t/X)$, and its ordered induced path count is $m(r-1)(m-r)=\Theta(t^2/L^{5/4})$. Two distinct vertices of the same part share asymptotically half of either neighborhood and vertices in different parts share a vanishing fraction. In particular no two page rows have vanishing relative symmetric difference. The outside set is independent, so this is **not** a Ramsey counterexample. It demonstrates the missing role of the global independence cap.

## Checks

The diagnostic ran as job `book_groups_1215c` on 44 controls. It checked 19,968 ordered roots with partitions, 29,832 priority orders, 352 representative bounds, 44 arbitrary partition template bounds and 190 matched pairs. The partitions with internal edges required dropping 6,898 memberships. The saved cost in (5) was positive on 26 graphs. The finite checks do not verify the asymptotic arguments. No claim of Lean verification or priority is made.
