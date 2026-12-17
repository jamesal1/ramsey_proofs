# Marking pairs before triangle-free deletion

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. Proof flow at five. This is a finite test on the input graph. It uses the compensating weights of [biased deletion](biased-deletion.md) and keeps the reward from the independent set already selected. Independent review and Lean verification remain open.

## A path-weighted test

Let $J$ be triangle-free on $n>0$ vertices with average degree at most $d$, maximum degree at most $2d$, and $H=\log d\ge 64$. Write $c_{ij}=|N(i)\cap N(j)|$, including $c_{ii}=d_i$. Put
$$
 \tau=nH/d,\qquad
 M=\frac1{nd^2}\sum_{i,j}c_{ij}\min\{1,Hc_{ij}/d\}.
$$
Then
$$
 \boxed{\displaystyle
 \alpha(J)\ \ge\ \tau\left(1-\frac{21}{H}+\frac{M}{5248}\right).} \tag{1}
$$
In particular, for $d\to\infty$ equal to the mean degree, every sequence with $\alpha\sim n\log d/d$ and $\Delta\le2d$ needs $c_{ij}=o_{\Pr}(d/\log d)$ when sampling the endpoints of a uniform ordered two-edge walk. Indeed $\sum c_{ij}=\sum d_i^2\ge nd^2$. At codegrees around $d/H$ the contribution in $M$ is $H$ times the contribution in $\sum c_{ij}^2/(nd^3)$. A positive fraction of walks there could escape an initial unscaled second-moment test.

## A finite bound on the remaining independence budget

Fix $p=d/n$, so $\tau p=H$. On any triangle-free graph with adjacency matrix $A$ write
$$
 D_i(z)=(Az)_i/p,\qquad Q(z)=\sum_i z_iD_i(z).
$$
For $0<z\le\sqrt H/(64e\tau)$ define $a=a(z)\ge1$ by
$$
 z=\sqrt H\, a e^{-a^2}/(64\tau),\qquad G(z)=a/\sqrt H .
$$
Set $zG(z)=0$ at zero by continuity. For any vector of these weights, including zeros,
$$
 \alpha/\tau\ge 2\sum_i z_iG(z_i)-Q(z). \tag{2}
$$

To see this, maximize the right side on its compact box on each remainder. At a positive coordinate of a maximizer, differentiation gives
$$
 D_i(z)=\frac{a_i-a_i/(2a_i^2-1)}{\sqrt H}.
$$
At the upper endpoint the derivative condition gives $D_i\le0$, so equality also holds there. Choose pivot $i$ proportionally to $z_i$ and delete its closed neighborhood. Reuse the other weights. The loss in $Q$ is exactly $2\sum_{j\sim i}z_jD_j$ because the open neighborhood is independent and covers all edges incident to the pivot. Thus the expected loss in the maximum, multiplied by $\tau$, is at most the $z_i$-weighted average of
$$
 2\tau z_iG(z_i)+2H D_i(G(z_i)-D_i)
 =\frac{2a_i^2 e^{-a_i^2}}{64}+1-\frac1{(2a_i^2-1)^2}\le1.
$$
For $y=a_i^2\ge1$ use $2y(2y-1)^2e^{-y}\le8\max_{y\ge1}y^3 e^{-y}=216e^{-3}<64$. On a nonempty graph a positive objective is possible at a single vertex. Telescoping proves (2).

## Weights during deletion

We can suppose $\alpha/\tau\le2$, since $M\le2$. Start every vertex with weight $1/n$. For $0\le x\le1/16$ let $D_i=D_i(w)$ and perform these operations.

* Increase positive weights by $w_i'=H D_i w_i$ between jumps.
* At rate $\tau w_i$ select $i$ and remove its open neighborhood. Remove the pivot itself immediately afterwards.
* Whenever a positive-weight vertex reaches $D_i=4$, remove it without reward. Resolve ties successively while the threshold is reached.

All removals set weights to zero. The initial maximum normalized degree is at most two. Jumps only lower degrees, and at most $n$ events remove vertices. Let $R$ count selections and $m$ be the expected cumulative weight removed at the degree threshold. Let $W=\sum w_i$. In calculating drifts first include continuous growth and open-neighborhood deletion alone, with the selection reward, then charge pivot and threshold removals separately. In this first calculation each $w_i$ has zero drift, as does each $w_iw_j$ on an edge since no pivot hits both. In particular $\mathbb EW\le1$.

For surviving vertices write
$$
 J_i=\int_0^x D_i(s)\,ds,\quad
 g_i=\sqrt{1-J_i},\quad h=\sqrt{1-x},\quad
 w_i=e^{H J_i}/n .
$$
Here $J_i\le1/4$. The total pivot weight separately removed is at most $\alpha d^{1/4}/n\le b$, where $b=2H d^{-3/4}$. In particular $2b\le1/H$.

Test (2) at $z_i=w_i(h+(g_i-hD_i)/4)$, so $0\le z_i\le5w_i/4$. For any $0<z_i\le 2w_i$ we have $G(z_i)\ge g_i-8/H$. Indeed inserting $a=\sqrt{H g_i^2-8}\ge1$ in the definition gives a weight $w_i\sqrt{g_i^2-8/H}\,e^8/64>2w_i$. Thus the weights are admissible and the error after summing the linear terms is at most $20W/H$. For $v_i=g_i-hD_i$, the inequality $Q(wv)\le\sum w_iD_i v_i^2$ gives
$$
 \frac{\alpha}{\tau}+\frac{20W}{H}\ \ge\
 \frac R\tau+2h\sum_i w_i g_i-h^2 Q(w)
      +\frac14\sum_i w_i(g_i-hD_i)^2. \tag{3}
$$
This uses the pathwise fact that the selected set extends by any independent set of the remainder.

Define
$$
 Z=R/\tau+\sum_i w_i(1-J_i)+h^2(W-Q(w)),\quad
 S=\mathbb E\sum_i w_i(g_i-h)^2,\quad
 T=\mathbb E\sum_i w_i(g_i-hD_i)^2.
$$
In the first drift calculation $Z$ has zero drift, since the reward, history and explicit time terms give $W-Q-(W-Q)$. A separate removal of weight $w_i$ changes $Z$ by
$w_i[h^2(2D_i-1)-g_i^2]$, at least $5w_i$ at a threshold and at least $-2w_i$ otherwise. Hence $\mathbb EZ\ge 2-Q(w(0))+5m-2b$. By completing the square in (3), with $\delta=\alpha/\tau-1+21/H$,
$$
  T/4+5m+1-Q(w(0))\le\delta+S. \tag{4}
$$
In particular $\delta\ge0$ by the initial bound, and $1-Q(w(0))\le\delta$. The history derivative in $S$ is $(g_i-h)(g_i-hD_i)/(hg_i)$ per unit weight, and separate removals only decrease $S$. Since $2hg_i\ge1$,
$$
 S'\le S+T\le5S+4\delta,\qquad S(0)=0.
$$
The inequality holds in integrated form including downward jumps. Therefore $S\le4(e^{5/16}-1)\delta/5\le\delta/2$, $T\le6\delta$ and $m\le3\delta/10$. The expected total weight separately removed is at most $\delta/2$, since (3) at time zero gives $\delta\ge1/H$ and $b\le1/(5H)$.

Consequently
$$
 \mathbb E\sum_i w_i(D_i-1)^2\le 2(S+T)/h^2\le14\delta,\qquad
 \mathbb E\sum_i w_iD_i^2\le 1+15\delta. \tag{5}
$$
For the last estimate use $\mathbb E Q(w)\le1$ and $\mathbb EW\ge1-\delta/2$.

## Why the initial marks persist

Use the current normalized common weight $C_{ij}=\sum_{k\sim i,k\sim j}w_k/p$, including $i=j$. For fixed marks $0\le f_{ij}\le1$ put
$$
 A_f=\frac1p\sum_{i,j} w_iw_j f_{ij},\qquad
 B_f=\frac1p\sum_{i,j} w_iw_j f_{ij} C_{ij},\qquad
 U_f=\frac1p\sum_{i,j} w_iw_j f_{ij} C_{ij}^2 .
$$
Thus $B_1=\sum w_iD_i^2$. With the same convention of treating pivot and threshold costs separately, the two generator identities are
$$
 \mathcal L A_f=H B_f,\qquad \mathcal L B_f=H U_f. \tag{6}
$$
A pair product gains the rate of pivots hitting both ends, namely $H C_{ij}$. In the monomial for a path $i,k,j$, no pivot can hit $k$ and either end. The same calculation applies when the ends coincide. Each separate removal of weight $w_i$ loses at most $48w_i$ in $B_f$, by bounding the contribution in each of the three roles by $4^2w_i$.

Initially $B_1\ge Q(w(0))^2\ge1-2\delta$. Using (5), (6) and the separate removal costs, for every $x\le1/16$,
$$
 H\int_0^x\mathbb E U_1\,ds\le41\delta,\qquad
 B_f(0)-24\delta\le\mathbb E B_f(x)\le B_f(0)+41\delta. \tag{7}
$$
Now mark $f_{ij}=\min(1,H C_{ij}(0))$. Then $B_f(0)=M$, and crucially $A_{f^2}(0)\le HM$. The square on the mark lets us bound the pair mass using the same initial path statistic. If $M>48\delta$, (6) and (7) give
$$
 \mathbb E A_{f^2}(x)\le HM+Hx(M+41\delta)\le2HM,\qquad
 \mathbb E B_f(x)\ge M/2 .
$$
Cauchy over both the law and the ordered pairs now gives
$$
 \mathbb E U_1(x)\ge
 \frac{(\mathbb E B_f(x))^2}{\mathbb E A_{f^2}(x)}\ge\frac M{8H}.
$$
Integrate up to $1/16$ in (7). This yields $M\le128\cdot41\delta$. For $M\le48\delta$ the same conclusion is immediate, proving (1).

## Consequence for five

In a $K_5$-free graph with $\alpha<t$, write $L=\log t$ and $s_j=t^{j+1}/(j!L^j)$. For each edge $e$ let $l_e$ be its number of common neighbors and $M_e$ the statistic (1) of the graph they induce, taking $d=t$ and zero on the empty graph. Each link is triangle-free with maximum degree below $t$, so
$$
 l_e(1-21/L+M_e/5248)\le s_1.
$$
Let $\nu_2$ weight edges proportionally to $l_e^2$. Multiply by $l_e$ and sum, then use $\sum l_e^2/\sum l_e\ge\bar l$, the mean codegree over all edges. For $|G|=\Omega(s_3)$ the first two level comparisons give $\bar l/s_1\ge |G|/s_3-o(1)$. Thus
$$
 \boxed{\displaystyle
 |G|/s_3\le\frac1{1+\mathbb E_{\nu_2}M_e/5248}+o(1).} \tag{8}
$$
This uses a different experiment from the joint variance bound. One may take the stronger of the two estimates on each link. Adding both gains on the same link would require a separate argument.

## Applying the same test to pairs of pages

Use the notation and hypotheses of [the initial book count](page-pair-survival.md#the-initial-count-of-pairs-with-large-overlap), including its degree deficit $\delta=1-U/D_*$, $U\ge0.9D_*$ and $0<d_0<1$ with $\log(1/d_0)=o(L)$. In a $K_k$-free graph, $k=4,5$, count books with an unordered spine edge and ordered pages $z,w$ satisfying $l_{zw}\ge d_0 U$. Their count is at most
$$
 O\left(\frac{(\delta+1/L)nUB_0t}{d_0^{k-4}\min(1,Ld_0)}\right).
$$
At five this saves a factor $\min(L,1/d_0)$ over the earlier $d_0^{-2}$ dependence.

Indeed replace the squared-codegree sum on a triangle-free link of order $l$ by $\sum_{z\ne w}F(c_{zw})$ with $F(c)=c\min(1,Lc/t)$. By (1) at $d=t$ the new sum is $O(Vt^2(1-l/V+1/L))$, since $V=t^2/(L-4)$ and $l\le V$. Thus both totals in (5) of the book count hold with $t^2$ in place of $t^3$. For any list of nonnegative entries of mean at least $a$, the entries at least $a/2$ carry at least half the sum, so the sum of $F$ is at least $\tfrac12\min(1,La/(2t))$ times the sum of the entries.

At four, for fixed pages the entries are the vertex degrees in $J_{zw}$, of mean $\Omega(d_0t)$ and sum $2m_{zw}$. At five they are the edge codegrees in $J_{zw}$, of mean $\Omega(d_0t)$ and sum $\Omega(d_0t m_{zw})$. Both mean estimates are the ones proved in the book count. Summing the resulting lower bounds and using $B_0\asymp t$ at four and $B_0\asymp V$ at five proves the claim. When $d_0$ is fixed this gives the same order as before at five, so this count alone still allows the large-overlap contribution in the survival estimate.

## Late remainders with the actual remaining cap

Suppose a sequence approaches $s_3$. Take typical edge links as in the joint variance estimate (8), and return to that note's original, unweighted deletion experiment on each such link. At each deterministic $x=uL$ with $0\le u\le1-\epsilon$, write $b=1-u$, $q$ for the ratio of expected directed edges to expected order $N$, $n_x$ for the random order and $Y_u$ for the number selected divided by $t$. Then
$$
 Y_u=u+o_{L^1}(1),\qquad n_x/N=1+o_{L^1}(1),\qquad
 \alpha(J_x)=(b+o_{\Pr}(1))t. \tag{9}
$$
The errors are uniform in the choice of deterministic time for fixed $\epsilon>0$. No pathwise supremum is claimed.

Indeed $q=t^{b+o(1)}$, $N/q\sim t/L$, and $\mathbb E\sum_{i\in J_x}(d_i/q-1)^2=o(N)$ uniformly by the earlier estimate. Put $Z_u=n_x/N$. Outside an event of $o(1)$ mass under the law weighted by $Z_u$, the mean degree is $(1+o(1))q$. This follows by Markov with a slowly vanishing cutoff on the within-outcome mean square. The [triangle-free average degree bound](four-cycle-variance.md#finite-comparison) gives $\alpha(J_x)/t\ge(b-o(1))Z_u$ there, while pathwise $\alpha(J_x)/t\le1-Y_u$. Hence $\mathbb E(bZ_u-1+Y_u)_+=o(1)$. Also $\mathbb E Y_u=u+o(1)$ by integrating the selection rate, and $\mathbb EZ_u=1$. We conclude
$$
 \|bZ_u-1+Y_u\|_1=o(1).
$$
The compensated selection count divided by $t$ has second moment at most $1/t$ since its jumps have size $1/t$ and the expected count is at most $t$. Thus $Y_u=\int_0^u Z_v\,dv+o_{L^1}(1)$, using $LN/q\sim t$ uniformly. Subtraction of the solution $Y_u=u$ of the limiting integral equation gives
$$
 \|Y_u-u\|_1\le o(1)+\int_0^u \|Y_v-v\|_1/(1-v)\,dv.
$$
Gronwall proves (9), including the independence statement by the two bounds above.

Now trim the vertices above $(1+\eta)q$ for a sufficiently slowly vanishing $\eta$. With high probability these have total squared degree $o(n_x q^2)$, by the same mean-square bound. On the remainder apply (1) with $d=(1+\eta)q$. Its $\tau$ is $(b+o(1))t$ and the available budget is at most $(b+o(1))t$. Therefore $M=o_{\Pr}(1)$. Restoring the trimmed vertices changes the ordered walk count by $o(n_x q^2)$, by counting walks centered at a removed vertex and then walks with removed endpoints and retained center. The function $c\mapsto c\min(1,Hc/d)$ is 2-Lipschitz, so the same conclusion holds before trimming. In particular for a uniform two-edge walk at any such time,
$$
 \boxed{\qquad c_{ij}=o_{\Pr}(q/L).\qquad} \tag{10}
$$
This holds also at the initial time. A vanishing raw normalized second moment alone would only give the scale $o_{\Pr}(q)$.

## Testing the lower bound

The original cap $\alpha<t$ by itself cannot force the required second moment on late snapshots. Fix $0<b<1/2$, $q=t^b$ and $n=\lfloor tq/L\rfloor$. On $n$ vertices take edges independently with probability $L/t$. With high probability all degrees are $(1+o(1))q$ by the binomial tail bound and a union bound. For $2b<c<1$ and $k=\lceil ct\rceil$ the expected number of independent $k$-sets is at most
$$
 \exp\{k\log(en/k)-(L/t)\tbinom{k}{2}\}
 =\exp\{(cb-c^2/2+o(1))tL\}=o(1).
$$
Expected triangle and four-cycle counts are $O(q^3)$ and $O(q^4)$ respectively. Since $q^3=o(n)$, we can remove $o(n)$ vertices meeting all triangles while retaining mean degree $(1+o(1))q$ and $\alpha<ct$. We may simultaneously assume at most $Lq^4$ four-cycles, by Markov. Thus
$$
 \frac{\sum_{i\ne j}c_{ij}^2}{nq^3}
 \le O(1/q+Lq/n)=o(1/L)
$$
by counting walks with distinct ends, separating repeated middle vertices from four-cycles. For $b<1/3$ even all four-cycles can be destroyed at the same order cost. These constructions do not establish the **remaining** cap $\alpha\le(b+o(1))t$ or arise from a common parent by the prescribed dynamics.

At the remaining cap, (10) excludes a positive fraction of paths having codegree of order $q/L$ or larger. It still permits broadly spread paths with small multiplicities. For example, the pair count and path count alone allow multiplicities near one when $q^2\ll n$ by using about $nq^2$ ordered pairs. This is a numerical relaxation. Realizability under the remaining cap and compatibility across edge links are unresolved. No unconditional reduction of $1/6$ follows here.

## Checks

The finite diagnostic recomputed the open-neighborhood jumps and continuous derivatives in $Z$ and (6) with rational weights and arbitrary marks, including diagonal terms. It also checked the single-removal cost in each role. Priority-1 broker job `marked_paths_1215a` passed all 69 weighted states, 68 with positive path drift. The local and remote file hashes matched. These checks cover the generator algebra only. The complete bipartite controls have large equal-side codegrees, while the five-cycle and Petersen controls have no four-cycles.
