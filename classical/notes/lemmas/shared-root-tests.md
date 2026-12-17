# Choices made before and after the second root

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. The asymptotic assertions use [uniformity down the links](uniform-links.md), hence also [biased deletion](biased-deletion.md). These stability inputs and the deductions here have not been checked in Lean. The aim is to test the high multiplicity left open by octahedral exchanges.

## One fixed side and one arbitrary side

Use the notation of the factorial ceiling, $s_j=t^{j+1}/(j! L^j)$, $p_j=jL/t$, $L=\log t$. Suppose $G$ is $K_{m+2}$-free with $\alpha(G)<t$ and $n\sim s_m$ for fixed $m\ge2$. Choose a uniform first root $x$, put $J=N(x)$, and for an independent uniform vertex $y$ put $S_y=J\cap N(y)$, $M=p_m s_{m-1}$, $D=p_{m-1}s_{m-2}$. Write $d_B(v)=|N(v)\cap B|$.

For almost every $x$, **uniformly over all $A\subseteq J$ chosen before $y$**, put $\lambda=|A|/|J|$. Then
$$
 \mathbb E_y\left[
 \frac{\big||A\cap S_y|-\lambda M\big|}{M}
 +\frac{\sum_{v\in S_y}|d_{A\cap S_y}(v)-\lambda D|}{MD}
 \right]=o(1). \tag{1}
$$
The same holds conditioning on $y$ distinct and nonadjacent to $x$ since this has probability $1-o(1)$. In particular for any sets $B_y\subseteq S_y$ allowed to depend on both roots, the ordered edge counts satisfy
$$
 \mathbb E_y \left|e^\to(A\cap S_y,B_y)-\lambda D \,|B_y|\right|=o(MD).
$$
The estimate is one-sided in the timing of the choices. Interchanging the supremum over $A$ and the expectation over $y$ is not justified.

At four the scales are $M=2t$, $D=L$. At five they are $M=3t^2/(2L)$, $D=2t$. Taking $A=J$ gives degree concentration in mean absolute deviation including the upper tail. At four this strengthens the two first moments in the previous recount. In particular, for almost all nonedges $xy$, the common graph has $2t+o(t)$ vertices, $tL+o(tL)$ edges and independence at most $(1+o(1))t$ even just by summing degrees on either side of an independent set.

### Proof

In a row $j$ graph at its ceiling, the independent-set contact estimate extends to every subset $B$ of a single link:
$$
 \mathbb E_z\left|d_B(z)-p_j\,|B|\right|=o(p_j s_{j-1}).
 \tag{2}
$$
For $j=1$ the link is independent. Otherwise greedily partition $B$ into independent sets while at least $\epsilon s_{j-1}$ points remain. Each part can be chosen of size at least $c_\epsilon t$, by the preceding Ramsey upper bound applied at $\lfloor c_\epsilon t\rfloor$ with $c_\epsilon^j<\epsilon$. There are $O_\epsilon(s_{j-1}/t)$ parts. Sum the contact errors. The leftover costs $O(\epsilon p_j s_{j-1})$ by the maximum degree bound. Send $\epsilon$ to zero. This is uniform by subsequence selection.

Apply (2) with $j=m$ to obtain the size conclusion. For a typical $x$, all but $o(|J|)$ vertices $v\in J$ have links at the preceding ceiling. This follows by summing degrees of exceptional vertices in the parent, using the degree ceiling. In the graph on $N(v)$ the set $A\cap N(v)$ is contained in the link of $x$. Apply (2) with $j=m-1$ and $z$ uniform in $N(v)$. It gives
$$
 \mathbb E_{y\in N(v)}
 \left|d_{A\cap S_y}(v)-p_{m-1}d_A(v)\right|=o(D).
$$
For an exceptional $v$, the same expectation multiplied by $d(v)$ is at most $O(s_{m-2}^2)$: sum the degrees in $N(v)$ of the at most $(1+o(1))s_{m-2}$ points of $A\cap N(v)$, and use $p_{m-1}s_{m-1}=s_{m-2}$. Consequently averaging the errors over the original $y$ and summing over $v\in J$ costs $o(MD)$ since $nMD=s_{m-1}s_{m-2}^2(1+o(1))$.

Finally uniform cuts within $J$ imply $\sum_{v\in J}|d_A(v)-\lambda s_{m-2}|=o(|J|s_{m-2})$ by testing against positive and negative errors. Multiply by $p_{m-1}\max d(v)/n$ to replace $p_{m-1}d_A(v)$ by $\lambda D$ in the last estimate. This proves (1).

## A bound on predicting an independent choice

At a typical first root let $B_y$ be arbitrary independent sets in $S_y$. Define $\beta_y=|B_y|/M$. For each fixed $A$ as above, all the edges from $B_y$ into $A\cap S_y$ end outside $B_y$. Apply (1) to their count and use the degree estimate for $A=J$ to bound the capacity of the endpoints. With errors tending to zero in mean absolute value,
$$
 |A\cap B_y|/M\le\lambda(1-\beta_y)+o(1).
 \tag{3}
$$
One may take the best of any fixed number of candidate sets $A$ separately for each $y$ by summing their absolute errors. For such a choice $A_y$, put $\lambda_y=|A_y|/|J|$. We have $\mathbb E(\beta_y-1/2)_+=o(1)$ by (3) with $A=J$. Thus
$$
 \mathbb E_y\,\frac{|B_y\triangle(A_y\cap S_y)|}{M}
 \ \ge\ \mathbb E_y\,\frac{\hat\beta_y^2}{1-\hat\beta_y}-o(1),
 \qquad \hat\beta_y=\min(\beta_y,1/2). \tag{4}
$$
Indeed with $\beta$ clipped to $1/2$ the lower bound before minimization is $\beta+\lambda-2\min(\beta,\lambda(1-\beta))$, minimized at $\lambda=\beta/(1-\beta)$. Clipping costs $o(1)$ in mean. If $\beta_y$ approaches $1/2$ in probability then **every** such prediction has asymptotic error $M/2$, by applying (3) also to the complement of the candidate. Here and below the size conclusions may be used in expectation by (1).

At five the [typical-pair test](uniform-links.md#statements) gives $\beta_y\ge (1/2-o(1))L/t$ for maximum choices on typical pairs, a lower bound tending to zero. Thus (4) is most useful at four. It makes no claim about approximating a set of size $O(t)$ to within $o(t)$ at five.

## Fixing an edge before choosing the face

Now let $m=2$. For a typical oriented edge $uv$ put $I=N(u)\cap N(v)$, choose $w$ uniformly from $I$, and write $Y_w=N(u)\cap N(w)\setminus\{v\}$. For any $A\subseteq I$ fixed before $w$ and fixed $\epsilon>0$,
$$
 \mathbb E_w \left|\left\{z\in Y_w:\ \left|d_A(z)-L\,|A|/t\right|>\epsilon L\right\}\right|=o(t).
 \tag{5}
$$
The absolute value compares $d_A(z)$ with $L$ times $|A|/t$. In the tight triangle-free link at $u$, both $I$ and $A$ are independent. Thus there are $o(s_1)$ exceptional $z$ by contact concentration. Weighting them by $d_I(z)$ gives $o(s_1L)$ since $d_I$ is $L+o(L)$ in mean absolute deviation there, and $|I|\sim t$. Divide by $|I|$ to get (5). Even if $w$ belongs to $A$, it is legitimate to count it as a neighbor. Removing that single point changes each count by at most one.

For almost every face, fixing any bounded list at each of its edges, a linear-sized member of the list can be used on that side only if the compatible parts on **both** other sides have size $o(t)$. This follows from (5) in both orientations and the uniform triangle law, which weights the edges by $|I|\le t$. It applies equally to a shared linear-sized subset of a larger choice. It strengthens the earlier prefix test from pools of order $t^2/L$ to the other two sets of order $t$ on a face.

### Allowing errors in the list

One must distinguish losing a few points of $A$ from adding points to it. Suppose $A'_w\subseteq I\setminus\{w\}$ and $B_w\subseteq Y_w$ have no cross edges. Put $\beta_w=|B_w|/t$. For any $K\ge1$ define
$$
 R_K(w)=\frac1{tL}\sum_{x\in I\setminus\{w\}}
 (c_{xw}-KL)_+,\qquad
 c_{xw}=|N(x)\cap N(w)\cap N(u)|.
$$
Then for $A$ from a bounded list, even if chosen after $w$,
$$
 \frac{|A\setminus A'_w|}t
 \ge \frac{(|A|/t)\beta_w-R_K(w)}K-o(1)
 \tag{6}
$$
in mean negative-part error over the faces. Indeed (5) gives at least $(|A|/t)\beta_w tL-o(tL)$ edges from $A$ into $B_w$ in that sense. The point $w$ accounts for at most $t$. Each remaining contributing point lies outside $A'_w$ and sends at most $c_{xw}$ edges. Truncating proves (6).

The average tail has an exact expression at fixed $u$. In $H=G[N(u)]$ take $(v,w)$ to be a uniform ordered edge. Then
$$
 \mathbb E R_K=\frac{\sum_{x\ne w\in H}c_{xw}(c_{xw}-KL)_+}
 {2e(H)tL}.
 \tag{7}
$$
Each pair has $c_{xw}$ possible middle vertices. This squared-codegree penalty is absent from (1). It cannot simply be dropped on the basis of first-moment pair concentration.

## How much adaptation is possible at one root?

Here is a test of (1) and (4) with all the supports present simultaneously. Assume a triangle-free graph $H$ at the triangle-free ceiling, with $h\sim t^2/L$ and $\alpha(H)<t$. This input is conditional, but is itself necessary if the four-clique ceiling is attained. The argument uses the draft uniformity conclusions for $H$. Set $q=L/t$.

Take a root $x$ with link $H$. At $N\sim t^3/(2L^2)$ other vertices $y$ outside the link, independently draw two independent uniform vertices $a_y,b_y$ of $H$ with replacement, and prescribe
$$
 S_y=N_H(a_y)\cup N_H(b_y).
$$
Initially put no edges between the outside vertices. This gives a $K_4$-free incidence example with large independence number. It is not an avoiding graph. The following properties hold simultaneously with probability tending to one.

* Most $S_y$ have order $(2+o(1))t$ and are bipartite with two independent parts of order $(1+o(1))t$ each. The maximum independent size is at most $t$ by the cap in $H$.
* Every vertex of $H$ belongs to at most $(1+o(1))t^2/L$ of the sets and almost every vertex attains this asymptotically. Every edge belongs to at most $(1+o(1))t$ sets and almost every edge attains this asymptotically. A typical pair of vertices in $H$ belongs to $(2+o(1))t$ sets.
* Formula (1) holds at $x$ with $y$ uniform over the outside vertices, uniformly in $A$. In particular even though every support is bipartite, no bounded list of cuts of $H$ predicts its two sides with an asymptotic advantage over chance.

For the first assertion the degrees in $H$ are typically $\sim t$ and the expected overlap of two neighborhoods is $O(L)$ by the degree bound. Their union splits by assigning overlaps to one part. For $v\in H$ the membership probability is $2d_v/h-(d_v/h)^2$. For $v,w\in H$ put $c=|N_H(v)\cap N_H(w)|$. Their joint probability is
$$
 2c/h-(c/h)^2+2(d_v-c)(d_w-c)/h^2.
$$
On edges $c=0$, whereas for typical pairs $c\sim L$ by link uniformity. The incidence counts follow by binomial concentration at scale $t^2/L$ for vertices and $t$ for edges and typical pairs. The polynomial union bounds follow for instance by using random error $t^{-1/5}$ times the respective scale.

For (1) first work in expectation over one pair of anchors. For arbitrary $A\subseteq H$ put $\lambda=|A|/h$. Cut uniformity gives $|A\cap N_H(a_y)|=\lambda t+o(t)$ in mean absolute error, uniformly in $A$. Subtract the negligible overlap to obtain the size conclusion. Put $I=A\cap N_H(b_y)$. For every $v\in N_H(a_y)$, all its contacts in $A\cap S_y$ are in $I$ by triangle-freeness. Conditional on $b_y$, the expected sum over $v\in N_H(a_y)$ of the deviations from $q|I|$ is bounded by
$$
 (t/h)\sum_{v\in H}\left|d_I(v)-q\,|I|\right|=o(tL)
$$
by the independent-set contact estimate. Replace $q|I|$ by $\lambda L$ by the size conclusion, and reverse the roles to cover the union.

To obtain a single realization for all $2^h$ choices of $A$, apply the bounded-variable concentration inequality to the normalized size errors and the normalized sum of **shortfalls** $(\lambda L-d_{A\cap S_y}(v))_+$ on $S_y$. These variables are bounded by an absolute constant. For each fixed tolerance the tail is $\exp(-\Omega(N))$ and $N/h\to\infty$. One may take a vanishing tolerance with squared value much larger than $h/N$. For the upper errors, the mean of $\sum_{v\in S_y}d_{A\cap S_y}(v)$ is the sum of empirical edge multiplicities divided by $N$ over directed edges starting in $A$. From the simultaneous upper bound on edge multiplicities it is at most $(1+o(1))|A|t^2/N\le 2\lambda tL+o(tL)$. Together with the size bound this controls the positive deviations uniformly. This argument does not union bound an unbounded upper tail.

## What changes on edges outside the link

Suppose again that a full parent at the four-clique ceiling exists. For a typical fixed $x$, write $H=G[N(x)]$ and take $y,z$ outside $H$ and different from $x$. If for each $y$ we choose **any** independent $I_y\subseteq S_y$, the following estimates hold jointly with $L^1$ errors in the indicated sampling laws:
$$
 \begin{array}{ll}
 |I_y\cap S_z|=2q|I_y|+o(L),& y,z\text{ uniform independently},\\
 |I_y\cap S_z|=q|I_y|+o(L),& yz\text{ a uniform ordered outside edge}.
 \end{array} \tag{8}
$$
The first assertion is exactly the global contact estimate. For the second apply its triangle-free version in the link of $y$, where $I_y$ is independent. A small exceptional set of roots $y$ requires care. For every $y$ the sum over its neighbors of $|I_y\cap S_z|$ is at most $|I_y|t\le t^2$ since $I_y\subseteq N(y)$ and edge codegrees are capped by $t$. Thus exceptional roots have negligible total cost. Restricting to outside edges discards a vanishing fraction of the edge measure. The estimates allow $I_y$ to depend on the entire graph, provided the same set is used at all $z$.

Apply (8) when for almost every outside vertex there is an **exact** representation $S_y=N_H(a_y)\cup N_H(b_y)$ and the two sets have size $(1+o(1))t$ and intersection $o(t)$. This includes the preceding model if the outside completion keeps all root incidences. The hypotheses on sizes also follow from exact representation and $|S_y|\sim2t$. For the two sampling laws form the $2$ by $2$ matrix
$$
 C(y,z)_{ij}=|N_H(i)\cap N_H(j)|/L,\quad
 i\in(a_y,b_y),\quad j\in(a_z,b_z).
$$
With high probability **every row sum and every column sum** is $2+o(1)$ on an independent pair, and $1+o(1)$ on an outside edge. Indeed summing a row double counts only the overlap at $z$. Its intersection with $S_y$ is $o(L)$ in probability by (8) applied to that independent overlap, setting it to empty for exceptional roots. Apply symmetry for columns. The only use of exact representation is to avoid uncontrolled extra contacts from points outside $S_y$ or $S_z$.

Consequently on almost every outside edge the normalized matrix is within $o(1)$ entrywise of
$$
 \begin{pmatrix}u&1-u\\1-u&u\end{pmatrix},\qquad 0\le u\le1.
$$
In particular it requires **two disjoint small entries**. For fixed $0<\eta<1/2$ put
$$
 \delta_H(\eta)=\Pr_{i,j\ {\rm uniform\ in}\ H}
 \left(|N_H(i)\cap N_H(j)|\le(1/2+\eta)L\right).
$$

For the independently drawn anchor model, a necessary condition for an outside completion at the ceiling, with $x$ required to have typical support sizes, is
$$
 \boxed{\delta_H(\eta)\ \ge\ (1-o(1))\sqrt{L/t}.} \tag{9}
$$
Precisely, with high probability over the assignments, any such sequence of completions obeys (9). For two distinct rows, the chance that either diagonal of the matrix consists of small entries is at most $2\delta_H(\eta)^2$ because each diagonal uses four independent anchor draws. The empirical proportion of these candidate pairs differs from its expectation by $o(q)$ with high probability: only pairs sharing a row can covary, so variance is $O(1/N)=o(q^2)$. The outside graph must have edge density $(2+o(1))q$. All but a vanishing fraction of these edges must be candidate pairs, proving (9). This bound does not assume independence between the assignments and the choice of outside edges.

A sharper test uses the actual probability that all four row and column sums are within any fixed tolerance of one. The same variance argument requires this probability to be at least $(2-o(1))q$. The inequality (9) uses only the lower tail at one cutoff. Neither density test is sufficient to complete the outside graph, and (9) does not apply to arbitrary dependent anchor assignments.

## A restriction inside every large collection of labels

Continue with independently drawn anchors. For $W\subseteq H$ let
$$
 d_W(s)=\max_{i\in W}
 \frac{|\{j\in W:|N_H(i)\cap N_H(j)|\le sL\}|}{|W|}.
$$
Fix $0<\lambda<1/2$, $0<\epsilon<\lambda/3$, and a positive constant minimum fraction for $|W|/h$. A necessary condition with high probability over assignments is
$$
 \boxed{2d_W(\lambda)^2+
 \min\{d_W(1-\lambda+\epsilon)^3,\,
 2d_W(1/2+\epsilon)^2d_W(1-\lambda+\epsilon)\}
 \ \ge\ (2-o(1))q.} \tag{10}
$$
In particular whenever $d_W(1/2+\epsilon)=O(\sqrt q)$ and $d_W(1-\lambda+\epsilon)=o(1)$, one needs $d_W(\lambda)\ge(1-o(1))\sqrt q$. With $\lambda=0.1$ this demands partners sharing at most a tenth of the typical number of neighbors.

To prove (10), retain outside vertices with both labels in $W$. Their fraction tends to $(|W|/h)^2$ in the sense of a vanishing difference. By uniformity in the full parent, their internal ordered edge density must be $(2+o(1))q$. Conditional on retention the labels are independent uniform draws in $W$. Except for a negligible fraction of the edges the matrix sums in (8) differ from one by at most $\epsilon/4$. Its opposite entries differ by at most $\epsilon/2$. Either both entries of one diagonal are at most $\lambda$, or the minimum exceeds $\lambda-\epsilon/2$ and all four entries are at most $1-\lambda+\epsilon$. In this latter case both entries of at least one diagonal are also at most $1/2+\epsilon$.

The first alternative costs at most $2d_W(\lambda)^2$ in probability. For the second one may impose three of the four inequalities at the larger threshold, ignoring the fourth. These are the edges of a tree on four independent draws, so successive exposure away from a root gives the cube bound. Alternatively use a small diagonal and one connecting inequality, again a tree. The two choices of diagonal give the factor two. The variance argument in (9) applies to the empirical density. For fixed parameters choose a minimizing $W$ in the deterministic template **before** drawing the labels. This proves the minimum requirement without a union bound at the shrinking edge density.

There is also a version using just the median-scale cutoff in (9). On every such $W$ the **mean** fraction of partners in $W$ at threshold $1/2+\epsilon$ must be at least $(1-o(1))\sqrt q$, by the same two independent diagonal pairs. In particular all but $o(h)$ labels in $H$ must individually have at least $(1-o(1))h\sqrt q$ partners in $H$ at this cutoff. For the last assertion, if a positive fraction of labels had degree at most $(1-\gamma)h\sqrt q$ for fixed $\gamma>0$, consider rows with both labels there and count candidate **neighbors among all rows**. The probability conditional on these two labels is at most $2(1-\gamma)^2q$. Summing over the positive fraction of such rows contradicts their combined degree at the ceiling, again by the shared-row variance bound. This last argument is needed because normalization by $|W|$ alone would lose the fraction of low-degree labels.

## Repeating the triangle test until it stops

There is a general stability argument independent of the choice of labels. In any row $m\ge2$ as in (1), put $U=s_{m-1}$ and $T=s_{m-2}$. Mark **any** $o(nU)$ edges as forbidden. Fix $0<\rho<1$. Delete the marked edges and repeatedly perform either of the following operations while possible.

* Remove a vertex of current degree below $(1-\rho)U$ and all its incident edges.
* Remove an edge with fewer than $(1-\rho)T$ current common neighbors.

**In every deletion order only $o(nU)$ edges and $o(n)$ vertices are lost.** Thus both lower bounds can be imposed simultaneously on the whole surviving graph. By a diagonal choice one can also take $\rho$ tending to zero sufficiently slowly. The result uses uniform cuts in the parent and inside typical links. Almost maximal total triangle count by itself would give a much weaker deletion threshold.

### General form for all clique sizes

Consider the family of all cliques up to size $m+1$, including their subcliques. Put $U_j=s_{m-j}$ for $0\le j\le m$, and let $M_j$ count unordered $j$-cliques, with $M_0=1$. Then $(j+1)M_{j+1}\sim M_jU_j$. Each $j$-clique has at most $(1+o(1))U_j$ one-vertex extensions and almost all have $(1+o(1))U_j$ by [link uniformity](uniform-links.md#tightness-in-every-preceding-row). Here and throughout the proof a clique counts as an extension only while retained in the family.

Mark an arbitrary $o(M_j)$ cliques at each size $1\le j\le m+1$. Delete them and every clique containing one of them. For $1\le j\le m$, repeatedly delete any retained $j$-clique with fewer than $(1-\rho)U_j$ retained extensions, together with every clique containing it. Then **at every size $j$ the total deleted is $o(M_j)$**. When larger cliques can be marked separately, the output is a family closed under subsets, which need not contain every clique of its surviving graph. When marks are only vertices and edges and only the first two sizes are tested, this gives the graph assertion above.

### Proof

First impose stricter thresholds $(1-a_j)U_j$, with $a_m=\rho$ and $a_{j-1}=a_j/(8j)$ down to $j=1$. Always choose a deficient clique of smallest size. Stop for analysis if the number of deleted vertices first reaches $\lceil a_0 U_0\rceil$. We will see that this cannot occur. A **direct** deletion is a clique chosen for deficiency or marked initially. Other losses are due to containment.

For each $(j-1)$-clique $A$ let $F_A$ consist of the first $\lceil 2a_{j-1}U_{j-1}\rceil$ points $w$ for which $Aw=A\cup\{w\}$ is lost, or all such points if fewer. Order simultaneous losses arbitrarily. For $A$ empty take all vertices lost up to the stopping time. For almost every $A$ the ambient graph on its common neighbors has uniform cuts at density $U_j/U_{j-1}$, so
$$
 \sum_{v\in N(A)}
 \left|\,|N(v)\cap F_A|-\frac{U_j}{U_{j-1}}|F_A|\,\right|
 =o(U_{j-1}U_j).
$$
Here $N(\varnothing)=V(G)$. These bounds apply to the retrospectively selected sets by uniformity. Thus only $o(M_j)$ incidences $(A,Av)$ can have $|N(v)\cap F_A|>3a_{j-1}U_j$, counting all incidences at atypical $A$ as exceptional by the extension ceiling.

Count the direct deletions in **decreasing** order of size. At size $m+1$ only the marks count. Suppose the direct losses at size $j+1$ are $o(M_{j+1})$. All but $o(M_j)$ original $j$-cliques have fewer than $a_jU_j/4$ directly deleted extensions, by incidence counting. Exclude these exceptional cliques, the marks, the exceptional incidences just bounded, and the $o(M_j)$ cliques with fewer than $(1-a_j/4)U_j$ original extensions.

Suppose a remaining $j$-clique $C$ is chosen for direct deletion. Just before this step each of its nonempty immediate subcliques $A=C\setminus\{v\}$ is retained and meets its threshold by the choice of smallest size. Hence at most $(a_{j-1}+o(1))U_{j-1}$ of its original extensions have been lost, all included in $F_A$. For empty $A$ the same inclusion holds by the stopping rule.

Any lost extension $Cw$ that was not directly deleted contains a lost proper subclique. This subclique must contain $w$ since $C$ is still present. It omits some $v\in C$, so $(C\setminus\{v\})w$ was lost as well. Thus $w\in F_{C\setminus\{v\}}\cap N(v)$. In total these losses cost at most $3j a_{j-1}U_j$. The retained extension count is at least
$$
 (1-a_j/4-a_j/4-3j a_{j-1})U_j
 =(1-7a_j/8)U_j,
$$
a contradiction. This proves the induction. All vertex losses are direct, so the stopping threshold cannot be reached. Passing back up the sizes, all losses are negligible because the extension ceilings bound the number of larger cliques containing each directly lost subclique.

Finally the surviving family satisfies every original threshold. In any order of the original procedure no first member of this family can be lost, since its extensions in the family are still present. The same argument allows omitting any of the tests. This proves the result in every order.

### Simultaneous contact estimates

As an application without labels, choose a bounded number of independent sets $I_C\subseteq N(C)$ separately at each original $j$-clique, $0\le j<m$. The choices may depend on the whole graph. For a typical $C$, the contact estimate inside its link gives
$$
 \left|\,|N(w)\cap I_C|-p_{m-j}|I_C|\,\right|=o(L)
$$
for all but $o(U_j)$ extensions $w$, with the tolerance tending to zero sufficiently slowly. Mark all failing extensions and all atypical cliques. This costs $o(M_{j+1})$ marks at the extension level by the uniform caps. Pruning now enforces the estimate on **every retained extension at every level** while preserving near-maximal branching. The contact counts here refer to the original graph and originally chosen sets. Changing those sets after pruning would require a new argument.

### A test on the labels alone

For the independent anchor model let $\Omega=H^2$ with uniform probability $\mu$. Fix a positive tolerance for the matrix sums. Start with the symmetric relation $P_0$ on $\Omega$ where all row and column sums are within that tolerance of one. Write $P(i)$ for the allowed partners of a type $i$. Fix $0<\gamma<1$. At each round keep only pairs $ij\in P$ for which
$$
 \mu(P(i)),\,\mu(P(j))\ge (2-\gamma)q,
 \qquad
 \mu(P(i)\cap P(j))\ge (2-\gamma)q^2.
$$
Let $P_*$ be the stable relation. A necessary condition with high probability for a completion at the ceiling is
$$
 \boxed{(\mu\times\mu)(P_*)\ge (2-o(1))q,\qquad
 \mu\{i:P_*(i)\ne\varnothing\}=1-o(1).} \tag{11}
$$
In addition, for independent uniform types $i,j$,
$$
 \Pr\!\left\{\mu(P_*(i)\cap P_*(j))\ge (4-\gamma)q^2\right\}=1-o(1).
 \tag{12}
$$
Thus a random pair needs twice the common mass required of an edge, even after all rounds of pruning.

To see this, mark all edges touching $x$ or $H$ and all outside edges failing $P_0$. They are $o(nU)$ by (8) and the degree ceiling. Apply the stability argument with $\rho=\gamma/8$. At four $U/N\sim2q$ and $T/N\sim2q^2$. The relations at **every** round are deterministic functions of the template, with at most $|\Omega|^2$ strict decreases. For each type or type pair and each round, the number of sampled rows in the indicated partner set or intersection is binomial. For a mass below the relevant threshold the probability of reaching $(1-\rho)U$ or $(1-\rho)T$ respectively is at most $\exp(-\Omega_\gamma(t))$ by binomial upper tails. This permits a polynomial union bound. Inductively every surviving actual edge passes every round, since its surviving neighbors and common neighbors supply the required counts. The two conclusions of (11) follow by the variance estimate from (9) and concentration of the fraction of rows with nonempty partner set.

For (12) the original graph gives $(2+o(1))t$ common neighbors on typical pairs by (1). Deleting $o(nU)$ edges destroys at most $o(nU^2)=o(n^2t)$ ordered paths of length two. Thus all but a vanishing fraction of outside pairs still have $(2+o(1))t$ common neighbors in the surviving graph. The same binomial argument at threshold $(4-\gamma)q^2$, now comparing with $(2-\gamma/4)t$, transfers this to the stable relation, and the empirical fraction of failing pairs concentrates about its expectation. No independence of actual edges is used.

There is a deterministic variant of (11) and (12) for dependent assignments with the same exact representations and typical sizes. Take $\mu$ to be the empirical distribution of the ordered anchor pairs. Assign arbitrary types to the exceptional rows and mark all their incident edges. In each round the number of rows in a partner set is exactly $N$ times its mass, so the surviving graph passes every test directly. The path count gives (12) under the empirical product measure. This variant does not turn the four coordinates into independent labels as required for (9).

## What remains

The [second-link triangle count](reversed-labels.md) now strengthens (9) by a factor of $(4/3)^{1/4}$ for independent assignments. It also gives a [test without labels](reversed-labels.md#a-test-without-labels) using all the forbidden cliques that compete for the same outside edges.

The full graph test requires unusual intersections at both ends of an edge simultaneously. The fixed-root example meets the one-sided tests before outside edges are supplied. A link failing any of (9)–(12) permits no such completion with typical independent assignments. The available first-moment uniformity gives only $o(1)$ for each fixed lower tail, which is compatible with the lower bounds in (9) and (10). It does not imply a small enough rate, ensure that every support is a union of two neighborhoods, or force independent labels. For arbitrary assignments the deletion argument still applies directly to the graph of eligible pairs of actual rows. A general argument still needs a quantitative restriction on the joint laws in (8), or a way to rule out configurations where both sides adapt to the last root.
