# Repeated choices of roots and triangle vertices in a book-free graph

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft, 15 December 2026. Proof flow. This combines the [induced path dichotomy](book-paths.md), [shared neighborhoods](shared-neighborhoods.md), [first-deletion count](book-pairs.md#repeatedly-deleting-edges-with-few-clique-extensions) and packing argument. It depends on the draft asymptotic estimates. The finite removal counts below are elementary. No Lean verification is claimed here.

## What survives

Let $G$ have $N$ vertices, $M>0$ edges, at most $t-1$ common neighbors per edge and $\alpha(G)<t$. Write $L=\log t$. An incidence $(T,P)$ consists of a triangle $T$ and a nonedge $P=\{y,z\}$ joined completely to $T$. The five vertices induce $K_5$ minus an edge. Call the three edges of $T$ central. Equivalently $T$ is a triangle in $H_{yz}=G[N(y)\cap N(z)]$.

For an integer $s\ge1$, prune the family of all incidences repeatedly using both rules below.

1. Fix $P$ and a central edge $e$. If fewer than $s$ choices of the third triangle vertex remain, delete all incidences with these choices of $P,e$.
2. Fix $T$. If the remaining pairs $P$ for this triangle have matching number less than $s$, delete all incidences with this triangle.

Call the final family $\mathcal R_s$. Thus a triangle permits at least $s$ vertex-disjoint choices of the two roots together. With the roots fixed, each of the three triangle vertices can be replaced in at least $s$ ways, counting the current choice. Every resulting incidence obeys the same rules. This is a simultaneous conclusion in one family across the graph.

For $X\to\infty$, $X\le L/12$, put
$$
 b=t/(200X),\quad g=\max(8N/b,2\sqrt{Nt}),\quad
 s=\lfloor te^{-11X}\rfloor .
$$
Then
$$
 \boxed{\#\{e:\ e\text{ is central in no member of }\mathcal R_s\}
 \le N(3t^2/X+g)+7M e^{-X}.} \tag{1}
$$

In particular, if $X=o(L)$ and $NLX/t^3\to\infty$, **almost every edge** is central in this same family. In the test at exponent $7/4$, take $X=L^{3/4}$ and $s=t^{1-o(1)}$. In each used $H_{yz}$, the graph of surviving central edges has at least $s$ surviving triangles through every edge. Conversely, a surviving triangle occurs in at least $s$ such graphs with mutually disjoint root pairs.

The conclusion also gives a Ramsey criterion. Suppose for some fixed $0<\gamma<1$ a positive fraction of edges are absent as central edges after pruning at $s=\lceil t^{1-\gamma}\rceil$. Then $N=O(t^3/L^2)$. Indeed, if $NL^2/t^3\to\infty$, use $X=cL$ for arbitrarily small fixed $0<c<\min(1/12,\gamma/11)$. Then the threshold in (1) is larger than the tested threshold. By the [whole-graph degree lower bound](book-pairs.md#counting-only-nonadjacent-roots), $2M/N\ge(2-o(1))NL/t$, so the fraction absent at the larger threshold is at most $1600c+o(1)$. This contradicts any fixed positive fraction by choosing $c$ small enough. Likewise, for $1/2<\theta<1$, missing a positive fraction at threshold $\lceil t\exp(-L^\theta)\rceil$ implies $N=O(t^3/L^{1+\theta})$ by using $X=L^\theta/12$.

## The finite charge

A subfamily satisfying the thresholds protects itself during any removal order. This follows inductively because its own choices still witness each threshold whenever it is contained in the current family. The terminal family is therefore unique and decreases as $s$ increases.

Rule 1 has at most $M\binom t2$ different keys $(e,P)$, since both roots are pages of $e$. A key spends fewer than $s$ incidences when deleted. For rule 2 there are at most $Mt/3$ triangles, by counting their edges. For a fixed triangle at its removal, the endpoints of a maximal matching of its remaining pairs cover all those pairs. Fewer than $2s$ endpoints suffice, each with at most $t$ possible partners since all are common neighbors of any edge of $T$. Charge each incidence just at its first removal. Hence
$$
 \#\text{removed}\ \le\ \left(\tfrac12+\tfrac23\right)Mt^2s. \tag{2}
$$
This count requires no upper bound on independence.

For each edge $e$, the ordered induced three-vertex path count $p(J_e)$ on its pages is twice the number of incidences with $e$ central. Each removed incidence costs two paths at each of its three central edges. Thus the number of edges losing all their paths despite $p(J_e)>t^3e^{-10X}$ is at most $7M e^{-X}$. This handles the first alternative of the induced path dichotomy.

There is also a **single-vertex version** of rule 2. Fix $T$ and one root $y$, and delete if fewer than $s$ choices of the other root remain. The charge from this rule is at most $Mt^2s/3$. This stronger individual replacement requirement is useful for the many-path alternative. It is a different test from the matching test at the same threshold. A graph of minimum positive degree $2s$ on its nonisolated vertices has a matching of size at least $s$, since endpoints of a maximal matching cover all edges and an unmatched nonisolated vertex would need $2s$ neighbors among them. If every nonisolated vertex is matched the conclusion follows from their number. Thus the single-vertex family at $2s$ is contained in $\mathcal R_s$.

## Why the dense alternative survives

Take the second alternative of the [induced path argument](book-paths.md#result) at $e=wv$. Let $u$ be the center in its page graph, so $w,v,u$ form a triangle complete to $C$. Write $m=|C|\ge b/2$. There are at most $t^2e^{-6X}$ ordered missing pairs inside $C$, and a matching of size at least $m/4$ among missing pairs of ambient codegree above $te^{3X}$.

Discard vertices missing more than $m/100$ others in $C$. This removes at most $100t^2e^{-6X}/m=o(m)$ vertices and leaves a matching of size at least $m/5$. Use the remaining set $C_0$ together with $w,v,u$. Take every incidence there whose pair is from this matching. For a fixed triangle occurring in this family, at most $3+3m/100$ matched pairs touch its vertices or fail a required adjacency. Thus at least $m/10$ disjoint pairs remain. For a fixed pair and central edge, at least $|C_0|-4-4m/100$ choices in $C_0$ complete the triangle and see both roots. Both numbers exceed $s$ eventually. Hence the family protects itself from both removals. In particular $wv$ survives. Together with the exceptional edge count in the path lemma and (2), this proves (1).

There is a further restriction in this alternative. Make a graph on the matched pairs, joining two when some cross edge is absent. With $k\ge m/5$ pairs there are at most $t^2e^{-6X}/2$ edges. The greedy independence bound gives at least
$$
 \frac{k^2}{k+t^2 e^{-6X}}\ \ge\ e^{5X}
$$
pairs for large $t$, since $k\ge t/(2000X)$ and $X\le L/12$. These vertices induce a complete multipartite graph with parts of size two, completely joined to the triangle $w,v,u$. Each missing pair has ambient codegree greater than $te^{3X}$. This extraction alone need not retain $s$ pairs. The protection argument uses the larger matching before extraction.

## A stronger path test by normalizing the hits

This part uses the degree normalization idea in [shared centers](shared-centers.md#counting-all-shared-centers) directly on the ambient neighborhoods. It does not use the multiple-hit inequality with independence cap $t$.

For any $D\ge g$, we can insist that **all vertices of $C$ have ambient degree at least $D$**, by allowing $N(3t^2/X+D)$ exceptional edges in the original dichotomy. Indeed in the [link restriction](book-paths.md#applying-the-lemma-without-a-clique-size-hypothesis) take just neighbors of degree at least $D$ failing the strengthened dichotomy. The same proof finds $C$ inside this restriction or bounds the number of such neighbors by $3t^2/X$.

Use $B=C_0$ after the trimming above, and set $a=|B|\ge m/2$. For each ambient vertex $x$ put
$$
 \ell_x=\sum_{y\in B\cap N(x)}D/d_y,
 \qquad h_{yz}=|N_G(y)\cap N_G(z)|.
$$
The loads sum to $aD$, and each summand is at most one. Cauchy gives
$$
 \frac{a^2D^2}{N}
 \le\sum_x\ell_x^2
 =\sum_{y\in B}\frac{D^2}{d_y}
  +\sum_{y\ne z\in B}\frac{D^2h_{yz}}{d_y d_z}.
$$
The diagonal costs at most $aD\le a^2D^2/(2N)$ since $aD\ge2N$. Adjacent pairs cost at most $a^2t\le a^2D^2/(4N)$. Missing pairs with $h_{yz}\le te^{3X}$ cost at most $t^3 e^{-3X}=o(a^2t)$. Each remaining term is at most $D h_{yz}/\max(d_y,d_z)$. Therefore over ordered missing pairs in $B$ with $h_{yz}>te^{3X}$,
$$
 \boxed{\displaystyle
 \#\text{pairs}\ \ge\ \sum\frac{h_{yz}}{\max(d_y,d_z)}
 \ \ge\ \frac{a^2D}{8N}.} \tag{3}
$$
All these pairs can be retained in the protected family above. Include every incidence on the same vertex set with such a pair. The old matching still supplies the disjoint choices for every triangle, and the same lower bound on third vertices works for every new pair.

Each counted pair sees at least $m/2$ common neighbors in $C$. Thus $p(J_e)\ge m^3D/(64N)\ge b^3D/(512N)$ in this alternative. The first alternative already exceeds this bound for $D$ of order $NL/t$ and $X\le L/12$.

**Tradeoff.** Fix $1/2<\theta\le1$. If a fixed positive fraction of edges have
$$
 p(J_e)=O(t^2/L^{3\theta-1}),
 \qquad\text{then}\qquad N=O(t^3/L^{1+\theta}). \tag{4}
$$
To prove this suppose the fraction is at least $\eta>0$, the path constant is $K$, and $NL^{1+\theta}/t^3\to\infty$ along a sequence. Set $D=\epsilon NL/t$ with $0<\epsilon<\eta/2$ fixed, then $X=c L^\theta$ with $0<c<\min(1/12,\epsilon/1600)$ fixed. Eventually $D\ge g$ since $NL^2/t^3\to\infty$. At most an $\epsilon+o(1)$ fraction of edges are exceptional by the whole-graph degree lower bound. On every other edge
$$
 p(J_e)\ge\frac{\epsilon}{512\cdot200^3 c^3}\frac{t^2}{L^{3\theta-1}}.
$$
Choose $c$ small enough to exceed $K$ in the coefficient. This is a contradiction. In particular at $\theta=3/4$ the sufficient upper threshold increases from $O(t^2/L^{3/2})$ to $O(t^2/L^{5/4})$. Equivalently, above the $7/4$ scale with diverging ratio, $p(J_e)L^{5/4}/t^2$ tends to infinity in probability. The gain comes from charging large-codegree pairs in units of the larger endpoint degree instead of counting just the matching. It does not supply the required upper bound on path counts.

## Comparing the two layers of the root count

This is where [counting only nonadjacent roots](book-pairs.md#counting-only-nonadjacent-roots) still leaves slack. Let $d=2M/N$ and let
$$
 \rho_s=\frac1{Mt^2}\sum_{e\in E(G)}
 \#\{(y,z):\exists (T,\{y,z\})\in\mathcal R_s,\ e\subset T\}
$$
count distinct ordered root pairs per edge. Write $\beta,\kappa$ as in that note. For $N\sim Ct^3/L^{3/2}$ with fixed $C>0$,
$$
 8C^2\le \beta-\kappa-\rho_s+o(1). \tag{5}
$$
Indeed use ordered uniform roots, zeroing out equal or adjacent roots. Delete vertices of degree at least $s$ inside each $H_{yz}$. Every counted edge in $\rho_s$ is lost, because each of its ends sees the third vertices of at least $s$ triangles. Thus the new expected twice-edge count is at most $dt^2(\beta-\kappa-\rho_s)/N$. The loss of expected order is at most $dt^2/(Ns)=o(t)$, since $d=O(t^2/\sqrt L)$ and $s\ge\lfloor t^{1/12}\rfloor$. The retained expected order is at least $d^2/N-o(t)$ by the same initial root count. Applying the random-order independence bound and $d\ge(2-o(1))NL/t$ proves (5).

For comparison, (1) requires at least $2s$ ordered pairs on each covered edge. Even $2s$ per edge contributes just $2s/t^2$ to $\rho_s$. In the single-vertex family at threshold $s$, a surviving triangle supports at least $s(s+1)$ ordered pairs, still a vanishing fraction at our threshold. At $C=1/\sqrt8$, the combination of (1) and (5) therefore forces almost every edge to occur in $\mathcal R_s$, even though the family uses a vanishing fraction of all page pairs. The same estimates do not give a contradiction. A bound on how much of the full pair supply must be used would test the coefficient. A change of exponent needs quantitative control below the coefficient scale too.

### How sparse can the family be?

The factor $2s/t^2$ is essentially sharp for the two removal rules alone. For $t\ge2s+6$ remove a matching of size $s+3$ from $K_{t+1}$. The resulting graph has independence number two and at most $t-1$ pages per edge. Every triangle misses at least $s$ whole matching edges, all of which are eligible pairs. For a fixed pair and a central edge there are at least $t-5\ge s$ choices of the third vertex, excluding the pair, the edge and the two possible missing partners of the ends of the edge. Every incidence survives. Every edge is central, but each has only $s+1$ to $s+3$ possible unordered pairs, so $\rho_s\le 2(s+3)/t^2$. This example has small order and its missing pairs have only $t-1$ common neighbors. It does not meet the dense alternative's ambient codegree requirement. It shows exactly what is lost by forgetting that requirement.

## Portfolio review

| Input | What transfers to books | Limitation |
|---|---|---|
| [Shared neighborhoods](shared-neighborhoods.md) and [clique peeling](book-pairs.md#repeatedly-deleting-edges-with-few-clique-extensions) | Count incidences at all three central edges and pay once at the first weak restriction, as in (2). | Counts of paths alone do not protect a matching when its individual partners are unique. |
| Attachment packing, joint root incidences and paired pages | Shared choices and a matching cover handle the dense case. The graph on matched pairs detects a large induced multipartite subgraph. | The asymptotic incidence estimates for clique-free links do not follow for book-free links. Only the selection and counting ideas were used. |
| [Shared centers](shared-centers.md#counting-all-shared-centers) and [localized two-hit deletion](local-two-hit.md) | The finite inequalities apply with appropriate local caps. | In a link the set being hit can have size at most $t$. Using just the global independence cap $t$ makes $t\le (b/8)^j |S|$ impossible for $b<1$. The existing localized theorem also needs an edge codegree bound and a four-root independence bound at its chosen scale. |
| [Marked paths](marked-paths.md), [page-pair survival](page-pair-survival.md) and joint variance | The degree variance and pair counts identify the concentration to measure, leading to (5). | The triangle-free link estimates or the clique-size induction used to control the error terms are missing here. In fact a common neighborhood in the surviving family necessarily contains triangles. |
| [Group capture](group-capture.md) and [paired reconstruction](paired-reconstruction.md#separation-of-full-neighborhoods) | Natural candidates for limiting reuse of the same pairs. | Their contact and separation conclusions assume factorial-scale clique-free graphs. Even $te^{3X}$ common neighbors need not imply nearly equal ambient neighborhoods of typical degree of order $t^2/\sqrt L$. |

## Checks

The finite diagnostic ran as priority-1 job `book_fibers_1215c`. On 26 controls it found 2,037 initial incidences and checked the cost, projection and order-independence identities for 156 choices of graph, rule and threshold. It also checked 65 extractions of mutually complete matched pairs. With six independent parts of size two and all cross edges present, the single-vertex test at two removes everything, whereas the matching test at two keeps everything. Four independent parts of size three retain all incidences under the single-vertex test at two. The test also confirmed all 154 edge supports in three examples with a matching removed, plus 81 weighted load inequalities, 69 with a positive lower bound. These finite checks leave the asymptotic estimates unverified.
