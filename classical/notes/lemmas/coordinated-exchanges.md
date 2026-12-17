# Coordinated exchanges across adjacent neighborhoods

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

The octahedral extension deals with all eight faces of the octahedron and, allowing sparse changes, all four-clique-free marked patterns in the size range below. It replaces the sharpness hypothesis by taking links at the actual triangle-free limsup.

Research draft, 14 December 2026. The [exchange test](flag-link-cuts.md#using-both-endpoint-links) is exact after optimizing the pool. There is a substantial limitation on proving a gain using only the marked links. We give a conditional construction for many adjacent links simultaneously. It does not construct a graph at the four-clique Ramsey threshold.

## Optimizing the release

Write $L=\log t$, $U=t^2/L$. On an oriented edge $uv$ put $I=N(u)\cap N(v)$, $P=N(u)\setminus(I\cup\{v\})$, $Q=N(v)\setminus(I\cup\{u\})$. Suppose $G$ is $K_4$-free with $\alpha(G)<t$. Use open neighborhoods and put $B=I\cup P$. Then the oriented gain satisfies

$$
 \boxed{|I|/t+g_{u\to v}=
 \max_{W\subseteq Q}\left(\frac{\alpha(G[B\setminus N(W)])}{t}
                  +\sqrt{|W|/U}\right).}
$$

Indeed the retained and inserted vertices together are exactly an arbitrary independent set $J$ of $B$. Recover $D=I\setminus J$ and $A=J\cap P$. The available pool is $Q\setminus N(J)$. For fixed $W$ in that pool the best $J$ is a maximum independent set of $B\setminus N(W)$. Conversely that choice leaves at least $W$ available. Equivalently the maximum is over **anticomplete** pairs $J,W$ with $J$ independent. In particular if $|I|\sim t$, the proposed loss of at most $0.10t$ and retention of $0.04U$ requires $|J|\ge(0.90-o(1))t$.

There is a simple control for the optimization. At $W=\varnothing$, the triangle-free bound on $B$ of order $d(u)-1$ gives
$$
 \sqrt{d(u)/U}-o(1)
 \ \le\ |I|/t+g_{u\to v}\ \le\ 1+o(1).
$$
The right inequality is the independent-union bound. Thus when either endpoint has degree $(1-o(1))U$, the best gain over both orientations is already $1-|I|/t+o(1)$, attained to first order by taking a maximum independent set in that link with no pool requirement. The extra value of finding a large compatible pool would be to **force** a codegree deficit using other information.

For $w=|W|/U$ bounded below, let $D_W=2e(W)t/(L|W|^2)$. The triangle-free bound at the actual average degree gives
$$
 |J|/t+1/D_W\le1+o(1).
$$
Indeed the average degree lies between $|W|/t-1$ and $t$, so its logarithm is $(1+o(1))L$. The square-root bound remains available as well. In a link with $D_W\le1+o(1)$ uniformly for every fixed positive size cutoff, **no** independent set anywhere outside $W$ of linear size in $t$ can miss $W$. This applies to adaptive choices. A witness at the numerical target would require $D_W\ge10-o(1)$.

## Many marked links can coexist

Assume along a sequence $a\to\infty$ there are triangle-free graphs $H$ with $\alpha(H)\le a$ and $m=|H|\sim a^2/\log a$. This is an open hypothesis. Write $\ell=\log a$, $r=\lfloor\sqrt a/\ell^8\rfloor$. Let $F$ be any graph on $1\le h\le r$ vertices whose triangles can all be removed by repeatedly taking a triangle with an edge in no other remaining triangle. This includes triangle-free patterns, books of triangles on a common edge and wheels with rim length at least four. Such an $F$ is $K_4$-free because no triangle of a four-clique can be the first of its four triangles removed. There exists a $K_4$-free graph $G$ with $h$ marked vertices inducing $F$ such that

* $|G|\sim hm$, $\alpha(G)\le a+o(a)$,
* every marked vertex has a triangle-free link obtained from an induced subgraph of $H$ on $(1-o(1))m$ vertices by adding edges only among the other marked vertices,
* every marked edge has $(1-o(1))a$ common neighbors.

All errors are uniform in the marked vertices and edges. Taking $t=a+o(a)$ just above the proven cap, every marked edge has $g_{uv}=o(1)$ by the independent-union inequality. In particular both endpoint links, their shared set, clique avoidance and even the independence bound on the entire constructed graph can hold simultaneously. The theorem does not impose the order or typical degrees of a putative extremal parent.

### Preparing disjoint neighborhoods

In $H$ every degree is at most $a$. By the triangle-free average-degree bound the mean is $(1-o(1))a$, using the greedy lower bound $m/a-1$ first to evaluate its logarithm. Let $b=\sqrt a/\ell^3$. We can select $2r$ independent vertices called roots and keep a common induced subgraph containing them with the following properties.

1. The remaining order is $(1-o(1))m$. Root neighborhoods are disjoint and have size $(1-o(1))a$.
2. Every nonroot has at most $b$ neighbors in each root neighborhood.

To see this, sample $4r$ independent uniform draws from the vertices of degree $(1-o(1))a$, choosing the tolerance to retain $(1-o(1))m$ candidates. The expected number of repetitions and adjacent pairs is $O(r^2 a/m)=o(1)$. For a draw $x$ mark $N_H(x)$ and also all vertices with more than $b$ neighbors in $N_H(x)$. This list has size at most $a+a^2/b$. The expected sum over ordered distinct draws $x,y$ of the size of the intersection of this list with $N_H(y)$ is
$$
 O(r^2(a+a^2/b)a/m)=o(ra).
$$
Fix draws meeting these bounds by Markov's inequality. Retain $2r$ roots each losing only $o(a)$ neighbors to the lists of the other draws. Delete all nonroots with too many neighbors in a retained neighborhood and all vertices belonging to two retained neighborhoods. The former number is $O(ra^2/b)=o(m)$, the latter at most $2ra=o(m)$. No neighbor of a root is bad for that same root by triangle-freeness. This proves both requirements.

### Gluing

Trim the root neighborhoods to their minimum size $d=(1-o(1))a$ by deleting excess points, costing at most $2ra=o(m)$. At each marked vertex $i$ take a separate copy $B_i$ of the prepared graph with roots removed. Assign distinct roots in that copy to the neighbors $j$ of $i$ in $F$. Write $C_{ij}$ for the corresponding root neighborhood inside $B_i$.

For every triangle $ijk$ of $F$, within block $i$ the bipartite graph between $C_{ij}$ and $C_{ik}$ has a matching of size at least $2d-a$ by the bipartite matching theorem and the independence cap. Complete it to a bijection, allowing at most $a-d$ pairs that are not edges. Do the same in blocks $j,k$. We need one identification bijection between $C_{ij}$ and $C_{ji}$ per marked edge. Require that the composition around each triangle, alternating the three matching bijections with the three identification bijections, is the identity. Reverse an arrow by using the inverse bijection.

In the triangle removal order designate a private edge for each triangle at its removal. First set all undesignated identifications arbitrarily. Work in reverse removal order. The other two edges of the current triangle have assigned bijections since neither could have been private to an earlier removal. Its own designated edge is still free, so solve uniquely for its bijection by composition and inversion. This enforces all the requirements simultaneously.

Identify $C_{ij}$ and $C_{ji}$ by these bijections. The identifications cost at most $h r a=o(hm)$ vertices. A background vertex has as its support either a single block index or a pair forming an edge of $F$. Block intersections are independent, so edge prescriptions agree. For each triangle $ijk$ of $F$, the identity composition partitions the three intersections into $d$ disjoint triples. At least $d-3(a-d)$ of them are triangles, since each matching missed at most $a-d$ pairs. The union of the three intersections thus has independence at most $d+6(a-d)=a+o(a)$.

Join each marked vertex to its entire block and to its prescribed marked neighbors. Its link recovers its copy with exactly the assigned roots restored and with the edges of the marked neighborhood added on the roots. This remains triangle-free because the root neighborhoods are disjoint and $F$ is $K_4$-free. A marked edge has its identified set plus at most $h$ marked common neighbors.

Only pairs of background vertices with **disjoint** supports will be eligible for extra edges. Every marked link therefore stays unchanged. The fixed background graph has maximum degree at most $2a$. For two disjoint supports every common fixed neighbor lies in a block intersection indexed by one element of each support. By property 2 there are at most $4b$ such neighbors.

Every fixed background triangle must use the three distinct two-element supports of a triangle of $F$. Indeed its supports pairwise intersect and cannot have a common index since each block is triangle-free. Thus each fixed edge lies in at most $b$ fixed triangles, since the third support is prescribed and property 2 applies. Its possible third vertices lie in the same block intersection, so are independent and ineligible for extra edges between them. This rules out any four-clique with zero or one extra edge.

### Adding edges without creating a four-clique

Write $N\le hm$ for the background order. Give each eligible pair an independent edge with probability $p=\ell^3/a$. We show that conditioned on no background $K_4$, there is positive probability every two disjoint sets of $k=\lceil a/\ell\rceil$ background vertices with all cross pairs eligible have a cross edge.

For a possible four-clique let $2\le j\le6$ count its required random edges. Through each specified eligible pair the numbers of possible four-cliques are bounded as follows, with absolute implied constants.

| $j$ | Count | Fixed edges on the four vertices |
|---|---|---|
| 2 | $O(b^2)$ | A four-cycle or a triangle with a pendant edge. |
| 3 | $O(ab)$ | A three-edge path or a triangle and an isolate. A star is impossible because a center belongs to at most two blocks and its three leaves must have disjoint supports. |
| 4 | $O(a^2+Nb)$ | Two disjoint edges or a two-edge path and an isolate. |
| 5 | $O(Na)$ | One fixed edge. |
| 6 | $O(N^2)$ | No fixed edges. |

For a four-cycle choose two common neighbors. For a triangle with a pendant edge the specified pair joins the leaf to a triangle vertex. Choose their common neighbor, then complete a fixed edge to a fixed triangle. With a triangle and an isolate, at most $2ab$ fixed triangles pass through a specified vertex. For the three-edge path the specified pair is at distance two or three. In the former case choose a common neighbor then one fixed neighbor. In the latter choose a neighbor of one endpoint, then a common neighbor of that vertex and the other endpoint, which are required to be eligible. With two fixed edges, if both specified vertices are the ends of a two-edge path, choose a common neighbor and a free vertex. All other arrangements cost $O(a^2)$.

The sum of the unconditional probabilities of these cliques through one eligible pair is
$$
 O\big(b^2p^2+abp^3+(a^2+Nb)p^4+Nap^5+N^2p^6\big)=o(p).
$$
Here $N=O(a^{5/2}/\ell^9)$. In particular $Nb p^3=O(\ell^{-3})$ and $N^2p^5=O(\ell^{-3})$.

For a specified eligible rectangle let $E$ be the event that no clique requiring a rectangle edge appears, and $D$ the event excluding all other cliques. The empty rectangle event is independent of $D$. Conditional on any list of excluded cliques, the probability of a particular clique is at most its original probability. Indeed fixing all its required edges present can only decrease the probability of the list of exclusions, by coupling the remaining edges identically. All exclusion events have positive probability. Multiplying the successive conditional probabilities of avoiding cliques that touch the rectangle gives
$$
 \Pr(E\mid D)\ge\exp(-o(pk^2)).
$$
Consequently the conditional probability of an empty rectangle given $D\cap E$ is at most $(1-p)^{k^2}\exp(o(pk^2))$. There are at most $N^{2k}$ choices and $pk/\log N\to\infty$. A union bound proves the assertion. Marked links are triangle-free, so the whole graph is $K_4$-free.

### Checking arbitrary independent sets

For an independent background set $X$, randomly color the indices red or blue with fair independent coins. The points supported entirely on red indices and those supported entirely on blue indices form an empty eligible rectangle. The product of their sizes is at most $k|X|$. Each ordered pair with disjoint supports contributes with probability at least $1/16$. Thus for nonempty $X$ some support meets all but at most $16k$ members' supports.

If this support is a singleton, one block contains all those members. If it is $\{i,j\}$, let $Y,Z$ consist respectively of members containing $i$ alone of these two indices and $j$ alone. If one group has size below $3k$, one block contains all but at most $19k$ points of $X$.

Otherwise some $k$ members of $Y$ share support $\{i,l\}$ with $l\ne j$. Indeed group $Y$ by second index and put singleton supports in individual groups. If all groups have size below $k$, make two disjoint bundles of groups of sizes between $k$ and $2k-1$ by filling the first up to $k$ and taking at least $k$ of the remaining points for the second. All but fewer than $k$ points of $Z$ must have a second index appearing in the first bundle, and likewise for the second. These two requirements contradict $|Z|\ge3k$. Given the common support $\{i,l\}$, all but fewer than $k$ points of $Z$ have support $\{j,l\}$, and in turn all but fewer than $k$ of $Y$ have support $\{i,l\}$. Thus all but $18k$ points of $X$ are in the three intersections for a triangle of $F$. Their independence bound follows from the aligned matchings. Adding at most $h$ marked vertices gives $\alpha(G)\le a+6(a-d)+19k+h=a+o(a)$.

## What the full parent order adds

Return to $n\sim t^3/(2L^2)$ and set $R(J)=V(G)\setminus(J\cup N(J))$ for any independent $J$. Put $s=|J|/t$. Every independent set of $R(J)$ augments $J$. Applying the verified bound at $t-|J|$ gives
$$
 |R(J)|/n\le (1-s)^3+o(1).
$$
This holds uniformly by passing to subsequences, using monotonicity at $\lceil\epsilon t\rceil$ then sending $\epsilon$ to zero if $s\to1$. The same argument with the triangle-free bound gives $|N(v)\cap R(J)|/U\le (1-s)^2+o(1)$ for each $v$.

Let $h_{uy}=|N(u)\cap N(y)|$ and $\tau_u=U^{-2}\sum_y(h_{uy}-2t)_+$. For any fixed center $u$,
$$
 \frac1{U^2}\sum_{v\in N(u)}|N(v)\cap R(J)|
 =\frac1{U^2}\sum_{y\in R(J)}h_{uy}
 \le (1-s)^3+\tau_u+o(1).
$$
This works even when $J$ is chosen after seeing $u$. For example, retaining a common independent prefix of size $0.90t$ and leaving $0.009U$ compatible vertices for each of $0.20U$ neighbors requires $\tau_u\ge0.0008-o(1)$. The individual square bound alone allows those numbers.

There is a stronger conclusion in the [uniform parent case](discard-contacts.md#rigidity-if-the-coefficient-reaches-one-half), i.e. when every linear-sized subset has induced edge density at most $(2+o(1))L/t$. Then $|R(J)|=o(n)$ uniformly for $s\ge\epsilon>0$ by contact concentration. Indeed each vertex of $R(J)$ misses all $s t$ points, contributing $2sL$ to the absolute contact error. Also $\max_u\tau_u=o(1)$ by the uniform row estimate there and $\Delta\le(1+o(1))U$. Thus the displayed average is $o(1)$ uniformly in $u,J$.

Consequently even a bounded list of independent prefixes of size at least $\epsilon t$ per center cannot support exchanges leaving $\epsilon U$ available vertices for $\Omega(U)$ neighbors. Each neighbor may choose its own prefix from the list and then add arbitrary further vertices. To see this, sum the average bound for each prefix. More generally if one assigns an independent $J_v\subseteq N(u)$ to each successful neighbor, **every** fixed linear-sized subset of $N(u)$ occurs in only $o(U)$ of the assigned sets, uniformly over the subset. This rules out witnesses sharing large cores. The argument does not rule out assignments with many different cores.

## A test on the full triangle family

In a parent of order $n=\Omega(S)$ with $S=t^3/L^2$, repeatedly delete any edge in at most $\theta t$ remaining triangles, where $0\le\theta<1/3$ is fixed. Let $f$ be the fraction of the original edges deleted. Counting each destroyed triangle at its first deletion and using the cap $t$ on surviving edges bounds the original mean edge codegree by
$$
 3T/e(G)\le t\,[1-(1-3\theta)f].
$$
Here $T$ counts unordered triangles. Substituting into the [link cut proof](flag-link-cuts.md#a-bound-in-terms-of-link-cuts) with the original cuts gives
$$
 \boxed{\frac nS\le(1-\Phi)[1-(1-3\theta)f]+o(1).}
$$
For example at $\theta=1/6$ removing at least $4\%$ of edges suffices for $0.49$. At order $(1/2+o(1))S$ almost all edges must survive for every fixed $\theta<1/3$. This last argument also works with a bounded deletion threshold such as one.

A more direct test inside the surviving graph uses the original common neighborhoods. For each triangle $ijk$ write $X=N(i)\cap N(j)$, $Y=N(j)\cap N(k)$, $Z=N(k)\cap N(i)$. They are disjoint independent sets by four-clique avoidance. For $A\subseteq X$ put $B=Y\setminus N(A)$ and $C=Z\setminus N(A)$. The exact maximum independent size in the three sets is
$$
 m_{ijk}=\max_{A\subseteq X} (|A|+|B|+|C|-\nu(B,C))
$$
by the bipartite matching theorem. Set $b_{ijk}=(m_{ijk}-(|X|+|Y|+|Z|)/3)/t\ge0$. If $\bar b$ is its mean over **all original triangles**, then
$$
 \frac nS\le(1-\Phi)(1-\bar b)+o(1).
$$
Indeed $m_{ijk}<t$, and the mean of the three sizes averaged over triangles is $\sum_e c_e^2/\sum_e c_e\ge\sum_e c_e/e(G)$ for edge codegrees $c_e$. Use the resulting bound on mean codegree as above. The construction aligns matchings to make $b_{ijk}=o(1)$ on its marked triangles. A failure of alignment alone need not imply a positive $b_{ijk}$, since packing triangles is only sufficient to bound independence.

## Scope

A parent near the $1/2$ ceiling would already give the hypothesized triangle-free graphs by taking a typical link. Conditional on this input, even growing patterns of mutually consistent marked links admitting the removal order need not yield a profitable exchange. The construction gives no example with a positive fraction of **all** edges marked. At the largest allowed $h$ its order is $o(t^3/\log^2t)$. The reverse construction has no free initial edge on the octahedral graph $K_{2,2,2}$, but the permutation calculation resolves that alignment. The open issue is whether the full parent forces matching deficiencies for a positive fraction of triangles when all the common neighborhoods must be realized together.
