# Simultaneous intersection counts and cuts in links

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Research draft, 14 December 2026. Write $L=\log t$, $U=t^2/L$, $S=t^3/L^2$. The two results below use different hypotheses.

* In any $K_4$-free graph with $\alpha<t$, a positive average excess over half the edges cut inside vertex neighborhoods gives a strict upper coefficient improvement. In particular every subgraph of the ordered point–plane flag construction in projective dimension three has order at most $(1/3-\delta)S$ for some absolute $\delta>0$ and sufficiently large $t$ under this independence cap.
* There are $K_4$-free graphs of order $(1/2+o(1))S$ meeting the simultaneous pair, edge and edge–vertex intersection estimates from [contact rigidity](discard-contacts.md#rigidity-if-the-coefficient-reaches-one-half). They even meet the degree and edge codegree ceilings. They have large independent sets. This separates those intersection estimates from the full Ramsey problem.

## A bound in terms of link cuts

Let $J_v=G[N(v)]$, $d_v=|J_v|$ and $M_v=2e(J_v)$. Put
$$
 \Phi=\frac{\sum_v \operatorname{MaxCut}(J_v)}{\sum_v e(J_v)}
$$
when the denominator is positive. Here MaxCut counts undirected edges. For graphs with $n=\Omega(S)$ and $\alpha(G)<t$ the denominator is positive for large $t$ and
$$
 \boxed{\qquad n/S\le 1-\Phi+o(1).\qquad} \tag{1}
$$
The cuts at different vertices can be chosen independently. No uniformity of the ambient graph is assumed.

Indeed, $\Delta(G)\le(1+o(1))U$ by the triangle-free independence bound in the links. For any $W\subseteq J_v$,
$$
 2e(W)\ge \frac{L}{t}|W|^2-o(Ut) . \tag{2}
$$
For $|W|=o(U)$ this holds by nonnegativity. Otherwise average degree is at least $|W|/t-1$ by the random ordering bound and at most $t$ because neighborhoods inside the link are independent. Its logarithm is $(1+o(1))L$. Apply the triangle-free independence bound with that average degree. This proves uniformity by taking subsequences.

Apply (2) to both sides of a maximum cut and use the sum of squared sizes at least $d_v^2/2$. Writing $\bar d$ for the parent average degree gives
$$
 \frac{n\bar d^2 L}{2t}
 \le (1-\Phi)\sum_v M_v+o(nUt)
 \le (1-\Phi)n\bar d\, t+o(nUt).
$$
For $n=\Omega(S)$ we have $\bar d\ge(2-o(1))nL/t$ by [discard deletion](discard-deletion.md#ramsey-consequences) at the parent scale. In detail, if $\bar d\le(2-\eta)nL/t$ along a subsequence for fixed $0<\eta<2$, use this right side as the degree ceiling $t^{2+o(1)}$ and edge cap $t$ to get $\alpha>t$. We used $n=O(S)$ from the established upper bound. The same link estimate on the full links gives $\sum_v M_v=\Omega(nUt)$. Dividing proves (1).

In particular, at coefficient $1/2$ a uniform vertex must have $\operatorname{MaxCut}(J_v)=(1/2+o(1))e(J_v)$ in probability, since typical $M_v\sim Ut$ and all $M_v=O(Ut)$. A weighted fraction $\beta$ of links with cut fraction at least $1/2+\gamma$ would instead give coefficient at most $1/2-\beta\gamma$.

## Using both endpoint links

This is a conditional improvement criterion. Keep the hypotheses of (1). For each edge $uv$ set $I=N(u)\cap N(v)$, which is independent. Remove $I$ and the two endpoints from the links to obtain disjoint sets $P=N(u)\setminus(I\cup\{v\})$ and $Q=N(v)\setminus(I\cup\{u\})$.

Release a subset $D\subseteq I$. Choose an independent set $A\subseteq P$ with no edges to $I\setminus D$, and put
$$
 W=Q\setminus N\big(A\cup(I\setminus D)\big).
$$
Here $N$ denotes the union of open neighborhoods. Define
$$
 g_{uv}=\max_{D,A,\ {\rm orientation}}
 \left(\frac{|A|-|D|}{t}+\sqrt{\frac{|W|}{U}}\right),
 \qquad \bar g=\mathbb E_{uv\in E(G)}g_{uv}.
$$
Use a uniform undirected edge and allow either orientation in the maximum. Empty choices show $g_{uv}\ge0$. The two choices on the left can depend on the entire right link.

The retained set $I\setminus D$, the new set $A$, and any independent set in $W$ have independent union. Thus
$$
 |I|-|D|+|A|+\alpha(G[W])\le t-1.
$$
Since $W$ is triangle-free, $\alpha(G[W])/t\ge\sqrt{|W|/U}-o(1)$ uniformly. Indeed, for $|W|=\Omega(U)$, writing $a=\alpha(G[W])$, the triangle-free Ramsey bound gives $|W|\le(1+o(1))a^2/\log a$. This forces $\log a\sim L$ since $a<t$. For $|W|=o(U)$ nonnegativity suffices. Consequently $|I|/t\le1-g_{uv}+o(1)$, even for adaptive choices.

In the proof of (1) keep the exact sum $\sum_v M_v=2\sum_{uv\in E(G)}|N(u)\cap N(v)|$. Substitution gives
$$
 \boxed{\frac nS\le(1-\Phi)(1-\bar g)+o(1).}
$$
In particular, at order $(1/2+o(1))S$, almost every edge must satisfy, uniformly over both orientations and all choices,
$$
 \frac{|W|}{U}\le\left(\frac{(|D|-|A|)_+}{t}\right)^2+o(1).
$$
If $|D|-|A|\le 0.10t$ and $|W|\ge0.04U$ on a fraction $\rho$ of edges, the coefficient is at most $1/2-0.05\rho+o(1)$. This is a sufficient test only. The missing step is to force such a tradeoff on a positive fraction of edges. A natural first family of choices is $D=N(A)\cap I$, followed by enlarging $D$ to retain more of $Q$. In particular, a loss of $o(t)$ on the left must leave only $o(U)$ on the right at equality.

## A general test using a vertex order

Choose any total order. In $J_v$ call the neighbors before $v$ the left side and the others the right side. Assign labels locally to the neighbors. Let $P_v$ count edges of $J_v$ across the sides with equal labels and $Q_v$ count edges within either side with equal labels. Flip an independent fair sign for every label, and negate it on the right side. An edge of different labels is cut with probability $1/2$, an equal-label edge across sides always, and an equal-label edge within a side never. Therefore
$$
 \Phi\ge\frac12+\frac{\sum_v(P_v-Q_v)}{2\sum_v e(J_v)}. \tag{3}
$$
Each triangle of $G$ contributes one cross edge at its middle vertex and two within-side edges at the other vertices. Consequently, if all but an $\eta$ fraction of triangles match at their middle vertex and $\sum_v Q_v\le\xi\,\#K_3(G)$ then
$$
 n/S\le \frac13+\frac{\eta+\xi}{6}+o(1).
$$
The test permits errors and missing edges.

## Application to ordered flags

Use the ordered flag rule in projective dimension three. A position $i$ carries a point $a_i$ and plane $H_i$ containing it. Keep any subset of the pairs $i<j$ with $a_i\in H_j$ and $a_j\notin H_i$. In a clique each successive point is outside the preceding plane containing every previous point, so the points are projectively independent. They all lie in the final plane, which rules out four.

At $v$, label each earlier neighbor $i$ by the line through $a_i,a_v$ in $H_v$ and each later neighbor $j$ by $H_j\cap H_v$, also a line through $a_v$. Adjacency to $v$ ensures these labels are well-defined.

* If $i<v<j$ form a triangle, $H_j$ contains $a_i,a_v$, so the labels match.
* If $i<j<v$ form a triangle with matching labels, $H_j$ contains the two distinct points $a_i,a_j$ on that line, hence $a_v$. This contradicts $jv$.
* If $v<i<j$ form a triangle with matching labels, $H_i,H_j$ are distinct and intersect in that line. Since $a_i$ belongs to both, it belongs to $H_v$, contradicting $vi$.

Thus $\eta=\xi=0$ and (1)–(3) give **coefficient $1/3$**. This argument works for arbitrary flag lists, including repetitions and arbitrary edge removals. It makes no assertion that all $K_4$-free graphs have such a representation.

## Equality at one third is impossible for the ordered test

In fact there is an absolute gap below $1/3$ whenever $\eta+\xi=o(1)$ in the ordered test. Suppose to the contrary $n/S\to1/3$ along such a sequence. Equality is then necessary in all the averaged inequalities
$$
 \frac{n\bar d^2 L}{2t}\le
 \frac{L}{2t}\sum_v d_v^2\le
 (1-\Phi)\sum_v M_v+o(nUt)
 \le (1/3+o(1))n\bar d\, t,
 \qquad \bar d\ge(2/3-o(1))U.
$$
In particular $d_v/U\to 2/3$ for a uniform vertex in probability, and
$\sum_v (d_v t-M_v)=o(nUt)$.

Use the following quantities at a vertex $v$, all normalized:

* $a_-,a_+$ are its earlier and later degrees divided by $U$, with $a=a_-+a_+$.
* $b_-,b_+$ are twice the edge counts within the two sides of $J_v$ divided by $Ut$.
* $z$ is the cross edge count in $J_v$ divided by $Ut$.

Then $b_\pm+z\le a_\pm$ by the degree cap in each link. Both inequalities are equalities up to $o(1)$ at a typical vertex by the preceding sum of deficits.

Retain the earlier vertices of a label with probability $p$ and otherwise its later vertices, independently between labels. For a typical vertex the total number of exceptional edges (cross edges with different labels or within-side edges with the same label) is $o(Ut)$ by the bound on $\eta+\xi$. Thus (2), averaged over the random subset and using Jensen on its order, gives
$$
 p^2 b_-+(1-p)^2 b_+
 \ \ge\ (p a_-+(1-p)a_+)^2-o(1)
 \qquad(0\le p\le1).
$$
The error is uniform in $p$. At $p=1/2$ this gives $b_-+b_+\ge a^2-o(1)$. The two sides have the same limiting mean $4/9$, since the within-side incidences make up exactly two thirds of all triangle incidences. Hence equality holds to $o(1)$ at a typical vertex. In every limit of the bounded local parameters satisfying these conditions, the difference of the two quadratic polynomials is nonnegative and vanishes at $1/2$. Its derivative there is zero. This gives
$$
 b_- - b_+ = a(a_- - a_+).
$$
Subtracting the two saturated link degree bounds instead gives $b_- - b_+=a_- - a_+$. Since $a=2/3$, the two sides have equal size in the limit. By compactness $|a_- - a_+|=o(1)$ in probability and in mean.

Sum later degree minus earlier degree over the first half of the order. Edges within it cancel, so the middle cut has $o(nU)=o(SU)$ edges. The [vanishing cross density bound](discard-contacts.md#vanishing-cross-density) forces $n/S\le1/4+o(1)$, a contradiction. The gap is existential. If no uniform positive gap held for sufficiently small $\eta+\xi$ and sufficiently large $t$, taking both the error and the putative gap to zero would give the forbidden sequence.

### Direct check of the last contradiction

One can use just the [fixed-error independence lemma](../../../off-diagonal/Discard/Deletion.lean) at this step, avoiding the deletion variant for random initial graphs. Write $A,B$ for the first and second halves. Both have order $\sim S/6$ and internal average degree $\sim 2U/3$. Inside $A$ the average common neighborhood of an edge has size at least $(2/3-o(1))t$, by (2) summed over the links restricted to $A$ and Cauchy on internal degrees. The sum over those edges of the numbers of edges from their internal common neighborhoods to $B$ is at most
$$
 \sum_{v\in A} d_B(v)d_A(v)t/2=o(SU^2 t).
$$
Thus the mean number of such edges per common neighborhood is $o(Ut)=o(SL)$. Discarding an $o(1)$ fraction by Markov, choose an independent common neighborhood $I\subseteq A$ of size at least $(2/3-o(1))t$ sending $o(SL)$ edges to $B$. There is a cutoff $k=o(L)$ such that all but $o(S)$ vertices of $B$ have at most $k$ contacts in $I$.

Keep each member of $I$ with probability $p=1/8$ independently to give $P$. Sample the low-contact vertices of $B$ as in [equalized sampling](exchange-concentration.md), requiring all their contacts to belong to $P$ and using private coins so each inclusion has probability $q=p^k=t^{-o(1)}$. The resulting set $X$ has
$$
 \mathbb E|X|\sim q S/6,\qquad
 \mathbb E\,2e(X)\le q^2\,2e(B)+q|B|kt
 \le(4+o(1))\frac{L}{t}(\mathbb E|X|)^2 .
$$
Indeed each sampled candidate shares a contact with at most $kt$ adjacent candidates. With probability $1-\exp(-\Omega(t))$, $|I\setminus P|\ge 0.56t$, so $\alpha(G[X])\le0.44t$ on this event. Here $0.56<(2/3)(7/8)$. On this same event whenever $|X|\ge \mathbb E|X|/L=t^{3-o(1)}$ we have
$$
 2e(X)\ge 4.25 |X|^2 L/t .
$$
Otherwise use degree ceiling $D=4.25 |X|L/t=t^{2+o(1)}$, edge cap $t$, and scale $2L$ in the fixed-error lemma. The scale conditions hold for each sufficiently small fixed error as $t\to\infty$, and the limiting lower fraction $2/4.25$ exceeds $0.44$. The retained outcomes account for $(1-o(1))\mathbb E|X|$ since $|X|\le |B|$ and $q=t^{-o(1)}$. Cauchy now contradicts the displayed expected edge bound.

## A construction matching the three intersection scales

We give a sequence with $t\to\infty$, $n\sim S/2$ and the following properties. Write $h_{xy}=|N(x)\cap N(y)|$.

1. Every degree is $(1+o(1))U$ and at most $U$. Every edge has $(1+o(1))t$ common neighbors and at most $t-1$.
2. A uniform distinct pair has $h_{xy}=(2+o(1))t$ in probability.
3. For a uniform edge $xy$ and a uniform third vertex $z$, the common neighborhood of $x,y,z$ has order $(2+o(1))L$ in probability.
4. Every linear-sized vertex subset has induced edge density $(2+o(1))L/t$.

Nevertheless $\Phi\ge2/3$ and $\alpha/t\to\infty$. This example tests the three counts and macroscopic edge uniformity only. In particular it does not promise the contact conclusion for all independent sets or two-edge wedge concentration.

### Choice of scales

Let $q$ run over large primes and put
$$
 m=\lfloor(\log 2)q^2\rfloor,\qquad B=(1-1/q)^m,\qquad p=B/q .
$$
Take $t$ to be the ceiling of the large real solution $2\log x/x=p$, so $p=(1+O(1/t))2L/t$, $L\sim q\log 2$. Take $n=\lfloor(1-q^{-1/2})S/2\rfloor$. At each position choose an independent uniform incident point–plane flag of $\mathrm{PG}(3,q)$ and an independent uniform word in $[q]^m$. Keep the flag edge exactly when the two words differ at every coordinate. This is a subgraph of the preceding $K_4$-free graph. One coordinate class gives an independent set of size at least $n/q\gg t$.

### Flag probabilities

For a new position and $k$ fixed positions, it must have its plane contain the earlier points and its point lie in the later planes, with all reverse incidences absent. The probability for one fixed position is $(1+O(1/q))/q$, uniformly in its flag. For two fixed adjacent flags it is $(1+O(1/q))/q^2$ uniformly in their positions and the new position. The same estimate holds for two generic flags with no off-diagonal incidence. For three fixed flags with just one forward incidence and no other off-diagonal incidence, assume their points are noncollinear and their plane equations linearly independent. The probability is then $(1+O(1/q))/q^3$ uniformly in the ordering of the new position.

Here are the incidence checks. A uniform point lies in a specified plane with probability $(q^2+q+1)/(q^3+q^2+q+1)$, and the dual statement holds for planes. Conditional on one end of a flag, the other is uniform among $q^2+q+1$ possibilities. Each extra point to be contained in a plane through a given distinct point leaves $q+1$ choices, and three noncollinear points determine the plane.

* With one fixed flag, conditional on the required incidence, the reverse incidence costs $O(1/q)$ in probability, by choosing the new point or plane first as appropriate.
* With two, before both choose the point on the intersection line, then a plane through it avoiding the fixed points. After both use the dual count. The exceptional coincidences on the line have relative frequency $O(1/q)$. In the middle choose the point in the later plane and then a plane containing it and the earlier point. Avoid the earlier plane and the line through the two fixed points, losing relative $O(1/q)$ among point choices. The required reverse exclusions are then automatic or cost $O(1/q)$. Equality to the earlier point is forbidden.
* With three, before all the point is the unique triple intersection, different from all three fixed points since there is only one off-diagonal incidence. The random plane avoids the three points with probability $1-O(1/q)$. After all use duality. With one earlier and two later, the intersection line of the later planes neither contains the earlier point nor lies in the earlier plane. All but $O(1)$ of its points allow the new plane through that point and the earlier point to avoid the later two with probability $1-O(1/q)$, since each forbidden joining line meets the intersection line in at most one point. The plane condition itself costs $(q+1)/(q^2+q+1)$. The case with two earlier is dual, reversing the order.

A uniform pair has no off-diagonal incidence and distinct flags with probability $1-O(1/q)$. Conditional on one prescribed flag edge, an independent third flag has with probability $1-O(1/q)$ no other off-diagonal incidences, noncollinear points and independent plane equations. These claims follow by union bounds, including the line through the two points and the pencil through the intersection of the two planes.

### Word probabilities

Given a word, a new word avoids it in every coordinate with probability $B$. If two fixed words agree in $R$ coordinates, the probability of avoiding both is
$$
 B^2\left(1-\frac1{(q-1)^2}\right)^m
       \left(\frac{1-1/q}{1-2/q}\right)^R .
$$
On an edge $R=0$, so the factor multiplying $B^2$ is $1/2+O(1/q)$. For an independent pair $R\sim\mathrm{Bin}(m,1/q)$, so $R/q\to\log 2$ in probability and the factor tends to one.

For an edge and independent third word, the number $R'$ of coordinates where the third agrees with one of the first two is $\mathrm{Bin}(m,2/q)$. The probability of avoiding all three is
$$
 B^3\left(\frac{1-3/q}{(1-1/q)^3}\right)^m
 \left(\frac{1-2/q}{1-3/q}\right)^{R'} .
$$
The log of the factor multiplying $B^3$ is $-3m/q^2+R'/q+o_{\mathbb P}(1)$, tending to $-\log 2$. Thus the factor tends to $1/2$. This is the reason for the word length.

### Passing to graphs

Condition on the marked flags and words. The indicators for other positions are independent, although their probabilities can depend on position. For degrees and for edge codegrees the conditional means are, uniformly,
$$
 (1+O(1/q))np=(1-q^{-1/2}+O(1/q))U,\qquad
 (1+O(1/q))np^2/2=(1-q^{-1/2}+O(1/q))t .
$$
Even relative error $1/(4\sqrt q)$ holds simultaneously with probability tending to one by the multiplicative Chernoff bound and a union bound over at most $n^2$ marks, since $t/q\gg\log n$. Thus both ceilings hold with room for integer rounding.

For an unconditioned pair the mean is $(1+o_{\mathbb P}(1))np^2\sim 2t$ in the sense of ratios. For an edge and third vertex it is $(1+o_{\mathbb P}(1))np^3/2\sim2L$ in the same sense. Both means tend to infinity in probability, so conditional variance at most the mean gives concentration for these sampled marks. For clarity, the edge here is first a uniform pair conditioned on being present. For every fixed tolerance the expected number of bad ordered edge–vertex choices is $o(n^3p)$, while the simultaneous degree estimate gives $(1+o(1))n^3p$ total choices with high probability. Markov therefore gives the claimed sampling statement in the realized graph. Apply the same argument to pairs and choose deterministic realizations with tolerances tending slowly to zero.

Finally the mean pair codegree, including diagonal pairs, is $\sum_v d_v^2/n^2\sim2t$. Thus property 2 gives mean absolute deviation $o(t)$ by nonnegativity. For every $W$ of linear order,
$$
 \sum_y |N(y)\cap W|^2=\sum_{v,w\in W} h_{vw}
     =(2+o(1))t |W|^2.
$$
The mean of $|N(y)\cap W|$ is $(1+o(1))U|W|/n$ and $U^2/n\sim 2t$. The relative variance tends to zero, which gives property 4 by summing over $y\in W$.

## What is still needed

The construction demonstrates that $K_4$ avoidance, the two degree ceilings, the three joint scales in probability and macroscopic uniformity together do not imply a contradiction. The Ramsey cap excludes the construction via (2) even if one ignores its large independent coordinate classes. The estimate (1) still allows a family in which almost every link has maximum cut fraction $1/2+o(1)$. A strict improvement by this test needs a **fixed** excess on average. The flag labeling is a sufficient mechanism. Its existence for general graphs is unproved.
