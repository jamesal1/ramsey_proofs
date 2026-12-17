# Uniformity down the clique links

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft, 15 December 2026. This applies [biased deletion](biased-deletion.md) to the leading-coefficient question. None of the stability conclusions here have been verified in Lean.

## Statements

Let $m=k-2\ge1$ be fixed, $L=\log t$, $s_j=t^{j+1}/(j! L^j)$ for $0\le j\le m$, and $p=mL/t$. Suppose $G$ is $K_{m+2}$-free with $\alpha<t$ and $n\sim s_m$. Then the following are necessary in this draft.

1. For **every** two sets $A,B$, the ordered adjacency count is $p|A||B|+o(pn^2)$ uniformly. In particular for $|A|,|B|=\Omega(n)$ the relative error tends to zero.
2. Uniformly over independent $I$,
   $$
   \sum_y\big||N(y)\cap I|-p|I|\big|=o(nL).
   $$
3. If $C$ is a uniform ordered $j$-clique for $1\le j\le m$ and $y$ an independent uniform vertex, then with probability tending to one
   $$
   |N(C)|\sim s_{m-j},\qquad |N(C)\cap N(y)|\sim p s_{m-j}.
   $$
   Here $N(C)$ is the intersection of the open neighborhoods. In particular two uniform vertices have $(1+o(1))p^2n$ common neighbors.
4. For $m=3$, let $H=G[N(x)\cap N(y)]$ for two uniform roots. With probability tending to one, putting $a=\alpha(H)/t$ and $\phi=\operatorname{MaxCut}(H)/e(H)$,
   $$
   |H|\sim \frac{3t^2}{2L},\qquad
   \frac1{|H|}\sum_{v\in H}|d_H(v)-2t|=o(t),
   \qquad \boxed{\,2(1-\phi)a\ge3/4-o(1)\,}. \tag{1}
   $$
   This last estimate holds at typical individual pairs. The [previous argument](random-root-neighborhoods.md) bounded a combination of averages. For instance a fixed positive fraction of pairs with $a\le0.80$ and $\phi\ge0.55$ now excludes the ceiling, regardless of the other pairs. A strict violation by a fixed margin gives an existential gap for that family, without a numerical estimate of its size.

## Tightness in every preceding row

The neighborhood and adjacent codegree ceilings are $(1+o(1))s_{m-1}$ and $(1+o(1))s_{m-2}$ respectively when $m\ge2$. The mean degree must be $(1+o(1))s_{m-1}$. Indeed for $m=1$ use the triangle-free bound and for $m\ge2$ apply [the two-hit estimate](../../../off-diagonal/Discard/HitBound.lean) at $U=(1-\epsilon)s_{m-1}$ if the mean were this small, with $\epsilon$ small and fixed. Then $U\log U/t\sim(1-\epsilon)m s_{m-2}/(m-1)>s_{m-2}$. The estimate contradicts the cap. Hence almost every vertex has a neighborhood at the preceding ceiling, with the preceding clique exclusion. Inducting gives the first estimate about $C$. In detail the number of ordered $j$-cliques is asymptotic to $\prod_{i=0}^{j-1}s_{m-i}$. At each step the exceptional prefixes contribute negligibly by the same uniform completion ceilings. These arguments also apply to any sequence of typical links by subsequence selection.

## A contact estimate for higher rows

Let $I$ be independent of size $(u+o(1))t$. Suppose $B$ is a set of order $\Omega(n)$ outside $I$, each of whose vertices has at most $dL$ contacts in $I$ for fixed $d>0$. For sufficiently small fixed $h>0$ we have
$$
 \frac{2e(B)}{|B|^2}\ge
 \left(\frac{m-h}{1-u(1-e^{-h/d})}-o(1)\right)\frac Lt. \tag{2}
$$
For $m=2$ this is [the contact lemma](discard-contacts.md#the-contact-bound). Here we give a common proof for $m\ge2$ with $0<h<1/2$ and treat $m=1$ below.

We separate the initial triangle count from the maximum edge codegree in the [two-hit argument](two-hit.md#independence-estimate). Let $U=\Theta(q s_{m-1})$, $q=t^{-h}$, and suppose a graph on $M>0$ vertices has mean degree at most $U$, independence at most $t$, maximum edge codegree at most $2s_{m-2}$ and normalized triangle count $6T/(MU^2)\le K L/t$ for fixed $K$. Then
$$
 \alpha\ge(1-o(1))M\log U/U. \tag{3}
$$
Here are the changes in the continuous proof, with $H=\log U=(m-h+o(1))L$. Use the same end time $H-5\log H-C_*$ and barrier
$$
 B(x)=10^8\max\{2s_{m-2}e^{-x},tH^2\},\qquad
 x_0=\max\{0,\log(2s_{m-2}/(tH^2))\}.
$$
Until the moving part ends, $B(x)/D(x)\le t^{-1+h+o(1)}$ since the excess clock is at most $\tfrac12\log(4H)$. The second term in [the two-hit bound](two-hit.md#two-random-hits) is therefore at most $t^{-1/4+h/2+o(1)}$, still polynomially small. The other term at the barrier, the integrated power drift and the union bound are unchanged. The integral of the moving part of $3B/D$ is $o(1)$ and the constant part is integrated to the same switch as before. The initial value in [the triangle estimate](two-hit.md#controlling-triangles) is at most $K L/t=O(H/t)$, so a larger fixed $C_*$ covers the constant. The proof applies since $m-h>3/2$ and $H=O_m(L)$. This is a draft extension. It does not require every edge codegree to concentrate after sampling.

Keep each vertex of $I$ with probability $r=e^{-h/d}$ to form $P$. Retain $v\in B$ if all its contacts lie in $P$, using an extra independent coin of probability $r^{dL-|N(v)\cap I|}$, producing $X$ of marginal $q=t^{-h}$. Then $I\setminus P$ is anticomplete to $X$. For a fixed vertex of $B$, at most $dL(1+o(1))s_{m-2}$ adjacent vertices share any contact with it. Hence
$$
 2\mathbb E e(X)\le q^2 2e(B)+O(n q L s_{m-2})
 =q^2 2e(B)+o(q^2 n^2 L/t).
$$
The last step uses $L s_{m-2}/(q s_{m-1})=o(1)$.

Triangles having no edge with a shared contact survive with probability $q^3$. At most $O(n L s_{m-2}^2)$ triangles contain such an edge, and each survives with probability at most $q$. Thus
$$
 \mathbb E\,\#K_3(X)\le O(q^3 n s_{m-1}s_{m-2}+q n L s_{m-2}^2)
 =O(q^3 n s_{m-1}s_{m-2})
$$
since $h<1/2$. Also $\operatorname{Var}|X|\le |B|+O(nL s_{m-1})$ by counting all pairs sharing a contact, which is $o(q^2 n^2)$. The size of $I\setminus P$ concentrates to within $o(t)$ as well.

Suppose (2) fails by a fixed amount. Put $b=1-u(1-r)$ and choose a fixed $d_0$ strictly between the observed normalized density in units $L/t$ and $(m-h)/b$, passing to a subsequence. By the first moment edge bound there is probability bounded away from zero that the degree on $X$ is at most $U=d_0 q|B|L/t$ and both size estimates hold. Increase the constant in the triangle bound so it holds simultaneously with positive probability by Markov. Then $U=\Theta(q s_{m-1})$, the normalized triangle count is $O(L/t)$, and the original maximum codegree still applies. This is important because a point of $I$ need not form a triangle with an arbitrary edge. One cannot bound its influence on every edge common neighborhood using the clique of size three ceiling. Apply (3) to get $\alpha(X)\ge((m-h)/d_0-o(1))t> (b+o(1))t$, impossible.

For $m=1$ the two contact sets on any edge are disjoint. Hence $\mathbb E 2e(X)=q^2 2e(B)$ exactly. The same order variance estimate works, and the ordinary triangle-free bound gives (3) for $U=t^{1-h+o(1)}$. This proves (2) in all rows.

## Induction on link uniformity

First, no cut into two linear-sized parts $A,B$ can have $o(pn^2)$ crossing edges. The triangle-free case follows from [biased deletion](biased-deletion.md#from-the-identity-to-a-cut). For $m\ge2$, almost all ordered $m$-cliques starting in $A$ lie in $A$ and have an independent common neighborhood of size $(1-o(1))t$ there, sending $o(n L)$ edges to $B$. To justify this, draw a uniform ordered $(m+1)$-clique. The chance any prescribed edge crosses is $o(1)$ by the cut bound and the completion ceilings. The last vertex in $A$ has $o(s_{m-1})$ neighbors in $B$ with probability $1-o(1)$ conditional on starting in $A$, since the vertex marginal is asymptotically uniform and the cut is sparse. Pass to a typical prefix by averaging, using the order of its common neighborhood. Thus almost all of $B$ has $o(L)$ contacts in one such independent set, because $t s_{m-1}=mnL(1+o(1))$. In (2) take $u=1$ and $h$ fixed, then $d$ arbitrarily small. This violates the maximum degree bound on a linear pool.

By induction almost every link has the uniform edge conclusion of statement 1 for row $m-1$. For arbitrary $B$ define $g(x)=|N(x)\cap B|/s_{m-1}$. For a uniform oriented edge $xy$,
$$
 |N(x)\cap N(y)\cap B|=(g(x)+o(1))s_{m-2}
$$
in probability. Indeed apply the link discrepancy estimate in $N(x)$ to $B\cap N(x)$ against the set of neighbors with positive deviation and against the set with negative deviation. Reversing the edge shows $g(x)-g(y)\to0$ in probability. If $g$ does not concentrate, cut at a continuity point of a nonconstant subsequential limiting distribution, exactly as in the triangle-free argument. The cut just excluded results. Hence $g$ concentrates at its mean $|B|/n+o(1)$, giving statement 1. This argument works for any sequence of $B$.

For statement 2 use (2) on a positive fraction with contact count at most $dL$ for any $0<d<mu$ where $|I|/t\to u>0$ and $mu$ denotes $m$ times $u$. The right hand coefficient has derivative $mu/d-1>0$ at $h=0$, contradicting statement 1. The degree ceiling bounds the total number of contacts above by $(1+o(1))s_{m-1}|I|$, so controlling the shortfall also controls the excess. If $u=0$ the total upper bound alone suffices.

## Recounting the common neighborhoods

For $j=m$, $N(C)$ is independent. Thus statement 2 proves the intersection assertion in statement 3. Descend from $j+1$ to $j$ using
$$
 \sum_{v\in N(C)} |N(C\cup\{v\})\cap N(y)|
 =\sum_{w\in N(C)\cap N(y)} |N(C\cup\{w\})|
 \le(1+o(1))s_{m-j-1}|N(C)\cap N(y)|.
$$
The left side is at least $(1-o(1))s_{m-j} p s_{m-j-1}$ in probability by averaging the exceptional extensions. This gives the lower bound. The degree ceiling gives the corresponding upper bound in expectation over $y$. Thus the ratio tends to one in mean absolute deviation as well.

At five use the notation of (1). For each $v\in H$, $d_H(v)$ is the pair codegree of $x,y$ in its link. Sampling triples $v,x,y$ with $x,y\in N(v)$ weights $v$ by $d_v^2$. Its typical link is in row two. The mean absolute conclusion there implies
$$
 \mathbb E_{x,y}\sum_{v\in H}|d_H(v)-2t|=o(t s_1).
$$
For exceptional links the average pair codegree is $O(t)$ if their order is comparable to $s_2$. More generally their unnormalized sum over pairs is at most $d_v(1+o(1))s_1^2=O(s_2^2t)$ by the degree ceiling inside links. The order conclusion in statement 3 now gives the claimed typical regularity.

Also $\mathbb E\#K_3(H)=O(t^3)$ by the [root count](random-root-neighborhoods.md#counting-the-roots-at-every-fixed-clique-size). Thus all but a vanishing fraction have at most $t^{3+o(1)}$ triangles. On any such sequence with the asserted order and degree behavior, the [single-graph density argument](random-root-neighborhoods.md#a-density-estimate-averaged-over-a-family) gives, on either side $W$ of a maximum cut with $|W|=\Omega(s_1)$,
$$
 2e(W)\ge(1-o(1)) L |W|^2/\alpha(H).
$$
Indeed a counterexample permits a degree ceiling $(1-\epsilon)L|W|/\alpha(H)$ for fixed $\epsilon>0$, at least $t^{1-o(1)}$, with normalized triangle count at most the inverse ceiling times $t^{o(1)}$. The triangle-loss bound there contradicts the independence cap. The two sides have linear order by near-regularity and the fact that at least half the edges cross. Sum the inequalities using $|W_1|^2+|W_2|^2\ge |H|^2/2$ and $2e(H)\sim 2t|H|$. This proves (1).

## A leading gain for a restricted family

Let $m=k-2\ge2$ be fixed. Assume $G$ is $K_k$-free with $\alpha<t$, without assuming $n\sim s_m$. A uniform ordered $(m-1)$-clique has a triangle-free common neighborhood $H$. Write $p_1=L/t$, $h=|H|$, and for $h\ge s_1/2$ put
$$
 g_H=\max_{0\le f\le1}\left[
 \frac{\sum_{ij}A^H_{ij}f_i f_j}{p_1 h^2}
 -\frac1h\sum_i\left(\frac{\sum_j A^H_{ij}f_j}{p_1h}\right)^2
 \right].
$$
For $h<s_1/2$ put $g_H=0$. The maximum includes zero and is over all real vertex functions. One can use any test function for a lower bound. Suppose a fraction at least $\beta>0$ of these cliques have $g_H\ge\gamma>0$. Then
$$
 \boxed{\quad\frac n{s_m}\le 1-\frac{\beta\gamma^3}{14\,000\,000+\gamma^3}+o(1).\quad} \tag{5}
$$
Thus for $k=4$ test neighborhoods of vertices, and for $k=5$ test common neighborhoods of edges. The calculation also permits replacing the saving by the average of $g_H^3/(14\,000\,000+g_H^3)$.

Indeed, each tested $H$ has $\Delta(H)\le t$, so its normalized degrees are at most two. With uniform weights, $Q\le t/(p_1 h)=s_1/h$. The [cubic cost](biased-deletion.md#explicit-cost-of-a-positive-discrepancy) and $h\le(1+o(1))s_1$ imply the required upper bound for the mean $h$.

For the lower bound let $M_i$ count ordered $i$-cliques, $M_0=1$, and $b_i=M_{i+1}/M_i$. We can suppose $n=\Omega(s_m)$ along a subsequence. For $0\le i\le m-2$ the common neighborhood of an $i$-clique has order $z\le(1+o(1))s_{m-i}$ and at least
$$
 (m-i)(L/t) z^2-o((L/t)s_{m-i}^2)
$$
ordered edges. For $z=o(s_{m-i})$ this follows by nonnegativity. For $z=\Omega(s_{m-i})$ apply the [average-degree estimate](clique-thinning.md#statement) if $m-i\ge3$ and [discard deletion](discard-deletion.md#statement) if $m-i=2$, at a ceiling just below $(m-i)(L/t)z$ to exclude a fixed shortfall. These bounds are uniform by subsequence selection. Sum and apply Cauchy to obtain
$$
 b_{i+1}b_i=M_{i+2}/M_i
 \ge (m-i)(L/t)b_i^2-o((L/t)s_{m-i}^2).
$$
Induction from $b_0=n$ gives $b_{i+1}/s_{m-i-1}\ge b_i/s_{m-i}-o(1)$ and ensures the denominators are positive. Thus $\mathbb E h/s_1=b_{m-1}/s_1\ge n/s_m-o(1)$ as claimed.

## Remaining case

All these tests still allow uniform links and typical pairs with $\alpha(H)/t$ close to one and maximum cut fraction close to half. The calculations do not realize that profile or exclude it. A violation on a fixed fraction of pairs contradicts equality by subsequence selection. Violations on a vanishing fraction are not enough for this argument.
