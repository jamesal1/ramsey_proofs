# An infinite array of links at the factorial ceiling

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

17 December 2026 · Mathematical draft · The factorial gap · [Uniformity down the links](uniform-links.md) · [Nested edge laws](nested-edge-laws.md)

**Result.** If every fixed row attains its factorial limsup, one obtains an exchangeable array indexed by the finite nonempty subsets of the positive integers. The labels are positions of a maximum clique. In a typical realization, the intensity with which a vertex of one link sees a clique of another is determined by the **union** of the two position sets. This includes disjoint sets and cliques of maximum size in the target link. The proof accounts for a rare change of sampling law.

The limiting intensities have a positive, consistent model at every fixed observation size. There is also a graph model of all the singleton links together satisfying their joint independence cap. Neither gives the full Ramsey graphs. The first model fails an extension test on trees that must occur in the triangle-free links. I do not derive its predictions at that scale from the fixed-row hypothesis. [Pooling observations](#pooling-the-observations-across-a-whole-link) forces a correction to the independent-hit prediction at sample size $\sqrt{t/\log t}$. Equation (7) evaluates that correction across every pair of links. **The strict gain remains open.** The statements about genuine graphs use the draft [contact and degree conclusions](uniform-links.md#statements). There is no new Lean verification.

## Proof flow

1. Cover all fixed depths by a uniform ordered maximum clique and record every link obtained by freeing positions. Use degree saturation and completion ceilings to control the law of the root and every sublink.
2. Test the views from one link into another. Before conditioning on the rest of the root, prove an $L^1$ clique count in the common neighborhood of a uniformly chosen clique and an independent vertex. Only then bias by the number of possible root completions.
3. Test positivity, entropy and consistency of the resulting intensities, including conditioning on another clique member. Keep the cap $\alpha<t$ on the union of the independent singleton links and test it separately.
4. In the remaining family ask for a single exterior neighborhood compatible with a growing collection of observed edges. Use the cap through the contact theorem to find a family of trees. Compare two avoidance probabilities on that family. The surviving possibility is a large relative change in at least one probability, even if all bounded observations agree.
5. Impose one exterior law across a whole link. Compare its factorial moment with the available independent tuples, then compute the size of the required change along repeated link restrictions.

## The indexing and the order of limits

Write $L=\log t$, $q=L/t$, $s_j=tq^{-j}/j!$ for $j\ge0$, and
$$
 M_j(h)=\prod_{i=0}^{h-1}s_{j-i},\qquad 0\le h\le j+1 .
$$
The empty product is one. Write $(j)_b$ for a falling factorial, zero for $b>j$. A saturated row $m$ means a sequence of $K_{m+2}$-free graphs with $\alpha<t$ and order $(1+o(1))s_m$. We work at **fixed** $m$ as $t\to\infty$. For $m=0$ the graph is independent.

Use [tightness in every preceding row](uniform-links.md#tightness-in-every-preceding-row). There are $(1+o(1))M_m(h)$ ordered $h$-cliques. The number of ordered completions of an $h$-clique to an $(h+r)$-clique is at most $(1+o(1))M_{m-h}(r)$ for $h+r\le m+1$, with the trivial convention for zero additional vertices. Its average is asymptotic to this ceiling. Thus the marginal on any $h$ specified positions of a uniform ordered $(m+1)$-clique has total variation distance $o(1)$ from uniform on ordered $h$-cliques. Its link, for $h\le m$, is a saturated row $m-h$ in probability. All convergence claims about sequences of saturated links pass to such random links by subsequence selection.

Take a uniform ordered maximum clique $v_1,\ldots,v_M$, $M=m+1$, and set
$$
 H_S=G\left[\bigcap_{i\notin S}N(v_i)\right],\quad
 \emptyset\ne S\subseteq [M],\qquad H_\emptyset=\varnothing.
$$
We identify induced subgraphs with their vertex sets in intersections. Then $H_S\cap H_T=H_{S\cap T}$ exactly. The order of $H_S$ is asymptotic in probability to $s_{|S|-1}$. The vertices in the named positions of $S$ form a maximum clique of $H_S$. In particular the singleton links are disjoint independent sets of size $(1+o(1))t$.

Restriction to positions in $U$ is exact. Reveal the positions outside $U$, pass to $H_U$ and keep the remaining positions, conditionally a uniform ordered maximum clique there. All the $H_S$ for $S\subseteq U$ are the same induced graphs under this operation. Auxiliary observations can include independent vertex or clique samples from specified $H_S$, the induced graph on sampled marks, and any countably many real statistics computed within these restricted structures. Sample conditionally independently given the rooted graph and use a cemetery value on an empty sample space. For quantities without tightness estimates take compact coordinates, for example $z/(1+z)$ for nonnegative counts, retaining the value one as possible escape to infinity. This makes no assertion about their untruncated means.

If $A_{m+2}=\limsup R(m+2,t)/s_m=1$ for every fixed $m$, first choose a saturating sequence **separately for each $M$**, then take a subsequential limit of all the finite-window observations for that $M$. Use the same local definitions in every ambient dimension. Take a further diagonal subsequence $M\to\infty$ for the laws of the restrictions to $[k]$, $k=1,2,\ldots$. Each restriction map just forgets coordinates, so the limits agree and define a law on the countable array. Symmetry under finite permutations follows from the uniform root law, for equivariantly defined observations. This does not assume uniqueness of a saturated row's law, simultaneous limsups at the same $t$, or estimates uniform in a growing row. Unscaled edges between independent free vertices generally disappear. Rare conditional laws below are additional coordinates measured **before** taking any limit.

## A count before biasing the roots

In row $m\ge1$ take a uniform ordered $d$-clique $D$ and an independent uniform vertex $x$. Put
$$
 Z_b(D,x)=\#\{\text{ordered } b\text{-cliques in } N(D)\cap N(x)\}.
$$
For $0\le d\le m$, $1\le b\le m+1-d$ and $b\le m$,
$$
 \frac{Z_b(D,x)}{M_{m-d}(b)\,(m)_b q^b}\longrightarrow1
 \quad\text{in }L^1 . \tag{1}
$$
For $d=0,b=m+1$ the count is zero. In (1) the marginal case $d=m,b=1$ has denominator $mL$.

For $b=1$ this is [uniform contact with a clique link](uniform-links.md#recounting-the-common-neighborhoods), or degree saturation for $d=0$. For $b\ge2$ mark the first vertex $w$ of the counted clique. Given $w$ in the uniform triple law on $(D,x,w)$ with $w\in N(D)\cap N(x)$, the pair $(D,x)$ is a uniform ordered $d$-clique and an independent vertex in the link of $w$. Its weight at $w$ is the order of that link times its ordered $d$-clique count. The bound on both quantities and the first-moment asymptotics show that atypical links have vanishing weight.

Apply (1) at $m-1,b-1$ in the typical links. To justify mean errors even at atypical $w$, the sum of the smaller count over $(D,x)$ at a given $w$ is bounded by
$$
 (1+o(1))M_{m-1}(b-1)\,M_{m-b}(d)\,s_{m-b}.
$$
Indeed first choose the other $b-1$ vertices, then $D$ and $x$ separately in the link of the resulting $b$-clique. The sum of these ceilings over all $w$ is asymptotic to the total count, since choosing an ordered $b$-clique first gives typical links at the ceilings. Thus no exceptional mass is lost. Summing the absolute errors over triples and dividing by the number of $(D,x)$ gives
$$
 Z_b=Z_1\,M_{m-d-1}(b-1)(m-1)_{b-1}q^{b-1}
      +o_{L^1}\!\left(M_{m-d}(b)(m)_b q^b\right).
$$
Here the leading product of scales is also the reverse count divided by the number of pairs, by $s_{j-1}/s_j=jq$. This proves (1).

## What one link sees in another

For finite nonempty $S,T$, put $u=|S\cup T|$, $s=|S|$. Take a uniform vertex $x$ of $H_T$ conditionally on the root. Let $F_b(x,S)$ be the fraction of ordered $b$-cliques of $H_S$ contained in $N(x)$. For $1\le b\le s$,
$$
 \boxed{\displaystyle \frac{F_b(x,S)}{q^b}
        \xrightarrow{\mathbb P} (u-1)_b .} \tag{2}
$$
When $b=u$ the count is identically zero. The convergence holds jointly for any fixed list of the observations in (2). Equivalently for most roots, all but a vanishing fraction of the vertices of $H_T$ pass every test on a fixed list with any fixed tolerance.

To see this, restrict to $U=S\cup T$ and write $m=u-1$, $d=|T\setminus S|$, $a=|S\setminus T|$. The zero case follows from clique exclusion in $H_U$. The $d$ positions form $D$, the $a$ positions form $A$ and $H_S=N(D), H_T=N(A)$ within $H_U$. Forget the remaining positions. The marginal law of $(D,A)$ is within $o(1)$ in total variation of the uniform ordered $(d+a)$-clique law. This step uses the completion ceiling even if $d+a=u$. Sampling $x$ uniformly from $N(A)$ is then within $o(1)$ in total variation of choosing uniformly from all triples $(D,A,x)$ satisfying these requirements. Indeed the weight $|N(A)|/s_{m-a}$ is bounded above by $1+o(1)$ and tends to one in probability. We have $a,d\le m$ since both index sets are nonempty.

For uniform triples the pair $(D,x)$ is reweighted from the independent law of (1) by $Z_a/\mathbb E Z_a$, taking $Z_0=1$. By (1) this derivative tends to one in $L^1$. This is the rare conditioning step. In particular (1) for $Z_b$ transfers in probability, and the count of ordered $b$-cliques of $H_S$ is asymptotic to $M_{m-d}(b)$. The argument proves (2). It does not assert convergence in mean after the bias, which would need control of a product of counts.

For example the view from any one singleton link into a different one is $(1+o_{\mathbb P}(1))L$ contacts. From a vertex of a disjoint $h$-position link into the same singleton the prediction is $hL$. In general the normalized degree matrix is $K_{ST}=|S\cup T|-1$. Its quadratic form on real vectors of finite support and zero sum is
$$
 \sum_{S,T}c_S c_T K_{ST}=-\sum_i\left(\sum_{S\ni i}c_S\right)^2.
$$
There is no positive-semidefiniteness requirement on an adjacency matrix. In particular the negative directions here do not contradict positivity of the probability law. Another tempting test would interpret $(m)_b$ as the moments of a nonnegative random rate. Already $(m)_2<m^2$ refutes that interpretation. It would require conditional iid hits on the members of a clique. These positions are exchangeable only up to the finite clique size in that row.

## A positive model for the bounded observations

Here is an explicit consistent system of **finite sparse intensities**. It also allows fixed patterns outside the observations proved above. Those extra intensities are choices in the model. For a finite edge pattern $F$ on labelled marks, prescribe the probability of all its edges, with other pairs unspecified, by
$$
 P_m(F)=q^{e(F)}\prod_{k\ge2}c_{m,k}^{\,C_k(F)},\qquad
 c_{m,2}=m,\qquad c_{m,k+1}=c_{m-1,k}/c_{m,k}
 \quad(2\le k\le m+1).
 \tag{3}
$$
Here $C_k$ counts unordered cliques, $c_{0,2}=0$, and all factors for $k\ge m+2$ are zero, with $0^0=1$. Equivalently set the probability to zero whenever $F$ contains the forbidden clique. The recursion makes every coefficient needed on allowed patterns strictly positive.

* On any fixed number of marks the induced probabilities obtained by inclusion-exclusion are nonnegative for all sufficiently small $q$. An allowed pattern has leading term $P_m(F)>0$ and the other terms cost at least one extra power of $q$. A forbidden pattern and every enlargement have zero mass. The empty edge moment is one. Restricting the marks preserves all edge moments, so it preserves their law.
* If $z$ is required adjacent to each of $h$ marks, the edge moment on the $h$ marks conditional on this event is exactly $P_{m-1}(F)$. In fact every old $k$-clique contributes the product $c_{m,k}c_{m,k+1}=c_{m-1,k}$, and the $h$ prescribed edges contribute $(mq)^h$, which cancels. This holds for $m\ge1$. Repetition gives the link law including the forbidden clique endpoint.
* A new mark adjacent to a prescribed clique of size $b$ has conditional probability $(m)_bq^b$, by conditioning successively on one clique member. Thus the mean link sizes with ambient scale $s_m$ have exactly the prescribed scales. The entropy cost for this event is $b\log(1/q)-\log (m)_b$ for $b\le m$, additive along the link chain. For (2), first remove the common fixed positions outside $S\cup T$. Require $D\cup A$ to be a clique, $x$ joined to $A$, and a fresh $b$-clique joined to $D$. The ratio for also joining $x$ to the fresh clique is precisely $(u-1)_bq^b$. Every new clique created by the extra edges lies among $x$ and the fresh vertices since $D$ and $A$ are disjoint and unspecified edges are omitted from the pattern. Additional root positions can be included in the original clique without changing this argument.
* Conditional on an **induced** root pattern of positive probability, separate sets of free marks need not have independent exact laws after conditioning away missing edges of that pattern. At leading order, with no prescribed cross edges, the contributions from the two sides do factor, since each clique of the prescribed union lies on one side. This agrees with deterministic limits for the normalized counts and permits independent repetitions of the recorded observations. Nothing here requires an independence assumption on the unobserved edges of a finite Ramsey graph.

For a single test against a clique, drawing without replacement from $Q$ objects of which $m$ are marked gives the same leading intensities $(m)_b/(Q)_b$ at $Q\sim 1/q$. One success leaves $m-1$ marked objects. Raising the dimension raises the number of marks too. It does not extend the $m$-row experiment to infinitely many slots at fixed $m$. The construction (3) gives simultaneous consistency for the different fixed experiments in the sense of finite restrictions and exact conditioning just described. It does **not** take one positive $q$ and assert that the laws exist on arbitrarily many vertices. Even in the triangle-free row, that stronger extension is false below.

For a check on the first scale with a nontrivial number of unconditioned edges, take $r=\lfloor z/\sqrt q\rfloor$ independent vertices of a single saturated row $j\ge1$, $z>0$ fixed. Their edge count tends to a Poisson variable of mean $jz^2/2$. In each fixed factorial moment, disjoint pairs give the claimed contribution. A union of pairs on $v$ positions in $c$ connected components has probability at most $O(q^{v-c})$ by exposing a spanning forest and using the degree ceiling. Its contribution is $O(q^{v/2-c})$, negligible if some component has at least three vertices. Repeated vertices have probability $O(r^2/s_j)=o(1)$. In row zero the edge count is zero. Thus the probability of independence changes by a factor $e^{z^2/2}$ on passing to a typical vertex link. These scalar laws admit a joint coupling by adding independent Poisson increments as $j$ increases. The coupling makes no assertion about actual samples conditioned on the same exceptional event in the parent.

## Keeping the independence cap on all singleton links

The cap gives more than individual orders. For two singleton links of orders $(1+o(1))t$, their crossing graph must contain a matching of order $(1-o(1))t$. This follows by taking a minimum vertex cover of the bipartite graph and using $\alpha<t$. The union of **every** fixed number must also have independence below $t$.

These conditions can hold simultaneously with the singleton degrees in (2). For each label $i$ make an independent page $P_i$ of size $t-1$ containing $v_i$. Between distinct pages include every edge incident with either marked vertex. On the remaining cross pairs use independent coins of probability
$$
 p=(L+5\log L)/t.
$$
This gives a consistent random array on countably many labels for each $t$. Statements with high probability below concern every fixed finite restriction as $t\to\infty$. The marked vertices form a clique. In a restriction to $k$ labels, the common neighborhood of all the marks except $v_i$ is exactly $P_i$ and the graph is $K_{k+1}$-free. A typical vertex in another page has $(1+o_{\mathbb P}(1))L$ neighbors in $P_i$. This holds also into any prescribed positive fraction of a page, with the corresponding factor, if chosen independently of the cross edges being examined.

Here is a check of $\alpha<t$ on each fixed restriction. It is immediate at $k=1$. With high probability every unmarked vertex has at least three unmarked neighbors on every other page, by a binomial tail and union bound. An independent $t$-set cannot contain a marked vertex. If it has no page larger than $t/2$, it has at least $t^2/4$ cross pairs. Its expected count is at most $2^{kt}\exp(-pt^2/4)=o(1)$. Otherwise put $t-r$ on the largest page, $1\le r<t/2$. The $r$ other vertices must have all their neighbors on this page inside a set of at most $r$ unmarked vertices. Union bound over both sets and use the minimum of three contacts. For $r\le t/L^2$ the cost at size $r$ is at most
$$
 k\left[\frac{C_k t^2}{r^2}(rp)^3(1-p)^{t-2-r}\right]^r.
$$
This is summable with sum $o(1)$ since the bracket is $O_k(r/(t^2 L^2))$. For $r>t/L^2$ omit $(rp)^3$. The bracket is then $O_k(L^4 t^{-1/2+o(1)})$. This proves the assertion. In particular all fixed restrictions can be taken in the order of limits of the hierarchy. There is no claim of an infinite graph satisfying $\alpha<t$ at fixed $t$.

This model omits the other strata of the larger links, whose orders grow by a factor of order $1/q$ at each additional position. It tests the cap on the pages themselves. The [weighted completion estimate](simultaneous-factorial-links.md#marking-whole-completions-before-one-more-root) in actual links permits broader adaptive marks than the independent-coin assertion here.

## A growing extension test that fails for the exact rule (3)

The first row $m=1$ already exhibits a distinction between consistent sparse intensities and an exact extension law. In this row (3) gives $P_1(F)=q^{e(F)}$ for every triangle-free edge pattern. Consider a rooted tree $D$ with root $v$, $a$ children and $b$ separate leaves at each child. Require all tree edges, leaving all other pairs unspecified. A hit means adjacency to one additional vertex $x$. For any subset of tree vertices, (3) gives the conditional probability of hitting all of them as $q^r$ if the subset is independent in the tree and has size $r$, and zero otherwise. This conclusion is being tested as an **exact** extrapolation.

Let $E$ be the event that all leaves are missed. Inclusion-exclusion under this rule would give
$$
 \begin{aligned}
 \Pr(E)&=(1-q)^{ab},\\
 R:=\Pr(v\text{ hit}\mid E)&=q,\\
 W:=\Pr(\text{all children missed}\mid E)
   &=\left(1-\frac{q}{(1-q)^b}\right)^a.
 \end{aligned} \tag{4}
$$
Indeed in the last numerator each branch contributes $(1-q)^b-q$, since including a child forbids all its leaves. Necessarily $R\le W$ by triangle exclusion. Take
$$
 0<\delta<1/2,\qquad
 a=\lceil 2 t^\delta\rceil,\qquad b=\lfloor(1-\delta)t\rfloor .
$$
Then $q/(1-q)^b=(1+o(1))L t^{-\delta}$ and $W=t^{-2+o(1)}$, whereas $R=t^{-1+o(1)}$. This rules out the exact rule, even if only the two conditional estimates are required to hold to factors $t^{o(1)}$. The event used in the ratios would have probability $\exp(-(2(1-\delta)+o(1))t^\delta L)$. Ordinary convergence in probability of bounded counts gives no such relative estimates.

### These trees occur, even with controlled extra edges

Take a saturated triangle-free graph. Choose a typical vertex $v$ and put $P=N(v)$. We have $|P|\sim t$ and
$$
 \sum_{w:\,d_P(w)>2L}d_P(w)=o(t^2)
$$
by the [independent-set contact estimate](uniform-links.md#statements), since $s_1 L=t^2$. For a typical $v$, all but $o(t)$ vertices of $P$ have degree $(1+o(1))t$ by degree saturation and the degree cap. Thus there are $(1+o(1))t$ child candidates each with $(1+o(1))t$ neighbors in $B=\{w:d_P(w)\le 2L\}\setminus(\{v\}\cup P)$. Use these candidates only.

Choose $2a$ distinct children uniformly. A given $w\in B$ belongs to the neighbor lists of at most $2L$ candidates. The expected number of repeated entries, counting all entries in lists of multiplicity at least two, is $O(a^2 L)=o(at)$ by summing pair collisions over $w$. Here $\sum_w d_P(w)\le t^2$. Delete every repeated entry. The expected number of edges between the remaining lists is $O(a^2 t L)$, since $B$ has $O(t^3/L)$ edges, the lists are independent sets, and an edge requires two different selected children with chance at most $O((aL/t)^2)$. There is a choice with both costs at most four times these bounds.

Pick $\delta<\gamma<1$. Remove leaves with more than $t^\gamma$ neighbors in the other lists, losing $O(a^2 t^{1-\gamma} L)=o(at)$ leaves. At least $a$ children retain at least $b$ leaves. Keep $a$ such children and $b$ leaves per child. Triangle exclusion and removal of repeated entries guarantee that the only extra edges on this vertex set run between different leaf lists. Their number is $O(a^2 t L)$ and their maximum degree is at most $t^\gamma$. The prescribed tree is a subgraph, with no requirement that it be induced. The cap matters here through contact concentration. Taking $\delta$ arbitrarily small gives tests at every fixed order exponent just above one.

### Imposing the extra edges and the neighborhood cap

The failure of (4) can be repaired even with much higher-order hit estimates. On **each** of the trees just obtained, including its extra edges, there is a law of a single exterior hit set $I$ such that

* $I$ is independent in the observed graph and $|I|<t$ surely.
* Uniformly over all independent subsets $J$ in that graph with $|J|\le k$,
$$
 \Pr(J\subseteq I)=(1+o(1))q^{|J|}\qquad
 \text{if } k=o(t^{1-\gamma}/L). \tag{5}
$$
* In (4) one now has $W=t^{-2+o(1)}$ and $R=t^{-3+o(1)}$.

In particular for every fixed $0<\epsilon<1$ choose $0<\delta<\gamma<\epsilon$ with $\delta<1/2$. The range then includes **all** independent tests of size at most $t^{1-\epsilon}$ on a tree with $\Theta(t^{1+\delta})$ vertices. These are probabilities in a relaxation for one row of an incidence table. With a uniform exterior vertex of a single finite host, the smallest nonzero probability is at least the reciprocal of the host order. Equation (5) is not a claimed pointwise test of such a host.

To prove this, first hit the root with probability $q$. Recursively a child of a hit vertex is missed, and a child of a missed vertex is hit with probability $r=q/(1-q)$, independently given the previous level. Use independent uniform variables for these decisions. Every vertex has marginal $q$ and the hits are tree-independent. The event of hitting all of $J$ has probability at most $r^{|J|}$. For a lower bound require all its uniforms at most $q$ and the uniforms of all its immediate parents outside $J$ above $r$. This costs at most a factor $(1-r)^{|J|}$ relative to $q^{|J|}$.

Condition the law on avoiding both endpoints of every extra edge being hit, and on fewer than $t$ total hits. Even after forcing the uniforms in the lower bound, the chance of a conflict touching $J$ is at most $k t^\gamma r=o(1)$. All other extra edges cost at most $O(a^2tLr^2)=o(1)$ because $\delta<1/2$. The expected total hit count under this forcing is at most $k+(1+a+ab)r=o(t)$. By Markov the conditioning succeeds with probability $1-o(1)$, both under the forcing and without it. Since $kq=o(1)$, the upper and lower bounds prove (5).

On $E$ the two new conditions are automatic, so they have no effect on $R,W$. Put $f=(1-r)^b$. Given a hit root the conditional probability of $E$ is $f^a$, whereas given a missed root it is $(r+(1-r)f)^a$. Thus with
$$
 B=q+(1-q)(1-r+r/f)^a
$$
one has
$$
 R=\frac qB,\qquad W=\frac{q+(1-q)(1-r)^a}{B}.
$$
Here $f=(1+o(1))t^{-1+\delta}$, $ar=o(1)$ and $\log B=(2+o(1))L$, proving the claims. The difference from (4) appears in the probability of a root hit after learning that an entire collection of large branches was missed. A multiplicative error tending to zero on each of the tests in (5) does not control that probability.

## Pooling the observations across a whole link

There is a quantitative restriction when one insists on the **same** incidence law on a larger domain. For instance in a saturated triangle-free graph $J$ of order $n\sim s_1$, a neighborhood $N(v)$ of size $\sim t$ has union of its neighbors covering $(1-o(1))n$ vertices by contact concentration. Thus pooling depth-two observations from one root can already expose nearly all of $J$.

Let $I$ be any random independent subset of $J$ with $\mathbb E|I|=pn$, $p\sim q$. Write $\mathcal I_k(J)$ for the ordered independent $k$-tuples of distinct vertices. For $k=\lfloor z/\sqrt q\rfloor$, $z>0$ fixed,
$$
 \frac{1}{|\mathcal I_k(J)|}
 \sum_{D\in\mathcal I_k(J)}\Pr(D\subseteq I)
 =\frac{\mathbb E (|I|)_k}{|\mathcal I_k(J)|}
 \ \ge\ (1-o(1))\,p^k e^{z^2/2}.                 \tag{6}
$$
Indeed the integer falling factorial, zero below $k$, has convex piecewise linear interpolation by its first differences. Its value at $\lfloor pn\rfloor$ is $(1-o(1))(pn)^k$ since $k^2/(pn)=O(1/L)$. The denominator is $(1+o(1))n^k e^{-z^2/2}$ by the Poisson count. The same proof works in the union just described, since removing $o(n)$ vertices costs $o(qn^2)$ edges.

So the prediction $(1+o(1))p^k$ on all independent $k$-sets cannot extend to the whole link at its measured marginal. This genuinely uses the common law, as the numerator is a single factorial moment. It does not claim that every such $k$-set lies within one of the trimmed trees above. Nor can $p^k$ be replaced by $q^k$ using only $p/q\to1$.

### The correction in every pair of links

One can evaluate the corresponding statistic throughout the hierarchy. Keep the notation of (2), with $j=s-1\ge1$, $m=u-1\ge j$, and set $Y=H_S\cap N(x)$, $p_x=|Y|/|H_S|$. For a uniformly chosen $D\in\mathcal I_k(H_S)$ given the root and $x$, the conditional probability satisfies
$$
 \boxed{\displaystyle
 \log\frac{\Pr(D\subseteq N(x)\mid H_S,x)}{p_x^k}
       =\left(\frac{j}{m}+o_{\mathbb P}(1)\right)\frac{qk^2}{2}
 }\quad
 \text{for } \liminf k\sqrt q>0,\quad kq\to0 .           \tag{7}
$$
Here conditioning on $H_S,x$ includes the actual graph and root. On the $\sqrt{1/q}$ scale the factor in the probability is $e^{j z^2/(2m)}$. In particular (6) is compatible with a typical vertex neighborhood at its own measured size. The exponent shift for a typical vertex within its own link is one unit of $qk^2/2$, regardless of the row.

To prove this, (2) at $b=1,2$ gives
$$
 |Y|\sim m q s_j,\qquad
 \frac{2e(Y)}{|Y|^2}=\big(j(1-1/m)+o_{\mathbb P}(1)\big)q .
$$
If $m=1$ the set $Y$ is independent. For $m\ge2$, all but a vanishing fraction of the edge mass in $Y$ is on vertices with degree $O(q |Y|)$. Here are details of this tail assertion. In the unweighted pair law of (1) put $d=m-j$ and choose $w$ in $N(D_0)\cap N(x)$ by the uniform triple law, with $D_0$ the $d$-clique. In the typical link of $w$ apply (1) for a single new vertex. The degree of $w$ in this intersection is asymptotic in $L^1$ after division by $(m-1)q s_{j-1}$. The atypical-link bound is exactly the one for $b=2$ in (1). Consequently the sum of absolute degree errors, divided by $m q s_j (m-1)q s_{j-1}$, tends to zero in probability for the unweighted pair by Markov. The same event transfers through the bias used in (2). Since $\lvert Y\rvert\sim m q s_j$ and $s_{j-1}=jq s_j$, deleting edges incident to vertices of degree above a large fixed multiple of $q|Y|$ costs $o_{\mathbb P}(q|Y|^2)$ edges.

For completeness, consider graphs on $N\ge c t$ vertices with ordered density $(\beta+o(1))q$, where $\beta\ge0$ is fixed, in which deleting $o(qN^2)$ edges gives maximum degree $O(qN)$. In the range of (7) their independent tuple counts satisfy
$$
 \log\big(|\mathcal I_k|/(N)_k\big)
       =-(\beta+o(1))q k^2/2.                       \tag{8}
$$
For bounded $k\sqrt q$ pass to a subsequential positive limit. The Poisson proof applies to the trimmed graph and the chance of seeing any deleted edge is $o(1)$. For $k\sqrt q\to\infty$, the upper bound follows in the trimmed graph by drawing ordered distinct vertices one at a time, conditional on the first $h$ being independent. Write $\Delta=O(qN)$. A uniform independent ordered $h$-tuple has each coordinate with point probabilities at most $1/(N-h(\Delta+1))$ by conditioning on all other coordinates. The same argument or two-coordinate conditioning gives point probabilities $O(1/N^2)$ for pairs of distinct positions. The expected degree at one position is at least the mean degree minus $O(hq)\Delta$ by the bound on its total variation from uniform. The expected pairwise common degree is $O(\Delta^2/N)$ by summing squared degrees. Therefore the expected union of the open neighborhoods has size at least
$$
 h(\beta+o(1))qN-O(h^2 q^2 N)
$$
uniformly for $h<k$. Divide by $N-h$ to bound the next failure probability and multiply the success bounds.

For the reverse bound when $k\sqrt q\to\infty$, sample vertices independently with probability $\rho=(1+\eta)k/N$ in the original graph, where $\eta\downarrow0$ and $qk=o(\eta^2)$. The probability of no edge is at least $(1-\rho^2)^{e}$ by positive association of decreasing events under a product law. This inequality follows by induction on the independent bits, since two decreasing functions of one bit have nonnegative covariance. The chance of fewer than $k$ sampled vertices is at most $\exp(-\Omega(\eta^2 k))$, negligible relative to that lower bound. Conditional on each larger size, independence is no more probable than at size $k$ by uniform subsampling. This proves (8).

Apply (8) to $Y$ and $H_S$ by subsequence selection. Their orders are at least a constant times $t$ with probability tending to one. The logarithmic cost of replacing the two falling factorials by powers is $O(k^2/t)=o(qk^2)$. The difference of the two densities in units of $q$ is $j/m+o_{\mathbb P}(1)$, proving (7). This proof works with $x$ chosen **before** the independent tuple. It does not exchange that sampling law for the law biased by $|Y|^k$.

For a sequence of individual vertex-link steps at any fixed depth $h$ the corrections on the $k\sim z/\sqrt q$ scale multiply to $e^{h z^2/2}$ in the ratio of independent-tuple densities. This is exactly the ratio already supplied by the Poisson probabilities in the starting and ending rows. Passing afterwards to $h\to\infty$ does not give a contradiction, since the starting probability itself decreases exponentially in $h$.

## The remaining obligation

Any one fixed row can be used to contradict universal saturation. A concrete sufficient pair of estimates in the triangle-free link would take a random embedding of the two-level tree and an exterior vertex, before seeing the exterior contacts. With $E$ of positive probability one would need, for example, $R\ge t^{-1.25}$ and $W\le t^{-1.75}$ under that **same** law. For the unconditioned probabilities this compares $\Pr(E,\ v\text{ hit})$ and $\Pr(E,\ \text{all children missed})$ to the same $\Pr(E)$. It is a sufficient criterion only. It could fail even at the level of the exponents, as the last model illustrates.

A more specific next test is to use **overlapping trees with the same exterior row**. For a fixed host and any distribution of the marked tree vertices independent of the exterior choice, the mass of exterior rows avoiding a leaf set $D$ is a single set function
$$
 Z(D)=\Pr_x(N(x)\cap D=\varnothing).
$$
For disjoint sets $D,B$, inclusion-exclusion gives the exact nonnegative differences
$$
 \sum_{C\subseteq B}(-1)^{|C|}Z(D\cup C)
   =\Pr_x(N(x)\cap D=\varnothing,\ B\subseteq N(x)).
$$
If $B$ contains an edge in the triangle-free link or has at least $t$ vertices this is zero. The count is an integer multiple of the reciprocal of the exterior population for uniform $x$. In particular the numerators for the test at a fixed tree are $Z(D)-Z(D\cup\{v\})$ and $Z(D\cup P)$, where $P$ is its child set. Use one exterior population for all trees being compared, for instance the full link with open neighborhoods. If sampling outside the displayed vertices instead, the population must be held fixed across the comparisons.

Equations (1)–(2) control leading counts before such large avoidance conditions. The tree construction supplies separate laws on separate observed sets. It does not give a common $Z$ with those differences, the same finite host, symmetric incidences and simultaneous link restrictions. The singleton example and (3) are likewise separate relaxations. An exclusion still requires a constraint on the joint realizations or quantitative control of the rare avoidance probabilities that survives the indicated errors.
