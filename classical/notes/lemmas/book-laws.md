# Choosing spines in two-root intersections

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft, 15 December 2026. Proof flow. The results below are outside Lean. Write $L=\log t$. Our graphs have $N$ vertices, mean degree $d$, $\alpha\le t$ and at most $t$ pages on each edge. We use the [earlier degree estimate](book-pairs.md#the-finite-comparison) $d\ge(2-o(1))NL/t$ when $NL^2/t^3\to\infty$.

The [classical discount](actual-divisors.md) sums improvements over many successive clique extensions. Here the first two adjacent pivots already leave at most $t$ vertices. Higher clique links need not shrink further by any comparable factor. The [single-round argument](single-round.md) also uses large log orders and caps for many clique ranks. What transfers is the [entropy cost of choosing an edge after revealing a page](nested-edge-laws.md). We can reveal **two** pages, prescribe the endpoint marginals exactly and charge only matchings between independent classes.

There are two consequences. The first gives a conditional exponent $(3+b)/2-o(1)$ for a vector advantage $b$, with no hypothesis on the first exceptional-pair graph. The second strengthens the [joint appearance test](book-joint.md) at $11/7$. It requires small intersections at both ends of the same spine, with a matching constraint and nearly uniform coverage. Neither gives an unconditional change of exponent.

## Paying once for a matching

Let $H$ have independence number at most $t$. Partition its vertices into independent classes. For nonnegative weights $a_i$ put
$$
 Q_H(a)=\sum_i a_i^2+2\sum_{B<C}\max_{M\text{ matching in }H[B,C]}
                         \sum_{ij\in M}a_i a_j.
$$
Then
$$
 \left(\sum_i a_i\right)^2\le c t Q_H(a),\qquad
 c=4,\quad\text{or } c=1\text{ for singleton classes}. \tag{1}
$$
For singleton classes merge two positive weights on adjacent vertices onto the one with the smaller weighted neighborhood outside the pair. This preserves their combined contribution within the pair and cannot increase $Q_H$. Finish on an independent support by Cauchy.

In general take independent uniforms $U_B$ on the classes and sample $i\in B$ if $U_B\le r a_i$. Expected size is at least $r\sum a_i-r^2\sum a_i^2$. For each class pair separately, bipartite weighted matching duality gives nonnegative prices $z_i$ with $z_i+z_j\ge a_i a_j$ on the cross edges and total equal to the maximum matching weight. Assign each edge to its higher priced end, breaking ties arbitrarily. Delete an assigned endpoint if both ends were sampled. At $i$ the expected loss for that class pair is at most
$$
 r^2 a_i\max_{j:\ ij\text{ assigned to }i} a_j\le 2r^2 z_i,
$$
taking an empty maximum as zero. All those $j$ use the same uniform. Thus $t\ge r\sum a_i-r^2 Q_H(a)$ for every $r>0$, proving (1). For unit weights the factor 2 in the loss per matching can be omitted using a minimum vertex cover. A star with $m$ leaves costs one matching edge even though the previous directed contact count was $m+1$.

## A law with prescribed endpoint marginals

Consider $R$ graphs as above, counting empty ones and treating a vertex in different graphs as separate occurrences. Let $W>0$ be their total order and $K=W/(Rt)$. Let $A$ be any upper bound on twice the sum of the unweighted matching numbers over all graphs and class pairs. Use a separate unit vector for each class in each graph. A symmetric probability law $P$ chooses two occurrences in the same graph, either equal or adjacent. Write $\lambda$ for the diagonal mass and $P^+$ for the conditional off-diagonal law. Define
$$
 B(P^+)=\max_{\|u_C\|=1}-\mathbb E_{ij\sim P^+}\langle u_{C(i)},u_{C(j)}\rangle .
$$
Vector choices are simultaneous across all graphs, with no compatibility required between different graphs.

Fix $p\in(0,1/2)$ and take $z>0$ with $\Pr(Z\ge z)=p$ for a standard normal $Z$. Choose constants $a>0$ and $h$ such that for two standard normals of correlation $\rho$,
$$
 \Pr(Z_1,Z_2\ge z)/p^2\le \exp(h+a\rho).
$$
For any fixed $0\le b<1$ we may take
$$
 s=z^2,\qquad a=s/(1-b)^2,\qquad h=ab^2+O(\log(2+s)). \tag{2}
$$
Indeed bound the joint event by its sum tail, at most $\exp(-s/(1+\rho))$ for $\rho>-1$, then use the normal tail lower bound and the tangent to $\rho/(1+\rho)$ at $-b$. At $-1$ the event is empty. At $b=0$ one may instead use $h=O(1/s)$ for large $s$ by the [sharper tail estimate](bonus-density.md#intermediate-gaussian-samples).

There exists such a law with **both marginals exactly uniform on the $W$ occurrences** and $\lambda\le\sqrt{c/(pK)}$. There are also symmetric coefficients $m_{ij}$ forming a fractional matching between each pair of classes, with $A'=\sum_{i\ne j}m_{ij}\le A$. Put $U_{ij}=m_{ij}/A'$ off the diagonal, and let $U_0$ be uniform on the diagonal. For $A'>0$ and $0<\lambda<1$, writing $H_2$ for binary entropy in nats and $P^0$ for the diagonal conditional law,
$$
\begin{aligned}
 &(1-\lambda)\{D(P^+\Vert U)+a B(P^+)-h\}
      +\lambda D(P^0\Vert U_0)\\
 &\quad\le\log\frac{cRt A'}{W^2}
      +H_2(\lambda)+\lambda\log\frac{W}{p A'}
 \ \le\ \log\frac{cRt(A+W/p)}{W^2}. \tag{3}
\end{aligned}
$$
For singleton classes take $m_{ij}=1$ on every oriented edge. For arbitrary classes $U$ depends on the optimizer. If there are no edges the conclusion needed is simply $K\le1$.

**Proof.** Let $X$ range over unit Gram matrices on classes, independently for each graph. Set $k_{ii}=1/p$ and $k_{ij}=\exp(h+a X_{C(i)C(j)})$ on edges. Minimize
$$
 Z=\sum_i e^{2v_i}/p+
    2\sum_{B<C}\max_M\sum_{ij\in M}e^{v_i+v_j} k_{ij},
 \qquad \sum_i v_i=0
$$
jointly in $v,X$, with the class-pair sum within graphs. The diagonal bounds the $v_i$ above on sublevel sets, and centering bounds them below. Thus a minimizer exists.

For each graph sample the classes with a common Gaussian projection of their vectors at threshold $z$, and apply (1) with weights $e^{v_i}\mathbf1_{\{C(i)\text{ sampled}\}}/p$. Every matching for a fixed class pair receives the **same** random multiplier. Taking expectations, then Cauchy across graphs and AM–GM, gives
$$
 Z\ge (\sum_i e^{v_i})^2/(cRt)\ge W^2/(cRt).
$$
This is where using class vectors matters.

At the minimum take a convex combination of active gradients whose inner product with every feasible displacement is nonnegative. For clarity, the directional derivative is the maximum of the active linear forms. On the convex hull of these finitely many gradients and the compact convex set of feasible displacements of norm at most one, bilinear minimax interchanges the maximum and minimum. Rescale to arbitrary displacements. This gives a mixture of maximizing matchings with inclusion coefficients $m_{ij}$, taking $m_{ii}=1$. Set
$$
 b_i=e^{v_i}/\sqrt Z,\qquad P_{ij}=b_i b_j k_{ij}m_{ij}
$$
on the allowed pairs. The derivative in $v$ gives constant row sums $1/W$. The derivative in $X$ says the chosen $X$ minimizes the off-diagonal mean inner product under this same law. Also $\sum b_i\le\sqrt{cRt}$ and $b_i^2/p\le1/W$, giving the asserted diagonal bound. Expanding $\sum P_{ij}\log(P_{ij}/m_{ij})$, the $v$ terms cancel. The result is
$$
 -\log Z+\lambda\log(1/p)+(1-\lambda)(h-aB(P^+)).
$$
Split into diagonal and off-diagonal laws and use the lower bound for $Z$. Maximizing the binary entropy expression gives the last bound in (3).

For singleton classes one even has $\lambda\le1/(pK)$. Let $Y_i$ be the normalized Gaussian indicator above. For fixed $Y$ give each positive vertex an independent exponential clock of rate $b_iY_i$. Local minima are independent. Their expected number, averaged over the indicators, is at least
$$
 \sum_i \frac{b_i}{\sum_{j\in N[i]} b_j\mathbb E[Y_iY_j]}
 \ \ge\ \sum_i\frac{b_i}{\sum_{j\in N[i]} b_j k_{ij}}
 =W\sum_i b_i^2.
$$
The first inequality is Jensen under the probability measure tilted by $Y_i$. Sum the independence caps to get $Rt\ge W p\lambda$. The same proof works at $p=1$ without Gaussian sampling, with $a=h=0$ and $Y_i=1$.

## One or two pages

Take one graph per ordered root tuple, using all vertices or any restrictions of the indicated common neighborhoods. Write $T$ for the cap on the number of oriented spines with these pages. The full choices give the following parameters.

| Pages | $R$ | $W$ | $T$ |
| --- | --- | --- | --- |
| One | $N$ | $Nd$ | $Ndt$ |
| Two, allowing repeats | $N^2$ | $\sum_i d_i^2\ge Nd^2$ | $Ndt^2$ |

Indeed each oriented edge has at most $t$ choices for each root, so $A\le T$. For singleton classes (3) also works with an unconditional reference choosing a uniform oriented edge and independent uniform page slots among $t$ per root, padding unused slots. Replace $A'$ by $T$ in the first bound and $U$ by this padded reference. This charges both the choice of spine and the choice of its pages by the entropy chain rule.

Fix $1/2\le\theta<1$, and consider $N\ge c_0 t^3/L^{1+\theta}$ for fixed $c_0>0$. A restriction retaining a fixed positive fraction of $W$ is allowed throughout, even a different restriction for each root tuple. All lower bounds on $K$ and upper bounds on $RtT/W^2$ below then hold up to fixed factors.

* With one root, $K=d/t\gtrsim t/L^\theta$ and $RtT/W^2=t^2/d=O(L^\theta)$. Use $p=L^{\theta+4}/t$, $b=0$ in (2) with the sharper estimate. The same law satisfies
$$
 D(P^+\Vert U)+(2-o(1))L B(P^+)\le(\theta+o(1))\log L .
$$
* With two roots put $\delta=2\theta-1$, $\rho=1-\theta$. Now $K\gtrsim L^\rho$ and $RtT/W^2\le Nt^3/d^3=O(L^\delta)$ for the full choice. Take $p=L^{-\rho}(\log L)^4$, so $\lambda=o(1)$ and $s=(2\rho+o(1))\log L$. Set $b=\delta$ in (2). Since $2\rho=1-\delta$, (3) gives
$$
 \boxed{\quad (1-\delta)\frac{D(P^+\Vert U)}{\log L}
                 + B(P^+)\le \delta+o(1).\quad} \tag{4}
$$
The same conclusion holds for any partition into independent classes, with the reference and vectors on classes as above. The off-diagonal endpoint laws have total variation distance at most $\lambda$ from uniform. At the leading scale $\theta=1/2$ this forces $B=o(1)$ even after revealing both roots. At the exact leading coefficient with all vertices and singleton classes, $RtT/W^2\le1+o(1)$, so the sharper bound at $b=0$ gives $D=o(1)$ and $B=o(1/\log L)$.

In particular if every such nearly balanced law on some positive restriction gives $B\ge b$ for fixed $0<b<1$, then
$$
 N\le t^3/L^{(3+b)/2-o(1)} .
$$
Apply (4) at each fixed $\theta<(1+b)/2$ in the stated range. It suffices to test low-entropy laws. For example at $11/7$ a uniform advantage strictly above $1/7$ suffices, and at $7/4$ one strictly above $1/2$ suffices. Here an advantage $b$ corresponds to weighted MaxCut SDP value $(1+b)/2$. This tests the **best** vectors for each law, so the vectors may depend on the spine weights.

## A version with exceptional contacts

For a fixed assignment of class vectors call a class pair bad if its inner product exceeds $-b$, with $0<b<1$. Let $A_{\rm bad}$ count twice the sum of matching numbers on bad class pairs. The argument before minimization at $v=0$ gives
$$
 \frac{W^2}{cRt}\le \frac{W+A_{\rm bad}}p+
               A\exp[-s b/(1-b)+O(\log(2+s))]. \tag{5}
$$
Use the exact joint probability bound $p$ on bad pairs. Thus for $b>\delta$ and any fixed
$$
 \delta(1-b)/(2b)<\gamma<\rho
$$
take $p=L^{-\gamma}$. Both $W/p$ and the last term are $o(W^2/(Rt))$ in the two-root setting. Consequently every such assignment must have
$$
 A_{\rm bad}\ \gtrsim\ T L^{-\delta-\gamma}.
$$
In particular a positive restriction with $A_{\rm bad}=O(T L^{-r})$ for any $r>\delta(1+b)/(2b)$ excludes this scale. At $11/7$ and $b=1/2$ it suffices to beat $r=3/14$. This test allows arbitrarily many exceptional edges concentrated on a few vertices of each class pair. For singleton classes the cost is simply the number of oriented exceptional edges over all root pairs. Neither (4) nor (5) assumes a restriction on $P$ from the earlier pair test.

The local independence cap alone cannot guarantee this advantage. A union of $t-1$ disjoint $r$-cliques has $\alpha=t-1$ and its uniform oriented edge law has $B=1/(r-1)$ by squaring the sum of the vectors on each clique and taking a regular simplex for equality. The uniform law has exact endpoint marginals. This example only concerns an individual intersection. Realizing many such intersections in one graph is a separate issue.

## Small intersections at both ends

We can get information on the earlier joint appearance problem even without a vector hypothesis. Use [the $11/7$ parameters and eligible sets](book-joint.md#what-must-happen-inside-the-remaining-page-sets)
$$
 k=L^{1/7},\quad F=NL^{11/7}/t^3\to\infty,\quad
 D=\epsilon NL/t,\quad p_0=k/F,\quad s_0=\lfloor Fk\rfloor .
$$
Take any disjoint packing of eligible sets $B$ with union $U$ of total ambient degree $S=\Omega(Nd)$. The earlier argument gives such a packing subject to the first pair-count hypothesis. Once given the packing, the following deduction needs neither that hypothesis nor record orders. For every $B,v$ choose a maximum $Q$-clique $K_v(B)$ in $B\cap N(v)$, replacing those of size $\le s_0$ by the empty set. The proof works for every tie breaking.

Use all ordered root pairs $x,y$. In $G[U\cap N(x)\cap N(y)]$ drop both endpoints of edges within any one $B$. The remaining classes are independent. Write $W$ for the surviving order sum. As in [the class count](book-joint.md#a-finite-inequality-when-the-clique-changes),
$$
 W\ge\sum_{u\in U}d_u^2-2t^2\sum_B e(G[B])
 \ge(1-o(1))DS,\qquad K=W/(N^2t)\gtrsim_\epsilon F k^3.
$$
The last bound uses $S=\Omega(Nd)$, with constants also depending on the coverage fraction.

For each surviving edge $uv$ with $u\in B$ impose the following requirements at the contact from $v$ to $B$.
* $u\in K_v(B)\cap K_x(B)\cap K_y(B)$.
* For at least one $z\in\{x,y\}$,
$$
 0< |K_v(B)\cap K_z(B)|<\sqrt{p_0|K_v(B)|}<|K_v(B)|/F .
$$
Impose **both requirements also with $u,v$ exchanged**, using the class of $v$. The successful root may differ at the two ends. Call such edges admissible.

For any integer $1\le j=o(K)$ we can select only admissible edges, separately for each root pair, so that

1. the edges between any two classes form a matching,
2. no occurrence has selected degree above $j$,
3. the fraction of occurrences with selected degree below $j$ is $O(F^{-1/2}+\sqrt{(1+j)/K})$.

In particular one may take $j=\lfloor k^3\rfloor$. Almost every surviving triple $(x,y,u)$ must then extend to that many **distinct other classes**, with simultaneous small intersections. A failure on a positive fraction of triples would suffice for the $11/7$ bound under the earlier first pair test.

**Proof.** In any collection of matchings between class pairs, at most
$$
 C=3t^2\sum_B E_B+t^2 S/p_0=O_\epsilon(t^2 S/p_0)
$$
edges can fail admissibility, summed over root pairs. Indeed a dropped incidence at $v,x$ or $y$ costs at most $t^2$ choices by the three charges of [the earlier proof](book-joint.md#a-finite-inequality-when-the-clique-changes), where $E_B$ is its number of discarded incidences and (5) there bounds the sum. When all three memberships hold and neither root gives a small intersection, writing $g=|K_v(B)|>0$, at most $t\sqrt{g/p_0}$ neighbors of $v$ qualify for each root since $\sum_{z\sim v}|K_v(B)\cap K_z(B)|\le tg$. Each such contact $(x,y,v,B)$ pays for **at most one** matching edge, even if there are many candidates $u$. Sum the squares over $v,B$. This charges failures at either end. The scale comparison is
$$
 \frac{N^2t C}{W^2}=O_\epsilon\left(\frac{Nt^3}{p_0D^3}\right)=O_\epsilon(1/F).
$$

Greedily add admissible edges while respecting the two upper limits, until maximal. Let $m$ be the total number of occurrences of degree below $j$. In the subgraphs they induce, take maximum matchings separately on all class pairs. Apart from at most $C$ failures, every matching edge must touch a contact already used by the greedy selection. Otherwise it could be added. This includes the selected edges themselves. The selected edges occupy at most $jW$ contacts in all, each blocking at most one edge of the new matchings. Apply (1) with unit weights on the unsaturated subsets and sum by Cauchy to obtain
$$
 m^2\le 4N^2t(m+2C+2jW).
$$
Division by $W^2$ proves the claim.

The previous one-sided count could be paid by separate collections of spines or by many edges through a single center. This argument excludes those explanations on their own. It leaves open both the first pair-count test and the possibility of widespread matchings obeying the requirements. The unrestricted exponent remains $3/2$.

## Applying the entropy test only to admissible spines

Here is a way to combine the two conclusions. In the general setting of (3) mark an arbitrary symmetric set of excluded edges. Include all loops among the exclusions. Suppose **every** collection of matchings takes at most $J$ excluded oriented pairs, counting both orientations and including the $W$ loops. Set $\tau=J/(pWK)$. There is a law as before, but with $\lambda$ now the entire excluded mass, such that
$$
 \lambda\le 3\sqrt{2c\tau},\qquad
 (1-\lambda)\{D(P^+\Vert U)+aB(P^+)-h\}
 \le \log\frac{c(A+J/p)}{WK}. \tag{6}
$$
Here $P^+$ is conditional on inclusion, used when $\lambda<1$. One may take $U$ **uniform on the included oriented edges** and $A$ their count or an upper bound. Alternatively take $U$ proportional to $m$ on those edges and use their matching count as in (3).

Give excluded entries the constant kernel $1/p$. Within a class pair, the expectation of the sampled maximum is the unsampled maximum times the common joint multiplier in expectation. Each new kernel entry bounds that expectation from above, so the same lower bound on $Z$ holds. The $X$ derivative now sees exactly the included edges. In the entropy expansion the excluded terms use $\sum_{\rm excluded}m_{ij}\le J$, and on the included side $m_{ij}\le1$ allows the uniform reference. This gives the second inequality as in (3).

For any vertex subset $S$ of the occurrence space, the normalized objective restricted to $S$ is at most $2|S|/W$. In each active matching one could keep all edges outside $S$ and insert a maximizing matching inside $S$. Thus the latter weighs at most the active edges touching $S$. Average the active matchings, include the diagonal and use the marginals. The lower bound on the restricted objective gives
$$
 (\sum_{i\in S} b_i)^2\le 2cRt |S|/W .
$$
For $S=\{i:b_i>M/\sqrt{WK}\}$ this gives $|S|/W\le 2c/M^2$. Excluded pairs meeting $S$ cost at most $4c/M^2$ in mass, and all the others at most $M^2\tau$. Taking $M^2=\sqrt{2c/\tau}$ proves (6).

Return to the packing above and exclude exactly the inadmissible edges and loops. We have
$$
 J=W+2C,\qquad J/(WK)=O(1/F),\qquad A/(WK)\le Ndt^2/(WK)=O(k/F^2).
$$
The last estimate uses $W\gtrsim DNd$ and $d\gtrsim NL/t$. Suppose $F\ge k^\sigma$ with fixed $0<\sigma\le1/2$. Take $p=k^{-\sigma}(\log k)^4$ and use (2) at $b=1-2\sigma$. Now $s=(2\sigma+o(1))\log k$, and (6) yields a law on admissible spines whose marginals differ from uniform by $o(1)$ in total variation, with
$$
 \boxed{\qquad 2\sigma\,\frac{D(P^+\Vert U)}{\log k}
     + B(P^+)\le 1-2\sigma+o(1).\qquad} \tag{7}
$$
Thus if the first pair-count test supplies the packing whenever $F\to\infty$, and every such nearly balanced law on its admissible spines admits a class-vector advantage at least $b_*>0$, then
$$
 N\le t^3/L^{\,3/2+b_*/14-o(1)} .
$$
Indeed take each $\sigma>(1-b_*)/2$ up to $1/2$, using $0<b_*\le1$. The benefit over (4) is that the vector test only sees the simultaneous small intersections. The loss is a smaller exponent gain and the need for the packing. A positive advantage on these residual laws is still unproved.

## Finite checks

Diagnostic, job `book_laws_1215`, exited zero. On 61 graphs, 3,648 nonempty intersections included 2,472 isolated vertex occurrences. The weighted matching inequality held in all tests. Twice the matching count improved strictly on the directed contact count in 1,255 intersections. The maximal selection check with arbitrary marked contacts passed 183 tests. The zero-slope singleton scaling passed on all 61 families. The other checks used 30 simplex examples with the lognormal kernel $\exp(sX)$ (diagonal $\exp s$) and six star or matching controls. They do not verify the general convex optimization argument or any asymptotic conclusion.
