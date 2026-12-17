# Sampling groups with small target sets

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. See the problem page. The proof uses the draft [uniform contact estimate](uniform-links.md#statements) in triangle-free graphs at the Ramsey ceiling. Neither the stability input nor this deduction has been checked in Lean.

## Result

Write $L=\log t$, $q=L/t$, $p=\sqrt q$, $U=t^2/L$. In the [independent two-label model](reversed-labels.md#result-for-a-random-assignment), take a triangle-free $H$ of order $h\sim U$, $\alpha(H)<t$. A root $x$ has neighborhood $H$. The $N\sim t^3/(2L^2)$ outside vertices $y$ receive independent uniform ordered pairs $(a_y,b_y)$ of labels in $H$, with replacement. The neighbors of $y$ in $H$ are exactly
$$
 S_y=N_H(a_y)\cup N_H(b_y).
$$
After the draws allow arbitrary outside edges, subject to the full parent being $K_4$-free with independence number below $t$. For fixed $0<\eta<1/2$ put
$$
 c(a,b)=|N_H(a)\cap N_H(b)|,\qquad
 F_a=\{b:c(a,b)\le(1/2+\eta)L\}.
$$

If a completion exists with probability bounded away from zero, then **for every fixed $C$**
$$
 \boxed{\quad |\{a:|F_a|\le Cph\}|=o(h).\quad} \tag{1}
$$
Thus $|F_a|/(ph)$ tends to infinity in probability for a uniform label. In particular the global proportion of low pairs must be $\omega(p)$. The [triangle test](reversed-labels.md) gave a fixed multiple of $p$ even inside each macroscopic square. Equation (1) strengthens the conclusion for degrees measured against the full label set. It does not assert the diverging multiplier inside every restricted square.

## A general obstruction in a triangle-free link

Let $J$ be triangle-free with order $\sim U$ and independence number below $t$. Then $\Delta(J)<t$. Use only the following contact property for this step, with $d_I(z)=|N_J(z)\cap I|$,
$$
 \sup_{I\ {\rm independent}}\ \sum_{z\in J}|d_I(z)-q|I||=o(UL). \tag{2}
$$
It follows from [uniformity at the ceiling](uniform-links.md#statements) for $m=1$.

First, take $A,B\subseteq J$ with $|A|\ge t^{1+\delta}$ for fixed $\delta>0$, $2e(A)=O(q|A|^2)$ and $|B|=\Omega(U)$. For ordered edges we have
$$
 e^\to(A,B)=(1+o(1))q|A||B| . \tag{3}
$$
Indeed for each fixed $\epsilon>0$ there can only be $o(|A|)$ vertices in $A$ sending fewer than $(1-\epsilon)q|B|$ edges into $B$. Otherwise their induced graph has order $\Omega(|A|)$ and average degree at most $D=Kq|A|$ for a sufficiently large fixed $K$. By [Shearer's bound](https://doi.org/10.1016/0012-365X(83)90273-X) with $\log D\ge(\delta-o(1))L$ it has an independent set of size $\Omega(t)$. This contradicts (2) summed over $B$. The same reasoning applies to excesses. Since degrees are at most $t=O(q|B|)$, these exceptional vertices have negligible total effect. The sets may overlap and both may be adaptive.

Here is the group form. Take a scale $r=o(1)$ with $rU\ge t^{1+\delta}$ for fixed $\delta>0$. In $J$ let disjoint classes $C_i$ have total size $\Omega(U)$ and maximum size $o(rU)$. Suppose the corresponding target sets $T_i\subseteq J$ satisfy $\sum_i |T_i|=O(U/r)$ and $B_0\subseteq J$ has size $\Omega(U)$. Then
$$
 \boxed{\quad \sum_i e(C_i)=O(rtU)
 \quad\Longrightarrow\quad
 \sum_i e^\to(C_i,B_0\setminus T_i)=\Omega(tU).\quad} \tag{4}
$$
This imposes no labeling or independence of the choices. One can take $B_0$ to be a single layer of the link.

Suppose the latter sum is $o(tU)$ on a subsequence. Independently sample entire classes at rate $s=\gamma r$ for sufficiently small fixed $\gamma>0$. Let $A$ be their union and $B$ the part of $B_0$ outside all their targets. Then
$$
 \begin{aligned}
 \mathbb E|A|&=\Omega(rU),&
 \operatorname{Var}|A|&\le s\max_i |C_i|\sum_i |C_i|=o((rU)^2),\\
 \mathbb E |B_0\setminus B|&\le s\sum_i |T_i|\le |B_0|/8,&
 \mathbb E e^\to(A,B)&=o(rtU),\\
 \mathbb E e(A)&\le s\sum_i e(C_i)+s^2e(J)=O(r^2tU).
 \end{aligned}
$$
The linear cost of edges in a repeated class is essential. By Chebyshev and Markov there is a choice with $|A|=\Theta(rU)$, $|B|\ge |B_0|/2$, $e(A)=O(q|A|^2)$ and $e^\to(A,B)=o(q|A||B|)$. This contradicts (3), decreasing $\delta$ slightly to absorb fixed constants.

## Applying the obstruction

Suppose that on a subsequence $W=\{a:|F_a|\le Cph\}$ has size at least $\beta h$ for some fixed $\beta>0$. Keep $W$ fixed before any draws. For $v\in H$ work in the triangle-free link $J_v=G[N_G(v)]$. Put
$$
 B_v=\{z:a_z\in N_H(v)\},\qquad
 C_{v,a}=\{y:a_y=a,\ b_y\in W\},\quad a\in W\cap N_H(v).
$$
The classes lie in $B_v$. Set
$$
 T_{v,a}=\{z\in B_v:a_z\in F_a\ \text{or}\ b_z\in F_a\},
 \qquad r=p/L.
$$
Here $rt=1/p$, $rU=1/p^3=t^{3/2+o(1)}$. We will apply (4) at a single $v$ satisfying all the estimates below.

**Sizes.** For almost every $v$ in $H$, $d_H(v)\sim t$ and $|N_H(v)\cap W|=(|W|/h+o(1))t$, by degree saturation and uniform cuts in $H$. The membership probability for outside rows in $J_v$ is $2d_H(v)/h-(d_H(v)/h)^2$, and that in $B_v$ is $d_H(v)/h$. Thus with high probability almost every $v$ gives $|J_v|\sim U$, $|B_v|\sim U/2$. The total class size is $( (|W|/h)^2/2+o(1))U$ there. Each individual label occurs as first coordinate $O(N/h)=O(1/q)=o(rU)$ times simultaneously with high probability. These estimates follow from binomial concentration, since $N/h\sim t/(2L)\gg\log h$.

**Cost of the targets.** Counting over $v$ first gives the exact sum
$$
 \sum_{v,a}|T_{v,a}|=
 \sum_{a\in W}\sum_{z:\ a_z\in F_a\ {\rm or}\ b_z\in F_a} c(a,a_z).
$$
For the first event the summand is at most $(1/2+\eta)L$ and the probability at most $Cp$. For the second use independence of the two coordinates and $\mathbb E_i c(a,i)\le t^2/h=O(L)$. Thus the expectation is $O(hNpL)=O(hU/r)$.

**Edges inside one class.** Write $Z_a=\{w:c(a,w)=0\}\subseteq F_a$. If two rows $(a,b),(a,c')$ are adjacent then
$$
 N_H(b)\cap N_H(c')\subseteq Z_a . \tag{5}
$$
Otherwise a point there and a neighbor in $N_H(a)$ would complete a four-clique with the two rows. The possible pairs of second labels $b,c'\in W$ with $c(b,c')\le(1/2+\eta)L$ number at most $Cph^2$. For the remaining pairs satisfying (5), double counting bounds their number by
$$
 \frac{\sum_{w\in Z_a}|N_H(w)\cap W|^2}{(1/2+\eta)L}
 \le \frac{Cph\,t^2}{(1/2+\eta)L}=O(ph^2).
$$
Thus, for each fixed $a\in W$, two independent rows have probability at most $O(p/h^2)$ of both having first coordinate $a$, second coordinates in $W$, and passing (5). The count is an upper bound before choosing any outside edges. Each such pair is used at most $t$ times over $v$. Therefore the expected upper bound on $\sum_{v,a}e(C_{v,a})$ is $O(tN^2p/h)=O(hrtU)$.

**Missed edges.** Every completion at the ceiling satisfies, in mean absolute error on ordered outside edges $yz$,
$$
 |N_H(a_y)\cap S_z|=L+o(L),\qquad
 |(N_H(a_z)\cap N_H(b_z))\cap S_y|=o(L). \tag{6}
$$
Indeed almost every row has label neighborhoods of size $\sim t$ and their overlap has size $o(t)$, by the degree bound and first moment. Apply the independent-set contact estimate in the triangle-free link of the row, using those independent sets. For an exceptional row the sum over its neighbors of the contact counts with any one of these sets is at most $t^2$ by the edge codegree bound. Thus $o(N)$ exceptional rows cost $o(N^2qL)$. This is the edge part of [the contact argument](shared-root-tests.md#what-changes-on-edges-outside-the-link). It only needs typical links of the outside rows. The original root need not itself be typical.

If $a_z,b_z\notin F_{a_y}$ then
$$
 |N_H(a_y)\cap S_z|+|(N_H(a_z)\cap N_H(b_z))\cap S_y|
 \ge c(a_y,a_z)+c(a_y,b_z)>(1+2\eta)L.
$$
By (6) this occurs on $o(N^2q)$ ordered outside edges. The number of $v$ witnessing such an edge in our missed-edge sum is at most $c(a_y,a_z)\le |N_H(a_y)\cap S_z|$. The mean absolute error in (6) therefore gives
$$
 \sum_{v,a} e^\to(C_{v,a},B_v\setminus T_{v,a})
 =o(N^2qL)=o(htU).
$$

**Combining the bounds.** If success has probability at least $\xi>0$, take the constants in the two Markov bounds for target and internal costs large enough to lose less than $\xi/2$ of the original probability in total. Choose successful assignments meeting both bounds and the high-probability size estimates. All counts bounding the two costs were independent of how outside edges were selected. On each of these successful graphs, by averaging, a positive fraction of $v$ have both costs bounded by fixed multiples of $U/r$ and $rtU$ respectively. Almost every $v$ also satisfies the size estimates and has missed-edge sum $o(tU)$. Choose a sequence of such $v$. This violates (4), proving (1).

## An obstruction without labels

Take any $K_4$-free parent at the half ceiling with $\alpha<t$, one root with link $H$ of order $\sim U$, and outside set $Y$ of order $N$. Keep $S_y=N(y)\cap H$ with no prescription. Assume almost all $v\in H$ have degree $\sim U$ in the parent, automatic at a typical root. Partition a positive fraction of $Y$ into disjoint groups $C_i$ of sizes between $c/q$ and $C/q$ for fixed positive constants $c,C$. Assign each a single independent $I_i\subseteq H$ of size at least $ct$, contained in $S_y$ for **every** $y\in C_i$. For fixed $\delta>0$ set
$$
 T_i=\{z\in Y:|I_i\cap S_z|\le (1+\delta)q|I_i|\}.
$$
The following two bounds are incompatible:
$$
 \boxed{\qquad
 \sum_i |T_i|=O(U p N),\qquad
 \sum_i e(C_i)=O(N/p).\qquad} \tag{7}
$$
Thus even without a model for the rest of each support, a typical group must incur a cost in possible partners or in actual edges within the group. More precisely, for every fixed multiplier only a vanishing proportion of the rows can belong to groups meeting **both** single-group bounds $|T_i|\le C' pN$ and $2e(C_i)\le C'|C_i|/p$. Otherwise restrict to those groups and use (7).

For each $v\in H$ take the classes with $v\in I_i$ and use $J_v$ as above, with $B_0=Y\cap N_G(v)$, targets $T_i\cap B_0$ and $r=p/L$. The total class size over $v$ is $\sum_i |C_i||I_i|=\Omega(tN)=\Omega(hU)$ and at any one $v$ is $O(U)$ by the degree ceiling. Thus a positive fraction of $v$ have class size $\Omega(U)$ in total. For the internal costs and the target sizes, (7) would give
$$
 \sum_i |I_i|e(C_i)=O(tN/p)=O(hrtU),\qquad
 \sum_i\sum_{z\in T_i}|I_i\cap S_z|
 =O(LUpN)=O(hU/r).
$$
The factor in the first equality uses $p^2=L/t$ and $N\sim U/(2p^2)$. On the other hand the total missed-edge count over all $v$ is
$$
 \sum_i\sum_{y\in C_i}
 \sum_{z\in N(y)\cap (Y\setminus T_i)} |I_i\cap S_z|
 =o(htU).
$$
Indeed as in (6) the total absolute error from $q|I_i|$ on ordered edges out of the groups is $o(N^2q L)$ by the contact theorem in the links of $y$. Each displayed summand is at most $(1+\delta)/\delta$ times its error. The groups and the sets may be chosen using the full parent because the contact theorem is uniform over independent sets. Choosing $v$ by averaging as before gives a contradiction to (4).

At five apply the entire four-clique obstruction within almost every vertex link of a hypothetical graph reaching $1/6$. A positive fraction of links with the forbidden pattern, with fixed constants, excludes such a sequence. This does not supply the pattern in arbitrary graphs.

## Checks and remaining cases

The finite diagnostic tests (5), the count of high-overlap pairs through $Z_a$, the target and overlap counts, and the sampling identity with a fixed number of groups. In that identity the probabilities of keeping a within-group edge and a between-group edge are respectively $k/m$ and $k(k-1)/(m(m-1))$ for $k$ of $m$ classes. VM broker job `anchor_groups_1215` exited 0 on 29 graphs with 507 repeated-label edges, 248 label tests and 247 sampling checks. These are checks of local identities, not a verification of the asymptotic argument.

For independent assignments, contact concentration in $H$ only gives $|F_a|/h=o(1)$ in probability. This is consistent with (1), for example at the numerical scale $p\log t$. For arbitrary supports the unproved step is to supply repeated independent pieces and control both quantities in (7). The argument leaves the leading coefficients at four and five unchanged.
