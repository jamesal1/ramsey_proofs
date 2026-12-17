# Initial codegree slack and selection bias

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

15 December 2026 · Problem · Lean · Rational tests

**Result.** In a single ordinary move the initial codegree slack absorbs the pair covariance, leaving a sharp error of normalized order $q^3$ plus a degree-deficit term. Arbitrary threshold trims can raise the combined cost to order $q$ even with strict initial slack. The counterexample has low final density. In the Ramsey process the final edge deficit absorbs the order and vertex errors, leaving a test on the nearly saturated initial edges. The [draft cutoff](centered-hits.md) stays at $4/9$.

## One ordinary move

Use [the retained-set notation](trim-block.md). In a graph $S$ of order $n$ let $M,T,K$ count ordered edges, triangles and four-cliques. Assume $0<q\le1/7$, $d_i+1\le qn$, and $c_{ij}\le q^2n$ on every edge. Write
$$
 a=1-q,\quad g_i=qn-d_i,\quad G=qn^2-M,\quad
 \sigma=q^2nM-T=\sum_{ij\in E^\to(S)}(q^2n-c_{ij}).
$$
Select a uniform center, remove its closed neighborhood and independently flag each survivor $i$ with probability $(q-x_i)/(1-x_i)$ where $x_i=(1+d_i)/n$. Denote the surviving set by $U$ and any further restriction by $B\subseteq U$. The combined quantity, including a factor $a$, is
$$
 J(B)=aI_S(B)+qL_S(B)-L_{S\setminus U}(B)
     =aI_S(B)+L_U(B)-aL_S(B).
$$
This is exactly $a n$ times the initial codegree term plus the ordinary fluctuation in (4) of the retained-set proof, before its final normalization. In particular the contribution to the bound on $y^2P_3$ is $J(B)/(a^2q^3 |B| n^2)$ for one step with $y=|B|/(an)$.

The pre-trim estimate is
$$
 \boxed{\displaystyle
 \mathbf E J(U)\le-\tfrac12\sigma+
 O(q^6 n^3+q^4 n^2+q^4 n G).} \tag{1}
$$
Dividing by $q^3 n^3$ gives an error $O(q^3+q/n+q^2 F_2)$, where $F_2=G/(qn^2)$. The estimate is for the numerator. A random inverse order cannot simply be inserted into the expectation. The same proof with a relaxed cap $c_{ij}\le (1+\xi)q^2n$, $0\le\xi\le1$, replaces $-\sigma/2$ by $-\frac12\sum(q^2n-c_{ij})_+ + O(\xi q^2 nM)$.

**Proof.** Put $b=|U|$, $\ell=an$, $h=b-\ell$, $G_U=\sum_{i\in U}g_i$. The exact identity is
$$
 J(U)=T(U)+q^3 b^3+q^3\ell b^2
        -q^2(2b+\ell)M(U)-2a q^2 bG_U .
$$
Replace $b$ by $\ell$ on the right. The difference is
$$
 [5q^3\ell^2-2q^2M(U)-2a q^2G_U]h+4q^3\ell h^2+q^3 h^3.
$$
Its expectation is $O(q^4 n G)$. Indeed $\mathbf E h=0$ and $h$ is the center's unused degree allowance $qn-1-d_i$ minus the number of effective flags. Both have mean at most $G/n$, and the allowance is at most $qn$. Conditional on a center the flag count is a sum of independent indicators of total mean at most $G/(an)\le qn/a$. Thus $\mathbf E|h|\le2G/n$, $\mathbf E h^2=O(qG)$ using $qn\ge1$, and $\mathbf E[(n-b)|h|]=O(qG)$. In the linear term subtract the constants $M,G$ and use $M-M(U)\le2qn(n-b)$ and $G-G_U\le qn(n-b)$. For the cubic term use $|h|\le n$.

Let $D_i$ be the ordinary removal indicator, $C_{ij}=\mathbf E[(D_i-q)(D_j-q)]$, and $\kappa_{ijk}=\mathbf E[(D_i-q)(D_j-q)(D_k-q)]$. Expanding pair and triangle survival and using $\mathbf E G_U=aG$ gives
$$
 \mathbf E J(U)=
 \sum_{ij\in E^\to(S)}(a^3+3a C_{ij})(c_{ij}-q^2n)
 -\sum_{ijk\in K_3^\to(S)}\kappa_{ijk}+ O(q^4 n G). \tag{2}
$$
Here the three pair positions in a triangle contribute equally after summing. In particular **the entire pair correction has the initial slack as a factor**. Since $C_{ij}\ge-q^2$, its coefficient is at least $1/2$. For the relaxed cap the coefficient is also bounded above by a constant. For the triple term use
$$
 -\kappa_{ijk}\le q(\mathbf E D_iD_j+\mathbf E D_jD_k+\mathbf E D_kD_i)-2q^3 .
$$
On an edge $\mathbf E D_iD_j\le q^2+(c_{ij}+2)/n$ by the ordinary flag covariance formula. Thus this term costs $O((q^3+q/n)T)$ and $T\le 2q^3n^3$, proving (1).

## Exact regular case and sharpness

For a $d$-regular graph take $q=(d+1)/n$, so flags vanish and $b=an$. Put $V=\sum_{ij\in E^\to(S)}(c_{ij}-q^2n)^2$. The exact formula is
$$
 \mathbf E J(U)=q^5 n M-K/n+3V/n-3q^2(1-2q)M
 -(1-3q+3q^2+3q^3+3/n)\sigma . \tag{3}
$$
To check this use $\mathbf E M(U)=a^2M+(2M-\sigma)/n$ and
$$
 \mathbf E T(U)=(1-3q)T+(3\sum_{ij\in E^\to(S)}c_{ij}^2+3T-K)/n.
$$
The pair intersections on a triangle have size $c_{ij}+2$. The triple intersection consists of its three vertices and the vertices extending it to a four-clique. Substitution proves (3). Under the sharp cap, $V\le q^2 n\sigma$.

The $q^6 n^3$ error in (1) is necessary even for sparse regular graphs with strict edge slack. For large $s$ divisible by three put $m=4s^2/3$. Choose $s$ shifts $D$ in $\mathbb Z_m$ having no nonconstant three-term progression. For example take $s$ numbers with ternary digits zero or one in $\lceil\log_2 s\rceil$ positions. Twice the largest is below $m$ eventually. There are no carries in the progression equation. On three copies of $\mathbb Z_m$ take the triangles
$$
 (x,x+d,x+2d),\qquad x\in\mathbb Z_m,\quad d\in D .
$$
Every edge lies in exactly one triangle. Indeed the two consecutive differences and the shift on the long edge would otherwise give a nonconstant progression. Doubling is injective on the chosen range. The graph is $2s$-regular on $4s^2$ vertices.

Replace each vertex by $r=s^4$ independent twins, joining twin classes completely along edges. Now $n=4s^2 r$, $d=2sr$, $c_{ij}=r<q^2 n$, $K=0$. The slack per edge is $(2d+1)/n=O(1/s)$. In (3) $q^5 n M\sim q^6 n^3$, and all correction terms are $o(q^6 n^3)$. Thus $\mathbf E J(U)\sim q^6 n^3$. The independence number is large, so this tests the one-move lemma alone.

## Why the same inequality fails after trimming

Take $m$ disjoint copies of $K_{d,d}$ and one disjoint triangle, $d=m^3$, $n=2md+3$, $q=(d+1)/n$. Every edge has codegree at most one, far below $q^2n$. Apply threshold trims in a fixed order, prioritizing one designated side of each complete bipartite component. A full component can always have that entire side removed after the random step since $d+1>q|U|$. The surviving isolated vertices and triangle vertices are below threshold for large $m$.

For a direct check set $h_i=d_U(i)-ad_i$, $h=|U|-an$. Expanding the joint score gives
$$
 J(B)=\sum_{ij\in E^\to(B)}(c_U(i,j)-a q^2n)
       -2q^2 b\sum_{i\in B}h_i+q^3b^2 h,\qquad b=|B|. \tag{4}
$$
With probability $1-3/n$ the center is in a bipartite component. There are no flags on the bipartite vertices. If $j$ triangle vertices survive, $b=md-1+j$, $h=j-3$, and
$$
 \sum_{i\in B}h_i=-(d-1)ad+(m-1)dqd+j(j-1-2a)
 =-(1/2+o(1))d^2 .
$$
The edge term involves at most six ordered edges. With probability tending to one all three triangle vertices survive. If the center is in the triangle then $b=md$, $h=d-2$, $\sum h_i=bqd$ and the edge term vanishes. Substitution in (4) yields
$$
 \mathbf E\frac{J(B)}{a^2q^3 b n^2}=(1+o(1))q .
$$
The weak starting degree inequality can be made strict by increasing $q$ sufficiently little for each finite graph. All endpoints of positive probability at the boundary have a strict margin at the actual trim decisions. Outcomes enabled by the new flags have probability tending to zero for fixed $m$ as the perturbation vanishes. Use value zero on empty endpoints.

The example has a nearly empty final graph in relative edge density. In particular it does not disprove a combined bound using the final deficit. This suggests keeping that term throughout.

## Keeping the terminal edge deficit

For an arbitrary checkpoint $k$ use the notation $Z_0,Z_i,Z_{ij}$ from [the interleaved calculation](trim-block.md#a-sufficient-second-moment-estimate). These are the accumulated ordinary fluctuations of the order, the neighborhood of $i$ and the common neighborhood of $i,j$, each divided stepwise by the next reference order. Put
$$
 z_i=Z_i/q,\quad
 R_{ij}=Z_{ij}/q^2-z_i-z_j+Z_0,\quad
 s_{ij}=1-c_{S_0}(i,j)/(q^2 n_0).
$$
Thus $R_{ij}$ is the fluctuation with weight $(A_{iv}/q-1)(A_{jv}/q-1)$ on a removed vertex $v$, where $A$ here denotes the adjacency matrix. Write $b=|B|$, $y=b/n_k$, $F=1-M(B)/(qb^2)$, $f_i=qb-d_B(i)$ and $g_i=qn_0-d_{S_0}(i)$. Put $X_3=T(B)/(q^3 b^3)$. Define the signed trim term
$$
 H_B=\sum_{j<k}\sum_{v\in H_j}\frac{C_v(B)}{q^3 b^2 n_{j+1}}
$$
including any initial trims with denominator $n_0$. All expressions below are evaluated at nonempty live endpoints. The exact equation is
$$
 \begin{split}
 y(X_3-1)+(1+2y)F={}&
 \frac{1}{qb^2}\sum_{ij\in E^\to(B)}(R_{ij}-s_{ij})
 +\frac{2}{qn_0 b}\sum_{i\in B} g_i+H_B\\
 &+\frac{1}{qb^2}\sum_{i\in B} f_i(Z_0-2z_i).
 \end{split} \tag{5}
$$
Indeed sum (4) of the retained-set proof, divide by $q^3b^2$, and expand the edge sum in $R$. The coefficient of $z_i$ changes from $-2/b$ to $-2d_B(i)/(qb^2)$, and the coefficient of $Z_0$ changes from one to $1-F$. The last term restores the difference. **The very $F$ on the left pays the last term** up to
$$
 E_B=\frac{1}{qb^2}\sum_{i\in B} f_i(Z_0-2z_i-1)_+.
$$
This uses the final degree cap and works with arbitrary adaptive choices of $B$. In particular the large positive bias in the preceding example comes from a term that need not be estimated separately by absolute value.

### Which edges can still contribute

Here assume the [centered-hit process hypotheses](centered-hits.md#the-modified-process), including the upper and lower density bounds at every pre-move graph, and let $A=Hp$, $L=\log t$. The following consequence of the fixed-mark estimates makes the remaining scale explicit. For a sufficiently large fixed log power set
$$
 \zeta=L^{C_d}\sqrt{A^3+q}.
$$
For any fixed checkpoint, apart from expected exceptional mass $O(t^{-3})$ in the **normalized sums**, we have $|Z_0|,|z_i|,|Z_{ij}|/q^2\le\zeta$ on the vertices and edges being summed. This is a weighted tail estimate. There is no simultaneous assertion over the exponentially many initial edges.

Here are details of the upgrade from the second moment. Use the single-vertex and two-endpoint conditioned laws of the [earlier proof](trim-block.md#a-sufficient-second-moment-estimate), and its accounting for edges that ever have exceptional codegree. Before killing, an increment in any of the three scaled sums is bounded by $C q\epsilon_j$ except with probability $O(t^{-M})$, with $\epsilon_j=L^6(A+u_j^{-1/2})$. For the lower degree test into a current mark, take $\lceil Nt^{-M}\rceil$ exceptional centers, delete them from the mark and sample the same number of remaining mark vertices. The mark size is at least $Nt^{-M/3}$ or the increment is trivially negligible. The exceptional fraction among centers is therefore $O(t^{-M})$. Conditional flag variance is bounded by the mark size, with negligible tail by the clock cutoff. The conditioned survival probability is at least $1-2q$, and removing outcomes where either endpoint dies shifts the increment mean by $O(q^2\epsilon_j+t^{2-M})$. This uses the crude bound $O(t^2)$ on every scaled increment.

Truncate outside the indicated bounds and subtract conditional means. Stop at killing or just before a bad pre-move edge state. The sum of squared bounds is
$$
 O\left(\sum q^2\epsilon_j^2\right)=O(L^{13}(A^3+q))
$$
by clock integration. The sum of mean shifts is bounded by Cauchy using $\sum q^2=O(A)$, plus $O(t^{3-M})$. The bounded martingale tail inequality gives probability $O(t^{-M/2})$ at threshold $\zeta$ for large enough $C_d$, including the discarded moves. Transfer back to each surviving edge with likelihood factor at most $(1-q)^{2k}\exp(O(tq^2))$, and to each vertex with factor $(1-q)^k$. As in the earlier proof the expected count of surviving edges ever exceptional is $O(n_k^2t^{1-4M})$. Since $b\ge n_k/\sqrt H$, $q\ge1/t$, $y\le7$ and the scaled sums are $O(t^3)$ even on exceptions, all omitted contributions to the following inequality cost $O(t^{-3})$.

In particular $\zeta=o(1)$, so $E_B$ is negligible in expectation. Define the fraction measured relative to the reference edge count in $B$ by
$$
 \rho_B=\frac{1}{qb^2}\#\{ij\in E^\to(B):s_{ij}<4\zeta\}.
$$
For sharp initial codegree caps, (5) now gives
$$
 \boxed{\displaystyle
 \mathbf E[y^2 P_3(B)]\le
 4\zeta\,\mathbf E[y\rho_B]+
 \frac{2}{qn_0^2}\sum_{i\in S_0}(g_i)_+
 +\mathbf E[y(H_B)_+]+O(t^{-3}).} \tag{6}
$$
Use that each fixed vertex survives with probability at most $n_k/n_0$. For an initial excess cap $\xi$ add $\xi\,\mathbf E y$. The edge part also admits the stronger bound using the actual $(4\zeta-s_{ij})_+$ in place of the indicator estimate. This is uniform for each fixed checkpoint. No restart with merely a bound on total clique counts is assumed to satisfy a sharp edge cap.

Equation (6) improves the direct absolute second-moment estimate by retaining $y$ and restricting attention to surviving edges within $4\zeta$ of the initial cap. It does not suffice for a new exponent. At $y\asymp A$ with $1/H\ll A^4$ the new worst-case edge charge is $A^{5/2}$ up to logs, while the target is smaller than $A^3$. Using only this tail bound would need $\rho_B$ below the $\sqrt A$ scale by a power, or a signed gain among those near-cap edges. In fact a nearly saturated initial graph can have most edges near the cap, so a small $\rho_B$ cannot be inferred from high initial triangle count. The trim charge also still needs improvement over $H_B\lesssim A^2 W$ in the bulk. The most useful next test is to bound the signed sum of the centered pair fluctuations on that near-cap family **together with** the restricted-link costs, retaining the $2yF$ left in (5).

## Checks

Lean verifies the joint decomposition, the ordinary graph identity, the order expansion, the scalar pair payment and moment conversions, and the terminal centering and deficit payment. The stochastic estimates, the constructions and the Ramsey application are outside those kernel checks. The rational diagnostic checked the regular formula and the centered pair decomposition at every center on 12 graph inputs. Broker job `slackbias1215b` passed. For parameters $6,12,24,48,96$ the regular ratio to $q^6n^3$ increased from $0.8052$ to $0.9991$, and the post-trim ratio to $q$ decreased from $1.1628$ to $1.0105$. These last checks evaluate symbolic family counts with rational arithmetic.
