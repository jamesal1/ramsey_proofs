# Triangle excess on a retained set

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


15 December 2026 · Problem · [Lean](../../../off-diagonal/Discard/TrimBlock.lean) · Exact test

The aim is to improve the [centered-hit draft](centered-hits.md) beyond $4/9$. The block estimate below removes the inverse surviving fraction from **arbitrary consecutive trims** under a bound on the initial edge codegrees. For interleaved selections the same argument leaves a signed term depending on the final set. The finite graph identities and block bound are in Lean. The stochastic estimates and weighted example are on paper. No new Ramsey exponent follows yet.

## A whole block of trims

Use ordered counts $M=2e$, $T=6\,\#K_3$. Fix $B\subseteq S$, $b=|B|>0$, $n=|S|$, $y=b/n$, rate $q>0$, and write $D(W)=q|W|^2-M(W)$. Write $d_W(i)$ and $c_W(i,j)$ for degrees and codegrees in $W$, allowing roots outside $W$. Set
$$
 I_S(B)=\sum_{ij\in E^\to(B)}(c_S(i,j)-q^2 n),\qquad
 C_v(B)=q d_B(v)^2-M(N(v)\cap B)-q(d_B(v)-qb)^2.
$$
For any retained set the exact identity is
$$
 T(B)-q^3 b^3=I_S(B)+2q^2 b\sum_{i\in B}(qn-d_S(i))
 +\sum_{v\in S\setminus B} C_v(B)-q^2(n+2b)D(B). \tag{1}
$$
Indeed the sum of ambient codegrees on retained edges counts triangles in $B$ and the ordered edges in $N(v)\cap B$ for each omitted vertex $v$. The cross-degree sum is $\sum_{v\notin B,\ v\in S}d_B(v)=\sum_{i\in B} d_S(i)-M(B)$. Expanding gives (1). The square in $C_v$ is useful even if the removed vertex sees an atypical fraction of $B$.

Suppose $d_S(i)\le qn$, $D(S)\le D(B)+r$, and for every omitted vertex
$$
 M(N(v)\cap B)\ge q(1-\eta)d_B(v)^2-e,\qquad 0\le\eta\le1/2 .
$$
Then $C_v\le2\eta q^3b^2+e$, by $d^2\le 2(d-qb)^2+2(qb)^2$. The sum of the initial degree deficits on $B$ is at most $D(S)$. This cancels the term $2q^2 bD(B)$ in (1), giving the Lean theorem **block_bound**,
$$
 T(B)-q^3 b^3+q^2 n D(B)
 \le I_S(B)+2q^2 b r+(n-b)(2\eta q^3 b^2+e). \tag{2}
$$
At threshold $d\ge qN-1$ each trim loses at most two in $D$, so $r=2(n-b)$ suffices. A degree-capped start and a long block of trims need not occur together. If the start has vertices over the cap, increase $r$ by $\sum_{i\in S}(d_S(i)-qn)_+$, using the same proof. For a tiny intersection below a density theorem's minimum size $b_*$ use $e=qb_*^2$.

Assume $D(B)\ge0$, $r,e\ge0$ and $c_S(i,j)\le (1+\xi)q^2 n$ on retained edges, $\xi\ge0$. Put $P_3(B)=(T(B)/(q^3 b^3)-1)_+$. Since $M(B)\le qb^2$, division by $q^3 b n^2$ yields
$$
 \boxed{y^2P_3(B)\le y\xi+2y(1-y)\eta+
                 2r/(qn^2)+(1-y)e/(q^3 b n).} \tag{3}
$$
Only the **average** initial codegree surplus on the ultimately retained edges matters. In particular, the block bound can improve substantially on bounding the positive part of the total triangle surplus and then dividing by $y$. It needs more input than that total alone.

## Interleaving random moves and trims

Fix a checkpoint on a live path and take $B$ to be its final vertex set. For earlier sets use
$$
 L_S(B)=-\sum_{v\in S} C_v(B)
 = I_S(B)+2q^2 b\sum_{i\in B}(qn-d_S(i))-q^2nD(B).
$$
Here $n=|S|$ in this formula. In particular $L_B(B)=T(B)-q^3b^3+2q^2bD(B)$. In a step with reference order $n_j$ let $R_j$ denote ordinary deletions by selection and flags, $H_j$ the subsequent trims and forced exceptions, $S_{j+1}=S_j\setminus(R_j\cup H_j)$ and $n_{j+1}=(1-q)n_j$. Lean's **ledger_step** gives
$$
 \frac{L_{S_{j+1}}(B)}{n_{j+1}}-\frac{L_{S_j}(B)}{n_j}
 =\frac{q L_{S_j}(B)-L_{R_j}(B)}{n_{j+1}}
 +\frac{\sum_{v\in H_j}C_v(B)}{n_{j+1}}. \tag{4}
$$
Initial trims get the same last term with denominator $n_0$. All identities hold pathwise. Apply the density test in the **final graph** to each $N(v)\cap B$. Even a vertex removed at the first step can use that test. The error from all extra deletions after division by $q^3 b^2$ is at most
$$
 (2\eta+e/(q^3b^2))\,W,\qquad W=\sum_j |H_j|/n_{j+1}
$$
including the initial term. The expected value of $W$ is at most one by telescoping the surviving order ratio. The ordinary moves preserve that ratio in conditional mean.

For a checkpoint $k$ put $y=b/n_k$, $n_0=|S_0|$, and
$$
 Z(B)=\sum_{j<k}\frac{qL_{S_j}(B)-L_{R_j}(B)}{q^3 b^2 n_{j+1}}.
$$
With initial degree and codegree caps as in (3) and $D(B)\ge0$, (4) gives
$$
 y^2P_3(B)\le y\xi+
 \frac{2}{q n_0 n_k}\sum_{i\in B}(q n_0-d_{S_0}(i))
 + y(2\eta+e/(q^3b^2)) W + y\, Z(B)_+. \tag{5}
$$
The initial deficit term has expectation at most $2D(S_0)/(q n_0^2)$, since each fixed vertex reaches the checkpoint with probability at most $n_k/n_0$. The same proof permits positive parts on the initial degree deficits. Set every term to zero on dropped paths.

### Why the signed term cannot simply be averaged away

For a fixed test set the first term on the right of (4) has conditional mean zero, by linearity over deleted vertices. The final set is selected by those very moves. The rational check tested 20 graph and rate pairs with 5,000 ordinary outcomes, including 859 with nonempty survivors after actual trims and 125 ending with triangles. For each pair it checked (1), (4), and zero mean with a fixed test set. For the actual final set the mean of the **unnormalized** first term of (4) was positive in 19 pairs and zero in one. For the 8-cycle at $q=1/2$ it was exactly $162/3125$. This rules out the free mean-zero step. These graphs are small algebra tests, with no claim about the scale of the bias under Ramsey hypotheses.

### A sufficient second moment estimate

There is an alternative to conditioning on the final set. For each fixed set $U$ of original vertices form
$$
 Z_U=\sum_{j<k}\frac{q|U\cap S_j|-|U\cap R_j|}{n_{j+1}}.
$$
Write $Z_0$ for the whole vertex set, $Z_i$ for an initial open neighborhood and $Z_{ij}$ for an initial common neighborhood. Expand the definition of $C_v$ before summing over time. Then
$$
 Z(B)=\frac{\sum_{ij\in E^\to(B)}Z_{ij}}{q^3 b^2}
       -\frac{2\sum_{i\in B} Z_i}{qb}+Z_0 .
$$
Consequently, when $y\le7$,
$$
 y|Z(B)|\le
 \left(\frac{\sum_{ij\in E^\to(B)} Z_{ij}^2}{q^5 n_k^2}\right)^{1/2}
 +2\sqrt7\left(\frac{\sum_{i\in B}Z_i^2}{q^2 n_k}\right)^{1/2}+7|Z_0|. \tag{6}
$$
This uses only $M(B)\le qb^2$ and Cauchy. The two square sums are weighted by actual survival, so replacing them by unweighted sums over all initial edges and vertices could lose exponentially much.

One can at least handle the change of law for each square. For a fixed initial edge, condition each ordinary move on its endpoints surviving that move, retaining all subsequent extra deletion rules and killing the test at loss of either endpoint. At every live history the ordinary two-endpoint survival probability is at most $(1-q)^2+O(q^2)$ under the rank-two codegree cap if the codegree is $O(q^2 N)$. More generally from an ambient cap $O(q^2 n_j)$ and $N/n_j\ge1/\sqrt H$ the error is $O(q^2\sqrt H)$, which is too large in aggregate for some exponents. Instead use the [heavy-center estimate](centered-hits.md#the-modified-process) to exempt the few large-codegree edges **before** changing law. For the remaining edges the likelihood factor through step $k$ is at most $(1-q)^{2k}\exp(O(tq^2))$. For one vertex the factor is $(1-q)^k$ exactly before killing.

Here is the exceptional-edge bookkeeping. At the first bad pre-move state there are at most $N^2 t^{-4M}$ bad ordered pairs by testing the uniform law on each neighborhood of size at least $Nt^{-M}$, with smaller neighborhoods covered by their size. On the outer run, even after that step the rank-two cap need not give a useful product bound. Instead track the expected number of live edges that have **ever** been bad. Writing $B_j$ for this count before adding newly bad edges gives
$$
 \mathbf E B_{j+1}\le ((1-q)^2+Cq^2)\mathbf E B_j+O(n_j^2 t^{-4M}).
$$
Indeed charge every currently bad edge at full cost, then use ordinary pair survival on the rest. Dividing by $n_{j+1}^2$ and iterating gives $O(t^{1-4M})$ at the checkpoint. Since $|Z_U|\le O(t)$ on live histories, these edges cost negligibly in (6), including after the factor $q^{-5}$. This argument works at a restart too.

For completeness, the direct second moment bound under the centered-hit draft's hypotheses is as follows. Write $\epsilon_j=L^6(A+u_j^{-1/2})$. For any fixed marked set intersected with the live graph in $m\ge Nt^{-M/3}$ vertices, all but $O(Nt^{-M})$ centers have degree into that intersection within $O(qm\epsilon_j)$ of $qm$. The upper bound is (2) of the centered-hit proof. For the lower bound take a set of $\lceil Nt^{-M}\rceil$ low centers, remove them from the intersection and average the mixed density test over a uniformly chosen equally large subset of the remainder. The removed proportion is negligible compared with $q\epsilon_j$. The very same argument with the entire graph controls the flags. In particular their expected contribution is $O(qm\epsilon_j)$, and their conditional variance is at most $m$. The closed center contributes at most one extra vertex.

It follows that for an ordinary increment $X$ of $Z_U/l$, where $l=1,q,q^2$ respectively for the order, vertex and good edge tests,
$$
 \mathbf E X=0,\quad \mathbf E X^2=O(q^2\epsilon_j^2),\qquad
 \mathbf E[X^2\mid\text{endpoints survive}]=O(q^2\epsilon_j^2).
$$
Indeed $m\le O(l n_j)$ for these tests and below the minimum size the trivial increment is negligible. Moreover $|X|\le O(q\epsilon_j)$ except with probability $O(t^{-M})$ by conditional Chebyshev for the flags and the center bound. Removing outcomes where an endpoint dies, of probability at most $2q$, thus shifts the mean by $O(q^2\epsilon_j)$. In the conditioned law stop the sum just before any bad move or after killing, and subtract each conditional mean. Orthogonality of successive mean-zero increments and Cauchy on the means give a second moment at most
$$
 O\left((1+tq^2)\sum_{j<k}q^2\epsilon_j^2\right).
$$
The likelihood factors above cancel the reference order denominators in (6) after summing over $O(qn_0^2)$ initial edges and $n_0$ vertices. This assumes bounded initial normalized edge count, as supplied by the local upper test. Jensen now gives
$$
 \mathbf E[y |Z(B)|]\lesssim \sqrt{A^3+q}
$$
up to fixed log powers, by integration over the remaining clock. This does not reach the needed precision. In the regime $1/H\ll A^4$, the hierarchy needs the whole contribution to $\mathbf E[y^2P_3]$ below the scale $A^3$ to improve the limiting exponent. The available square estimate alone gives order $A^{3/2}$ up to logs. The trim term in (5) also needs an averaged improvement over using $\eta\lesssim A^2+1/u$ everywhere.

## A weighted example showing why the extra hypotheses matter

This example concerns the strength of the moment and local density tests alone. It is a symmetric weighted kernel on an atomless probability space. Trims are deletions of mass at the threshold. It does not assert a simple Ramsey graph, a bound on independence, or the growing-rank caps.

Choose $a=t^{-c}$ for fixed $c>0$, $D=\lfloor a^{-2}\rfloor$, and $q=t^{-\lambda}$ with fixed $\lambda>0$. A core of mass $y=a$ carries uniform labels in $\{-1,1\}^D$, splitting each label into a continuum of points. Outside core-core pairs use the constant $q$. On core pairs start with $qK(x,z)$ where
$$
 K(x,z)=\prod_{\ell=1}^D(1+a x_\ell z_\ell).
$$
For bounded edge weights truncate $K$ at $1/(2q)$ and divide by the truncated row mean, the same for every row by symmetry. For each fixed integer $p\ge1$ the row moment of $K^p$ is bounded by a constant depending only on $p$, by expanding the one-coordinate average and using $Da^2\le1$. Markov with arbitrarily high fixed powers shows the normalization and the error in every fixed finite moment are smaller than any fixed inverse power of $t$. This also holds for fixed clique integrals by Hölder and for densities on sets of mass at least $t^{-M}$ for each fixed $M$. The row means are now exactly one.

Every outside point has degree $q$ times the remaining mass throughout deletion of the outside. Its neighborhood weighting is uniform. At every stage the whole graph also has relative edge density one, so the outside can be deleted at the threshold with zero edge deficit and zero removed-root triangle excess. For three independent core labels the normalized triangle integral before truncation is
$$
 (1+a^3)^D=1+(1+o(1))a.
$$
Triangles with at most two core vertices have relative count one. For any fixed rank $j\ge3$ the core clique integral is $1+O_j(a)$, since in each coordinate only even-degree subgraphs contribute, and a nonempty such subgraph has at least three edges. Thus all initial fixed-rank surpluses are $O_j(y^3a)=O_j(a^4)$. At the end,
$$
 y^3P_3=(1+o(1))a^4,\qquad y^2P_3=(1+o(1))a^3 .
$$
This saturates the two-thirds interpolation. The weighted analogue of $I_S(B)$ is positive here. Its normalized size $I_S(B)/(q^3 b^2 n)$ is asymptotic to $ya=a^2$, by (1) since the other terms vanish. A much sharper ambient edge codegree cap would exclude this example.

The local density bounds can also be checked directly. On the cube $K$ has eigenvalue $a^{|J|}$ on the product of coordinates indexed by $J$. The nonconstant part is positive semidefinite. For a set of total mass $w\ge t^{-M}$ let $f$ on the cube be its conditional inclusion fraction on core labels multiplied by $y/w$. Then $\mathbf E f\le1$, $0\le f\le t^M$ and the excess over density $q$, relative to $q$, is
$$
 \sum_{J\ne\varnothing} a^{|J|}\widehat f(J)^2
$$
up to the negligible truncation error. With $p=\lceil\log t\rceil$, the level-$j$ sum of squared coefficients is at most $(2p-1)^j\|f\|_{2p/(2p-1)}^2$. To verify this, any degree-at-most-$j$ multilinear polynomial $g$ satisfies $\|g\|_{2p}\le(2p-1)^{j/2}\|g\|_2$. Split off the last sign as $g=u+x_Dv$, expand its even power and use $\binom{2p}{2i}\le\binom pi(2p-1)^i$ (compare successive ratios). The triangle inequality in $L^p$ gives $\|g\|_{2p}^2\le\|u\|_{2p}^2+(2p-1)\|v\|_{2p}^2$. Induct on the number of coordinates, then use Hölder with the level-$j$ projection of $f$. Since $\|f\|_{2p/(2p-1)}^2\le t^{M/p}$, summing the geometric series gives $O_M(a\log t)$. Hence even these one-sided local density bounds leave the example intact.

The remaining target is a **signed** estimate on the first term of (4) combined with the initial codegree slack and the deficits of the restricted links. The weighted example shows why a proof using only initial fixed-rank totals and local density control cannot remove the loss. A proof using the full Ramsey caps or the independent-set budget is still possible.
