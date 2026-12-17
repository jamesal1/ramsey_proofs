# 6. Structural results and limits

[Contents](README.md) · [Technical archive](notes/README.md)

These results test what would happen near equality or within a particular construction. Their quantifiers matter. A counterexample to a proposed construction can leave the numerical Ramsey question entirely open.

## Triangle density at four

Assume $G$ is $K_4$-free with $\alpha(G)<t$ and $n\sim ct^3/L^2$, $L=\log t$, $c>0$. Let $q=L/t$, $D$ be mean degree, $A$ adjacency, $a=D/(nq)$, $\rho=\operatorname{tr}(A^3)/D^3$ and $v_d=\operatorname{Var}(d_x)/D^2$ for a uniform vertex. The [two triangle estimates](notes/lemmas/four-triangle-density-gap.md) are
$$
 2-o(1)\le a\le1/c+o(1),\qquad
 1+v_d\le a\rho+o(1),\qquad ca^2\rho\le1+o(1).
$$
The parent independence bound supplies the lower degree estimate. Every vertex link is triangle-free with independence number below $t$, so its order gives the upper degree estimate. In each large link the triangle-free independence bound also forces its mean degree to be at least $(1-o(1))q$ times its order. Sum over links and use the degree second moment. In the other direction each edge has an independent common neighborhood of size below $t$, so $\operatorname{tr}(A^3)\le nDt$.

Consequently $4c\rho\le1+o(1)$. At $c=1/2$ one needs $a\to2$, $\rho\to1/2$, $v_d\to0$ and almost every edge lying in $(1+o(1))t$ triangles. A uniform proof of $\rho\ge1/2+\epsilon$ in that regime would break the coefficient. The current tests leave equality possible.

For the usual random sample of the hexagon host in [Shangguan's preprint](https://arxiv.org/abs/2612.25127), the [construction calculation](notes/lemmas/constructions-to-factorial-gap.md) instead gives the upper coefficient $1/4$ for that sampling scheme. There $\rho\to1$ with high probability. This is a ceiling on what that particular lower construction can attain. A hybrid with independent words can reproduce local statistics at the general ceiling while admitting large independent sets. This illustrates the missing global condition.

## Equality in higher rows

At the fixed-row scale $s_m=t^{m+1}/(m!L^m)$ a near-equality graph must nearly saturate its degree bound. Follow neighborhoods of a typical ordered clique. The [contact estimates](notes/lemmas/uniform-links.md) and [simultaneous moments](notes/lemmas/simultaneous-factorial-links.md) constrain the successive links, ending in a near-extremal triangle-free graph. One consequence is a restriction on near copies. In any linear-sized set only $o(n)$ disjoint pairs can share more than half their expected degree in that set by a fixed margin, under the stability hypotheses of the [overlap proof](notes/lemmas/constructions-to-factorial-gap.md).

The [multiscale test](notes/lemmas/global-multiscale-incompatibility.md) centers neighborhood indicators and takes their Gram matrix. Typical edges have negative entries by the next two row bounds. The sum of cubes of all entries is nonnegative because it is the squared norm of a sum of tensor cubes. Thus nonedges must carry compensating mass. If their normalized mean square is $o(q)$ in the parent, large codegrees must account for this cubic. Count actual cliques in the common neighborhoods of the same pairs, using independence there. This transfers a second moment of order at least $q$ to a positive fraction of first links. Two or more levels down through row two the average in units of $q$ must diverge. This dichotomy still allows concentration on rare large codegrees.

## Random restrictions and inverse structure

Take a triangle-free sequence with independence number $t$, order $t^{2+o(1)}$ and the full interior independent-set count profile **as specified in the [inverse theorem](notes/lemmas/inverse-near-tight-independence.md)**. Retain vertices independently with probability $t^{-\beta}$, $0<\beta<1$. For the sample $W$,
$$
 \alpha(G[W])/t\xrightarrow{\Pr}\min(1,2(1-\beta)).
$$
The first moment gives the upper cutoff. Mark the common portion of competing completions and take a moment of order just above one. Planting an independent set in a slightly sparser sample then costs little entropy at the level of the observed sample. Concentration transfers the count back to the original law.

At rate $t^{-1+x/2}$, $0<x<1$, a pair of near-optima with interior overlap fraction $\theta$ occurring with probability $\exp(-o(t\log t))$ forces a two-part decomposition on $t^{2-o(1)}$ vertices. The parts have independence numbers asymptotic to $\theta t$ and $(1-\theta)t$ and cross density $o(L/t)$. The converse constructs such overlap at every interior threshold. Excluding this alternative at the actual row-three ceiling additionally uses [biased deletion](notes/lemmas/biased-deletion.md). Many nearly disjoint solutions remain possible.

## Information and overlap

For finite row labels $X,Y$, positive features $h_x,g_y$ on a column space of law $\xi$, write $D_{xy}=\int h_x g_y\,d\xi$ and $\bar D=\int(\mathbb E h_X)(\mathbb E g_Y)\,d\xi$. Draw $J$ with conditional density $h_Xg_Y/D_{XY}$. Then
$$
 \mathbb E\log D_{XY}-\log\bar D\le I(X;Y)-I(X;Y\mid J).
$$
To prove this, compare to a law drawing the column with density $(\mathbb E h_X)(\mathbb E g_Y)/\bar D$ and then drawing endpoints independently with their respective feature biases. The feature factors cancel in the likelihood ratio. Expanding the same relative entropy by conditioning on $J$ leaves the conditional mutual information plus nonnegative marginal divergences.

The [two-table theorem](notes/lemmas/square-root-information.md) iterates this observation. For features in $[0,M]$ with row means bounded by $C$, require every row tilt bounded by $e^{10H}$ to have mean at most $C$ except on column mass $e^{-H/2}$. For $C\ge2$, $\log M\le H/100$ and $(1+R)\log(2M)\le c_C H$, each table gets its own predictor. For any coupling of columns and any labeled row pairing dominated by $e^R$ times the product law with submarginals bounded by the original laws, the mean positive part of the centered residual inner product is
$$
 O_C\!\left(\sqrt{(1+R)\log(2M)/H}\right).
$$
The positive part is taken after the column average. The [random sign example](notes/lemmas/feature-lower-bound.md) gives the matching power at $C=M=2$. Exploiting adjacency structure requires more than this general statement. The [crossed projection example](notes/lemmas/cross-transcript.md) distinguishes public observations relying on both private addresses from the fixed-column experiment used in [Chapter 3](deletion.md).

## Which constructions are excluded?

* **Ordered projective graphs.** Let $r=t/k$, $b=r/\log r$, $Y=\min(\log k,\log\log r)$ with $k,r\to\infty$. For any fixed $0<\delta<1$ and $q\le b^{2-\delta}$, the [nested subspace obstruction](notes/lemmas/growing-flag-obstruction.md) bounds the avoiding order by $t(C_\delta b/Y)^{k-2}$ for either rule, even after deletions. Restrict forms to earlier subspaces and group identical restrictions in successive intervals. Choosing groups backwards gives a large independent set even for distinct original labels. The iid version covers every field size with high probability. The [overlay and edit tests](notes/targets/growing-flags.md) address more general changes under their individual hypotheses.
* **Fixed five.** The [sparse remainder test](notes/lemmas/five-sparse-remainders.md) permits a pool of $M\exp(O(\sqrt{\log q}))$ possible fingerprint vertices for a remainder of size comparable to $M$, using a second greedy scan. There are substantial host obstructions. For distance-six edges of the Ree–Tits octagon on $N\gg q^{19/2}$ vertices with ratio tending to infinity, eliminating transverse five-cliques leaves far too many independent sets of order $a q\log q$ for the [proposed sampling estimate](notes/lemmas/five-coordinated-cuts.md). The [polar-space and norm-graph results](notes/lemmas/five-alternative-geometries.md) cover further choices, including adaptive edge deletions on typical polar-space samples. No positive constant times $t^4/L^3$ is obtained here.
* **Sparse upper bounds.** A first failure of a diverging divisor in $k^{6/5+\epsilon}\le t\le k^{3/2}$ must pass the [spectral mass tests](notes/targets/spectral-mass-round2.md) and [factorization-norm bounds](notes/lemmas/cross-factorization.md). These force complexity even in operator-norm approximations of the remaining adjacency kernel. The estimates leave feasible residual laws. The [ordered-list comparison](notes/lemmas/cross-projective.md) also shows that very small centered residuals can coexist with an independence number too large by a factor of order at least $\log\log t$.

The remaining questions concern different steps. A fixed-row coefficient improvement needs a global use of independence. A larger range for the growing divisor needs a better bound on concentration or cycle growth. Closing the two-sided log gap needs a construction outside the excluded families, or a stronger upper bound.
