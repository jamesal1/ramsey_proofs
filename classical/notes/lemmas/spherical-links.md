# Spherical graphs with factorial clique extensions and no sparse set at polynomial scales

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. Proof flow. The inverse statement suggested by [the label model](label-links.md) fails without additional Ramsey information. The construction and the estimates below have not been formalized or independently reviewed.

## Result

Let $m=\lfloor t^{1/5}\rfloor$, $L=\log t$, $p_i=(iL-(i+5)\log(iL))/t$, $P_0=t$, $P_i=P_{i-1}/p_i$. Fix any function $h(t)=o(m)$ with $h(t)\ge (\log t)^2$. For all sufficiently large $t$ there are $K_{m+2}$-free graphs on $N=P_m e^{-o(m)}$ vertices with the following properties.

1. Every $r$-clique, $0\le r\le m$, has at most $P_{m-r}$ common neighbors. For $r\le 3m/4$ the order of every such link is $P_{m-r}e^{-o(m)}$.
2. In every link of an $r$-clique with $r\le 3m/4$, put $i=m-r$ and write $n$ for the link order. Each vertex in the link has degree $(1+o(1))np_i$. For every $X,Y$ in the link of relative orders at least $e^{-h(t)}$, including $X=Y$, their ordered density is $(1+o(1))p_i$. In particular this holds simultaneously down to $nt^{-A}$ for each fixed $A>0$. The sets can be chosen after seeing the graph.
3. In these same links, if the relative orders are at least $e^{-0.01i},e^{-0.0001i}$, respectively, the density is less than $1.10p_i$.
4. For $r\le m/2$ and $a=b=\lfloor i/2\rfloor$, the count of ordered $a$-cliques joined to ordered independent $b$-tuples is $Q_{a,b}(i)e^{-o(i^2)}$, where $Q$ is the [row product for these choices](clique-branching.md#result).

In fact the lower bound in part 2 can be made **at least** $p_i$, including for the normalized degrees. Thus the extension profile does not force a fixed relative loss on a set of order $nt^{-0.39}$. Neither the old upper cut test nor the addition of two-sided density at polynomial scales restores this implication. The construction has $\alpha>t$, as checked below. The exponential Ramsey saving is still open.

## Construction

Use a fixed finite list of positive pairs $(a,c)$ with $0<a\le1$. The list will be refined after taking $m$ large. For each vertex and each pair choose an independent uniform vector on the unit sphere in dimension $d=\lceil c m^2\rceil$. A pair of vertices is eligible when in each coordinate its vectors satisfy
$$
 -(a+\eta)/m\ \le\ \langle v,w\rangle\ \le\ -a/m. \tag{1}
$$
Here $\eta>0$ is a sufficiently small fixed width. Include a coordinate with $a=1$. The squared length of a sum of $m+2$ such vectors would be at most $(m+2)(1-(m+1)/m)<0$, so there is no $K_{m+2}$.

Let $b_a$ denote the unconditional probability of the band in a given coordinate (with its associated $c$), and $b_*=\prod b_a$. In the limit each $b_a$ is the standard normal mass of $[-(a+\eta)\sqrt c,-a\sqrt c]$, a positive constant for fixed parameters. Retain eligible edges independently with probability $p_m/b_*$, less than one for sufficiently large $t$. The order $N$ will be chosen below.

## One step in a link

Condition on the vectors of any eligible $r$-clique. The population link law is the law of one new vertex conditioned to satisfy all the geometric constraints to that clique. It factors over coordinates. Conditional on actual membership the independent edge coins do not change the law. Work in one coordinate, let $x=r/m$, and suppose $1-ax$ is bounded away from zero. Constants here may depend on that lower bound and on the fixed list.

The Gram matrix $G$ of the $r$ vectors differs from $(1+a/m)I-(a/m)\mathbf 1\mathbf 1^\top$ by operator norm at most $\eta$. Hence it is invertible for sufficiently small width. For two candidate extensions let $z,z'$ list their inner products with the clique vectors. Their projections onto the clique span have inner product
$$
 z^\top G^{-1}z'=\frac{1}{m}\left(\frac{a^2x}{1-ax}+O(\eta)+O(1/m)\right). \tag{2}
$$
Indeed each list is within $\eta\sqrt r/m$ in norm of $-(a/m)\mathbf1$, and the inverse perturbation has norm $O(\eta)$. This also holds with $z'=z$. The allowed lists have positive probability since their squared projection norms are below one. For $r=0$ take the projection to be zero.

Conditional on the projection, the residual unit direction is uniform in dimension $d-r$ and independent of the projection. Thus the band for the residual inner product, multiplied by $\sqrt{d-r}$, has midpoint and width
$$
 -\sqrt c\,\frac{a}{1-ax}+O(\eta)+o(1),
 \qquad \sqrt c\,\eta(1+O(1/m)).
$$
For any fixed extension vector and a fresh population extension, the residual inner product has the spherical coordinate law. Its scaled density converges uniformly on compact intervals to the standard normal density, by the density proportional to $(1-z^2/(d-r))^{(d-r-3)/2}$. Dividing the band probability by $b_a$, its logarithm is
$$
 -\frac{ca^2}{2}\left(\frac{1}{(1-ax)^2}-1\right)+O(\eta)+o(1)=-B_a'(x)+O(\eta)+o(1),
 \quad B_a(x)=\frac{ca^3x^2}{2(1-ax)}. \tag{3}
$$
The estimate is uniform over the previous vectors and both projections. The interval width in this calculation is the actual width for the given projections. Enlarging the interval by the midpoint error before computing its mass would give an incorrect relative estimate.

## Fitting the factorial profile

Define $A(x)=x+(1-x)\log(1-x)$, extended by $A(1)=1$. The key identity is
$$
 A(x)=x^2\int_0^1\frac{1-a}{1-ax}\,da. \tag{4}
$$
Take midpoints $a$ of a fine uniform mesh of width $\Delta$ on $[0,1]$ and $c=2\Delta(1-a)/a^3$. Then $\sum_{a<1}B_a$ approximates $A$ uniformly on $[0,1]$, since the integrand with the factor $x^2$ is monotone in $a$ with variation at most one. The derivatives approximate $A'(x)=-\log(1-x)$ uniformly on $[0,0.8]$ by ordinary Riemann sums. Append the coordinate $a=1$ with $c>0$ small enough that its derivative contribution there is arbitrarily small.

For clarity fix an error budget $\xi>0$. Choose the mesh and the appended $c$ to make each of the preceding errors below $\xi$. Take $\eta$ sufficiently small and then $m$ sufficiently large. In an $r$-link for $r\le0.8m$, (3) and thinning give the population probability of an edge from any fixed extension to a fresh extension as
$$
 p_m\exp(-A'(r/m)+O(\xi))=p_{m-r}\exp(O(\xi)). \tag{5}
$$
Here $p_{m-r}/p_m=(1-r/m)(1+O(1/L))$ in this range.

For every eligible $r$-clique let $q_r$ be the probability of membership of a new vertex, including all edge coins. For coordinates $a<1$, multiply the conditional probabilities in (3) along its ordered prefixes, using the estimate all the way to $m$ since $1-a>0$ is fixed. The log contribution after dividing by $b_a^r$ is $-mB_a(r/m)+O_a(\eta m)+o(m)$ by a Riemann sum. For the appended coordinate the same calculation applies up to $0.8m$.

We need just an upper bound for the appended coordinate beyond that range. Put $\rho=\eta^{1/4}$. Up to $\lfloor(1-\rho)m\rfloor$ the projection formula holds with error $O(\eta/\rho^2)+O_\eta(1/m)$ inside the parentheses of (2), by the inverse perturbation bound. The scaled residual midpoint is at most $-\sqrt c(1-O(\eta/\rho^2))+o(1)$ and the width is $\sqrt c\,\eta(1+o(1))$. Hence each conditional band probability is at most $b_1\exp(O_c(\eta/\rho^2)+o(1))$ by monotonicity of the normal density away from zero. Bound the remaining probabilities by one. The total log excess over $r\log b_1$ is at most
$$
 O_c(m(\eta/\rho^2+\rho\log(1/\eta)))+o(m),
$$
which can be made less than $\xi m$. If the population link is empty the upper bound holds directly.

Finally
$$
 \log(P_{m-r}/P_m)=r\log p_m-m A(r/m)+o(m)
$$
uniformly up to $r=m$. This follows by summing $\log(j/m)$ and the $O((1+\log(m/j))/L)$ errors in $\log(p_j/p_m)$ for $1\le j\le m$. We conclude
$$
 q_r\le(P_{m-r}/P_m)e^{C\xi m}\quad(0\le r\le m),\qquad
 q_r\ge(P_{m-r}/P_m)e^{-C\xi m}\quad(r\le0.8m) \tag{6}
$$
for an absolute $C$ by choosing the width and then $1/m$ small enough for each fixed list and budget.

## Inner products after conditioning on small sets

Here is the estimate needed for cuts. Fix finitely many independent uniform unit directions in dimensions $d_j'\sim c_jm^2$ with $c_j>0$. Let two independent samples have distributions with densities bounded respectively by $\exp(u i+o(m))$ and $\exp(v i+o(m))$ relative to this product, where $i/m\to\theta>0$ and $u,v\ge0$. Along any sequence one can pass to a subsequence on which the vector of scaled inner products has limiting law
$$
 Z+H,\qquad Z\sim N(0,I),\quad Z\text{ independent of }H,\qquad
 \sum_j\sqrt{c_j}|H_j|\le 2\theta\sqrt{uv}. \tag{7}
$$
The independence in (7) is needed for the relative bound on narrow bands.

**Coupling.** Adjoin independent standard Gaussian radii (the lengths of standard Gaussian vectors in each indicated dimension), turning the first law into a law $\nu$ of density at most $e^h$ relative to standard Gaussian $\gamma$, where $h=ui+o(m)$ is nonnegative. Couple it to a standard Gaussian $G$ as $G+E$, with
$$
 \|E\|\le \sqrt{2h}+o(\sqrt m)
$$
except with probability $o(1)$. Indeed put $\epsilon=1/m$. For every set $A$ with $\nu(A)>\epsilon$, $\gamma(A)\ge e^{-h}\epsilon$. The [Gaussian Lipschitz concentration inequality, equation (2.56)](https://www.stat.yale.edu/~hz68/680/BookAugust29-2011.pdf#page=53) applied to distance from $A$ gives mean at most $\sqrt{2(h+\log(1/\epsilon))}$ by its lower tail at zero. Its upper tail shows that the neighborhood of radius this mean bound plus $\sqrt{2\log(1/\epsilon)}$ has Gaussian mass at least $1-\epsilon$. Thus for every $A$ the available mass within this radius is at least $\nu(A)-\epsilon$. To see the coupling directly, partition a sufficiently large box into finitely many cells of diameter at most one, leaving at most $\epsilon$ mass of either law outside. Connect cells whose distance is at most the radius plus one. The preceding inequality for unions of cells gives a flow matching all but $O(\epsilon)$ mass by the finite capacitated matching theorem. Sample within cells by their conditional laws and couple the leftover arbitrarily. The extra constant in distance is negligible.

Independently do the same for the second law, writing it as $G'+E'$. Replace the displacements by zero on their exceptional events, changing limits by $o(1)$. Cross terms $E_j\cdot G'_j/\sqrt{d'_j}$ and $G_j\cdot E'_j/\sqrt{d'_j}$ tend to zero in probability by independence of the two couplings and their second moments. The actual lengths divided by $\sqrt{d_j'}$ tend to one. Put
$$
 T_j=G_j\cdot G'_j/\sqrt{d_j'},\qquad H_{m,j}=E_j\cdot E'_j/\sqrt{d_j'}.
$$
Then the scaled inner products equal $T+H_m+o_{\Pr}(1)$. Cauchy gives the asserted bound on all subsequential limits of $H_m$.

**Why the shift is independent in the limit.** For a fixed real vector $s$, the integral kernel
$$
 K(G,G')=\exp(\mathrm i s\cdot T)-\exp(-\|s\|^2/2)
$$
has $L^2(\gamma)$ operator norm tending to zero. Indeed the kernel of $KK^*$ at independent $G,\widetilde G$ tends to zero in probability. Its first term after integrating $G'$ is
$\exp(-\sum_j s_j^2\|G_j-\widetilde G_j\|^2/(2d_j'))\to e^{-\|s\|^2}$.
The other three terms cancel this limit by the analogous single-vector formulas. Boundedness yields convergence in Hilbert-Schmidt norm of $KK^*$, proving the claim. Adding the extra coupling randomness to each side preserves the operator norm bound by conditional expectation.

For each fixed monomial in the entries of $H_m$, its value is the inner product of two tensor products of the corresponding $E_j/(d'_j)^{1/4}$ and $E'_j/(d'_j)^{1/4}$, each of bounded norm. Its expectation against $K$ is therefore $o(1)$ by the operator norm estimate applied componentwise and Cauchy. Polynomial approximation on the fixed compact range gives the same for $\exp(\mathrm i s'\cdot H_m)$ for each fixed $s'$. This proves factorization of the joint limiting characteristic functions and (7).

## Densities in a population link

Take $r\le3m/4$, $i=m-r$, and two sets of population extensions of relative mass at least $\exp(-ui-o(m))$ and $\exp(-vi-o(m))$. Condition separately on each side's projection lists from (2). Except on conditional mass $o(1)$ under the selected laws, the fractions of the residual direction space selected in those fibers are at least the original masses times $1/m$, by integration. For those projection lists the two residual laws satisfy (7). This step keeps the actual band widths fixed for the two projections being tested.

For a box of the scaled residual bands and any limiting point $z$ in it,
$$
 |z_j|/\sqrt{c_j}\le\frac{a_j}{1-a_jx}+O_{\rm list}(\eta)
 \le 1/\theta+O_{\rm list}(\eta),
 \qquad \theta=1-x.
$$
Here and below one may pass to a subsequence with $x$ convergent. In (7) the ratio of the shifted Gaussian density to the ordinary one at $z$ is bounded by
$$
 \exp(z\cdot H-\|H\|^2/2)
 \le \exp((2+O_{\rm list}(\eta))\sqrt{uv}).
$$
If $u=v=0$, the ratio is one. These estimates pass to box probabilities, since the limiting boxes have positive widths for fixed parameters and their boundaries have zero mass. Uniformity follows by taking a violating sequence and extracting convergent endpoints and a subsequence as in (7). The exceptional fibers cost $o(1)$ in absolute probability, hence also relative to $b_*$ for fixed parameters. Combining with (3) and (5) gives, after thinning, an upper bound
$$
 p_i\exp(2\sqrt{uv}+O(\xi)+o(1)) \tag{8}
$$
for bounded fixed $u,v$, taking $\eta$ sufficiently small. For $u=v=0$ the lower bound is $p_i\exp(-O(\xi)-o(1))$ as well.

We will also use a two-sided estimate with *positive* exponents tending to zero. For each fixed list and width choose $\delta>0$ sufficiently small. For $u=v=\delta$, (7) gives $\|H\|^2\le 4\delta^2/\min_j c_j$. Thus the density ratio is at least $\exp(-(2+O_{\rm list}(\eta))\delta-2\delta^2/\min_j c_j)$. Both sides of the estimate are within factors $e^{O(\xi)}$ of $p_i$ when $\delta$ is chosen small enough. This permits a diagonal construction with explicit control on all fixed polynomial scales.

## A finite graph and uniformity over all sets

Choose $N=\lfloor P_m\exp(-(C+2)\xi m)\rfloor$ with $C$ as in (6). Conditional on any specified clique and its vectors, the link order is binomial with parameters $N-r,q_r$. By (6) its mean is at most $P_i e^{-2\xi m}$. Binomial tails and a union bound over at most $\exp(O(m^2L))$ candidate cliques give all the upper ceilings simultaneously, since $P_i\ge t$ and $m^2 L=o(t)$. For $r\le0.8m$ the means are $\exp(\Omega(mL))$ and the link orders are uniformly within relative $o(1)$ of them. Conditional on the membership indices the vectors in a link are independent population samples. By (5) and another binomial bound conditional on each vertex, all the claimed degrees hold within factors $e^{O(\xi)}$.

For clarity, the population estimates transfer even to sets depending on the sampled graph. First work in the eligible graph in each link before thinning its internal edges. The test density scale there is $b_*p_i/p_m$, bounded below by a positive constant for fixed parameters. The following argument makes all errors arbitrarily small compared with that constant.

* Put $k=\lceil t^4\rceil$. Consider sets defined by thresholding the fraction of eligible neighbors among a list of $k$ sampled indices, using either direction and allowing repeats. For every pair of such descriptions their sample proportions and ordered edge counts divided by $n^2$ are within $e^{-0.1i}$ of the population quantities simultaneously with high probability. Indeed condition on the at most $2k$ indicated vectors and omit them, with error $O((k+1)/n)$ including the diagonal. The remaining vectors are independent. Bounded differences gives failure probability $\exp(-\Omega(n e^{-0.2i}))$ per pair, enough for $[2n^k(k+2)]^2$ pairs and all the prefix cliques.
* Suppose arbitrary sets $X,Y$ have ordered density $d_0$. For a fixed small $\zeta>0$ sample $k$ times from $Y$ with replacement. A list exists approximating every vertex's eligible fraction in $Y$ within $\zeta$, by Hoeffding and $\log n=O(mL)$. For the upper test keep vertices with estimated fraction at least $d_0-2\zeta$. At least $\zeta|X|$ vertices in $X$ have fraction at least $d_0-\zeta$ by averaging, and the new set has density at least $d_0-3\zeta$ into $Y$. Repeat on the other side. The resulting descriptions have sizes at least $\zeta|X|,\zeta|Y|$ and density at least $d_0-6\zeta$. Reversing thresholds and signs gives the lower test. Thus any fixed gap transfers to a population gap by taking $\zeta$ sufficiently small. The sample error is negligible relative to the product of the two fractions at all scales used here (take $\delta<0.01$). Fixed multiplicative changes in the fractions only change their log sizes by $O(1)$.
* Finally thin the eligible edges. Conditional on clique labels, membership and all link vectors, the remaining internal edge coins are independent. For each cut the ordered count is a sum with weights at most two. Hoeffding gives error at most $\xi p_i |X||Y|$ with failure probability at most $2\exp(-\Omega(\xi^2p_i^2 |X||Y|))$. This permits the union bound over $4^n$ pairs of sets and all cliques in the stated range because $n=\exp(\Omega(mL))$ and $|X||Y|\ge n^2e^{-0.03i}$.

For the exponential upper test $2\sqrt{0.01\cdot0.0001}=0.002<\log(1.10)$. For the two-sided test choose any prescribed $h(t)=o(m)$ before choosing the graphs. Let $\xi$ decrease to zero in stages. At each stage fix the mesh, appended coordinate, width and $\delta$ as above. Start the stage sufficiently late that $h(t)\le\delta m/4$ thereafter and all estimates for these fixed parameters hold. This gives the assertion for the chosen scale. A single graph sequence need not work for every possible sublinear $h$.

To give the lower bounds in part 2 a definite sign, increase the retention probability to $e^{K\xi}p_m/b_*$ for a fixed sufficiently large $K$ and replace $C$ in the order formula by $C+K$. Indeed each population membership probability at depth $r$ acquires a factor $e^{K\xi r}$, covered by the change of order. Conditional on membership the population laws are unchanged. The normalized degrees and cut densities acquire a factor $e^{K\xi}$ in their expectations. All the lower errors above can be bounded by $e^{-K_0\xi}$ for an absolute $K_0$ by choosing parameters in the stated order, including the transfer error $\zeta$ much smaller than $\xi b_*$. Taking $K>K_0+2$ works, preserving the strict slack in the exponential upper test for small $\xi$. These are new samples at the adjusted parameters.

In the mixed count at index $i\ge m/2$, each ordered choice uses a link of order $P_{i-s}e^{-o(m)}$ for $0\le s<a$. The final link has remaining index at least $m/4$. The degree bound there gives probability $O(m^2(p_{i-a}+1/n_{\rm final}))=o(1)$ of a repetition or an edge among the $b$ terminal uniform draws. Multiplying proves the mixed count estimate. Likewise the number of ordered half-cliques is $\exp((0.30+o(1))m^2L)$.

## Why the Ramsey hypothesis still matters

In the appended coordinate of dimension $\lceil cm^2\rceil$, take a fixed axis and restrict to vectors whose first component lies in $[z,2z]$ for $z=K L^{1/4}/\sqrt m$. The fraction is at least $\exp(-O_c(K^2m\sqrt L))$ by the spherical coordinate density. For each fixed stage this leaves $\exp(\Omega(mL))$ sampled vertices with high probability. Two such vectors can meet (1) only if their residual unit directions have inner product at most $-z^2$. Conditional on their first components the probability is at most $\exp(-cm^2 z^4/3)$ for large $m$, by the same spherical density and its usual Gaussian tail bound. Take $K$ large enough for this to be at most $t^{-4}$. The first $2t$ vertices passing the restriction are independent with probability $1-o(1)$ by a union bound. This event can be included at every stage.

Thus the graph has large independent sets hidden below the tested scales. Gaussian rounding gives a separate obstruction that also applies to the label example. The construction tests relative $o(1)$ errors in densities. It does not claim an arbitrary prescribed rate for the upper errors.
