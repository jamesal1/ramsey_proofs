# Looking for a positive bonus over the logarithmic divisor

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. Proof flow. The independence and tilt arguments below are new deductions using the [single-selection process](single-round.md) and Gaussian edge weights. They have not been checked in Lean. The last inverse implication needed for an unconditional positive bonus is open.

## What the test gives

Write $L=\log t$, $m=\lfloor t^\beta\rfloor$, $0<\beta<1/2$, $\lambda=1-\beta$, and $b_0=L$, $b_j=b_{j-1}+L-\log b_{j-1}$. A bonus $c>0$ asks for the divisor $H(1+c/L)$ instead of $H$ at log degree $H$. Use the constant
$$
 K_\beta=\inf_{\beta<\rho<\lambda}
 \left(1+\frac{\rho+1+\beta/(2(\rho-\beta))}{\lambda-\rho}\right).
$$
For example $K_{1/5}\le 1+(1.35+2/3)/0.45<5.49$ by taking $\rho=0.35$.

At $\beta=1/5$, suppose a $K_{m+2}$-free graph with $\alpha<t$ has order at least $\exp(b_m-0.1m/L)$. There must be a clique link $J$ at index $i\in[m/2,m]$ with $H=b_{i-1}$, $n=|J|$, $\log n=H+o(H/L)$ and the following simultaneous properties, for all large $t$.

* Its maximum degree is at most $n(H/t)e^{0.25/L}$.
* Every set $S$ of at least $ne^{-H/L}/L$ vertices satisfies
$$
 \frac{2e(S)}{|S|^2}\ge\frac Ht(1-5.5/L).
$$
* There is a distribution $w$ on the edges of $J$ such that, with $U$ the uniform edge law,
$$
 \boxed{D(w\|U)\le 5.8/L,\qquad B(w)\le 2.9/H,\qquad
 B(w)=\max_{\|v_x\|=1}-\sum_{xy}w_{xy}\langle v_x,v_y\rangle.}
$$
Here $D$ is relative entropy. The normalized weighted MaxCut SDP is $(1+B)/2$. The previous full threshold permits entropy loss of order $L$ and bias of order $L/H$.

Consequently the $0.1m/L$ saving over the ideal recursion follows if every candidate link admits unit vectors with edge inner products at most $-3/H$. It even suffices if at most $1\%$ of edges are exceptions with inner product at most $+3/H$. Under the entropy bound the exceptional mass is at most $0.01+o(1)$ by Pinsker, so those vectors give $B(w)\ge(2.94-o(1))/H$. A single choice of vectors need not work for all weights. It suffices to find a violating choice separately for each law with entropy at most $5.8/L$.

## Local density from a large clique cap

Here is the main estimate. Let $\log H=(\beta+o(1))L$, $n=\exp(H+o(H/L))$ and $p_0=H/t$. Suppose $\alpha(J)<t$, and every $r$-clique in $J$ has at most $n(p_0e^{O(1/L)})^r$ common neighbors for $r$ of order $H/L^2$ with any fixed positive constant multiplier. Only one such size, selected below, is needed for each application. For fixed $a>0$ and $K>K_\beta$,
$$
 |S|\ge n e^{-aH/L}/L
 \quad\Longrightarrow\quad
 \frac{2e(S)}{|S|^2}\ge p_0(1-Ka/L). \tag{1}
$$
This uses no edge codegree bound in $S$. For fixed $\beta$, this scale is smaller than every fixed power of $1/t$ as a fraction of $n$.

Choose constants $\beta<\gamma<\rho<\lambda$, $A>1/(\lambda-\rho)$ and
$$
 d>1/[2(\rho-\gamma)],\qquad
 C>\rho+1+\gamma d,\qquad 1+CA<K'<K.
$$
They exist by taking the strict margins small. Set $r=\lceil AaH/L^2\rceil$ and $s=|S|$. The starting cap within $S$ is at most $s\,t^{-(\rho+2\delta)r}$ for some fixed $\delta>0$, since
$$
 \log(n/s)\le aH/L+\log L,\qquad \log(1/p_0)=(\lambda+o(1))L .
$$
Suppose the density of $S$ violates (1). Run $t$ rounds of [one choice with flags and trimming](single-round.md#one-choice-per-round) inside $S$ with
$$
 p=p_0(1-K'a/L),\qquad a_j=(1-p)^j,\qquad n_j=s a_j.
$$
At the start and after each round, trim vertices of degree at least $pN-1$, updating the order $N$ after each deletion. In each round select one uniform vertex, remove its closed neighborhood, and independently flag every vertex $v$ for removal with probability $(p-x_v)/(1-x_v)$, $x_v=(d_v+1)/N$. Before trimming each vertex disappears with probability exactly $p$. For all $0\le j\le t$ we have
$$
 \log n_j\ge \log s+t\log(1-p)\ge(K'-1-o(1))aH/L\ge CrL,
$$
since $tp^2=o(1)$. Drop paths with $N<n_j/L$ after trimming. Also drop paths if before trimming the order exceeds $2n_j$ or the remaining part of any original $r$-clique neighborhood exceeds $n_j t^{-\rho r}$. These last two events are called upper crossings. We show their combined probability is $o(1/L)$.

### Hit fractions on live paths

Set $u=t^{-\gamma}$. Choose $C_1$ strictly between $1+\gamma d$ and $C-\rho$. For every vertex set $W$ of size at least $\exp(C_1rL)$ in a live state, fewer than $Nt^{-5}$ centers have $|N(v)\cap W|>u|W|$.

Otherwise take $\ell=\lceil dr\rceil$ independent uniform centers among the offending ones. Their common neighborhood inside $W$ has expected size $\mu\ge |W|u^\ell$ by convexity. Thus $\log\mu\ge (C_1-\gamma d-o(1))rL$. For any induced subgraph on $z$ vertices the ordered $r$-clique count is at least
$$
 t^{-\binom r2}\left(z-\sum_{h=1}^{r-1}t^h\right)_+^r .
$$
This follows by summing the previous count over neighborhoods, applying Jensen and using mean degree at least $z/t-1$. Apply Jensen once more to the random intersection. On the other hand each clique survives the centers with probability at most $(Lt^5t^{-\rho r})^\ell$ by the cap and $N\ge n_j/L$. Therefore
$$
 t^{-\binom r2}(\mu/2)^r
 \le |W|^r (Lt^5 t^{-\rho r})^\ell .
$$
After cancelling $|W|^r$ and dividing logs by $r^2L$, this would imply $(\rho-\gamma)d\le1/2+o(1)$, a contradiction.

In particular the ordered triangles in a live state satisfy
$$
 T\le (u+t^{-3})\sum_v d_v^2+N^3t^{-4}=O(u p^2 N^3).
$$
Indeed use $W=N(v)$ for degrees at least $Nt^{-2}$ and the trivial square of the degree otherwise. This is the first use of the large clique cap.

### The slack in the cap pays for the union over cliques

For a fixed original mark (the common neighborhood of an $r$-clique), normalize the surviving size at time $j$ by $n_j t^{-\rho r}$. Write $Y$ for the ratio, and freeze it at any stop, using the pre-trim value at upper crossings. If $Y\ge t^{-\delta r}$ then the surviving mark has size at least $\exp(C_1rL)$, reducing $\delta$ if necessary. For the fraction $F$ of this mark removed before trimming, conditional on the state,
$$
 \mathbb EF=p,\qquad \mathbb EF^2=O(up).
$$
Indeed except for probability $t^{-5}$ the chosen vertex removes at most $u+1/|W|$ of the mark by the hit estimate. Its mean fraction is at most $p$. Independent flags have mean fraction at most $p$ and variance at most $p/|W|$. The same bounds hold for the whole surviving vertex set. For an integer $k\ge2$, Taylor about 1 for the ratio $(1-F)/(1-p)$ gives
$$
 \mathbb E\left[\left(\frac{1-F}{1-p}\right)^k\right]
 \le 1+O(k^2up)
$$
whenever $kp=o(1)$, since the second derivative is $O(k^2)$ throughout $[0,1/(1-p)]$.

Choose $k=\lceil 10 H/(\delta L)\rceil$. This satisfies $kp=o(1)$. When the ratio is below $t^{-\delta r}$ its next power is deterministically at most $2t^{-k\delta r}$. Trimming can only help. Iterating from $Y_0\le t^{-2\delta r}$ shows
$$
 \mathbb E Y_{\rm end}^k\le
 (1+2t)t^{-k\delta r}\exp(O(k^2uH)).
$$
The last exponent is $o(rH)$ because $Hu=o(1)$ at polynomial speed and $r\sim AaH/L^2$. The negative exponent is at least $10rH$ in absolute value. A union bound over at most $s^r\le e^{2rH}$ marks is now valid. For the whole set normalize by $n_j$, freeze the same way and take $k=\lceil L\rceil$. The moment is at most $\exp(O(L^2uH))=1+o(1)$ since before a stop the set is always large. Thus the probability of an order crossing is at most $(1+o(1))2^{-k}=o(1/L)$. The slack $t^{\delta r}$ in the individual mark cap is essential to this proof.

### Paying for the rounds

Use $J=(N^2-M/p)/n_j^2$ with $M$ twice the edge count. Initially $J\ge (K-K')a/L$ before trimming. It is nonnegative after trimming. For each ordered edge $vw$, the survival probability before trimming equals
$$
 (1-p)^2+\frac{(1-p)^2}{(1-x_v)(1-x_w)}
 \left(\frac{c_{vw}+2}{N}-x_vx_w\right),
$$
where $c_{vw}$ is the open codegree. The prefactor is at most one. Dropping the negative term, the increase in expected surviving $M$ beyond $(1-p)^2M$ is at most $(T+2M)/N$. Jensen for the new order and the triangle estimate give a one-step expected potential loss at most $O(up+1/n_j)$. Its sum is $O(uH+t e^{-CrL})=o(1/L)$. Trimming costs at most $2/p$ per vertex in the numerator, so its total normalized cost is $O((t+1)e^{-CrL}/p)=o(1/L)$. Upper crossings cost at most nine times their probability since even the pre-trim order is at most $2n_j/(1-p)$ at the new checkpoint. Dropping at small order costs at most $L^{-2}$ in all. The terminal expected potential, zero on dropped paths, is positive. A surviving path selects $t$ independent vertices, proving (1).

## What the clique ceilings can force directly

In a link obtained by the tilt below, set $H=b_{i-1}$, $p_0=H/t$. For each fixed $a>0$ and $\epsilon>0$ there is a set of size at least $ne^{-aH/L}/L$ with density at most
$$
 p_0\left(1-\frac{a/2-\sigma-\epsilon}{L}\right). \tag{1a}
$$
Indeed choose $0<b<a$ sufficiently close to $a$ and $h=\lfloor bH/(\lambda L^2)\rfloor$. The cap at depth $h$ has logarithm at most
$$
 \log n+h\log p_0+\frac{\sigma h}L+
 \sum_{j=0}^{h-1}\log(b_{i-1-j}/H)
 =\log n+h\log p_0+\frac hL(\sigma-b/2+o(1)).
$$
Here $b_j$ with a subscript denotes the ideal height. Each height increment on this interval is $(\lambda+o(1))L$ uniformly. Hence the last sum is $-(\lambda+o(1))Lh^2/(2H)$ by Taylor expansion. Starting at the whole link, extend the clique by a vertex of maximum degree in its current link. If every prefix had density above the right side of (1a), the final order would exceed this cap, since $b/2>a/2-\epsilon$. At the first prefix where the density test succeeds, its size is at least $n\exp(-(b+o(1))H/L)$ by the preceding steps. This proves (1a) without using (1).

### Recovering the full slope at vanishing tilt

There is a stronger consequence of (1) when $b_i-\log n=o(m/L)$ and the tilt $\sigma=o(1)$. Both can be arranged under failure of every positive bonus. In this case the coefficient $a/2$ in (1a) can be replaced by $a$, up to an arbitrarily small error.

To see this, follow the maximum-degree path to depth $h$ as above. Write $N_j$ for its link orders, $H_j=b_{i-j-1}$ and $D_j=b_{i-j}-\log N_j$. While $D_j\le m/L$, the density in the current link is at least
$$
 \frac{H_j}{t}\left(1-o(1/L)\right) . \tag{1b}
$$
Indeed its log order is $H_j+o(H_j/L)$ using also the uniform upper ceilings below. Its $r$-clique cap is at most $N_j(H_j/t)^r\exp(m/L+o(m/L))$ by the same ceilings, for $r$ of order $H_j/L^2$. The proof of (1) only needs the starting cap up to a factor $\exp(o(rL))$, since the strict margin in $A(\lambda-\rho)>1$ absorbs that factor. Here $rL=\Theta(m)$. Apply (1) to the entire link with any arbitrarily small fixed positive depth parameter. The result is uniform by taking subsequences. This proves (1b).

Each maximum-degree step therefore increases $D_j$ by at most $o(1/L)$. Since $D_0=o(m/L)$ this justifies the premise through depth $h$, and even through any fixed fraction of $i$ staying away from the last row. In the shorter interval of length $h$, the tilted cap gives
$$
 \sum_{j<h}\log\left(\frac{N_{j+1}}{N_j H_j/t}\right)\le \sigma h/L=o(h/L).
$$
By (1b) all summands are at least $-o(1/L)$. For fixed $0<\eta<1$ some $j$ in the last $\eta$ fraction thus has summand at most $o(1/L)$. Its density is at most $N_{j+1}/N_j$, and $H_j/H\le 1-((1-\eta)b+o(1))/L$. Its size is at least $n\exp(-(b+o(1))H/L)$ by the lower bounds on the steps. Sending $b$ up to $a$ and $\eta$ down to zero proves the assertion.

In particular at $a=1$ the best deficit forced here approaches $1/L$ under failure of every positive bonus. The density bound (1) at $\beta=1/5$ excludes deficits above $5.5/L$. This gap is between sufficient estimates. A universal improvement of the coefficient in (1) below one would rule out the vanishing-tilt family. The proof of (1) itself necessarily spends one unit of that coefficient on the initial reduction in log order.

## Intermediate Gaussian samples

Suppose in addition that the ordered density of $J$ is at most $p_0e^{\sigma/L}$ for fixed $\sigma\ge0$. Let $U$ be uniform on its edges. For any fixed $a>0$ and $K>K_\beta$ there exists one edge law $w$ satisfying
$$
 \boxed{\displaystyle
 L D(w\|U)+2aH B(w)\le \sigma+Ka+o(1).} \tag{2}
$$
Here is the error check at this finer resolution. Set $q=e^{-aH/L}$ and choose a standard Gaussian threshold $z$ with upper tail $q$. Given any Gram matrix $X$ of unit vectors, use a common Gaussian projection to select the vertices whose scores exceed $z$. The expected sample size is $nq$. By (1) and Jensen, writing $F_z(x)$ for the joint tail divided by $q^2$ at correlation $x$,
$$
 p_0e^{\sigma/L} \mathbb E_U F_z(X_e)
 \ge p_0(1-Ka/L)(1-1/L^2).
$$
Indeed the expected square of the sample size is at least $(nq)^2$, and the samples too small to use (1) contribute at most $(nq/L)^2$.

Put $s=z^2=2aH/L+O(L)$. Uniformly on $[-1,1]$,
$$
 F_z(x)\le (1+O(1/s))e^{sx}.
$$
For $|x|\le1/2$, the integral in Gaussian rounding and the lower Mills bound give the extra factor at most
$$
 (1+1/s)^2(1+x)^2(1-x^2)^{-1/2}\exp(-sx^2/(1+x)).
$$
Its log is at most $O(1/s)+O(|x|)-(2/3)s x^2=O(1/s)$ from above. Outside this interval the Gaussian sum bound gives $O(s)e^{-s/8}$ for the extra factor, treating $x=-1$ separately. Since $1/s=o(1/L)$, the log of the minimum exponential moment is at least $-(\sigma+Ka+o(1))/L$. At a minimizing Gram matrix tilt $U$ by $\exp(sX_e)$. The first derivative toward any other Gram matrix gives $\mathbb E_w X_e=-B(w)$. Thus $D(w\|U)+s B(w)$ is the negative minimum log moment. Multiplication by $L$ proves (2), since $B(w)=O(1/H)$.

## A direct conditional independence gain

The argument also works at fixed fractional log depth. At $\beta=1/5$, suppose $\log n=H+o(H)$, $\log H=(1/5+o(1))L$, $\alpha<t$ and every $r$-clique has at most $n(C_*H/t)^r$ common neighbors for some fixed $C_*$ at the single size
$$
 r=\left\lceil 2.224\cdot 0.01 H/L\right\rceil.
$$
Then
$$
 |S|\ge n e^{-0.01H}/L
 \quad\Longrightarrow\quad
 2e(S)/|S|^2\ge 0.945 H/t. \tag{3}
$$
To verify this extension, replace $a/L$ by $\theta=0.01$ in the proof of (1), including $r=\lceil A\theta H/L\rceil$ and $p=p_0(1-K'\theta)$. Use $\rho=0.35$, $\gamma=0.2001$, $d=3.34$, $C=2.02$, $A=2.224$, $K'=5.497$ and $K=5.5$. These satisfy $d(\rho-\gamma)>1/2$, $C>\rho+1+\gamma d$, $A(\lambda-\rho)>1$ and $1+CA=5.49248<K'<K$. The fixed $C_*$ costs $O(r)=o(rL)$ in the starting cap. The initial potential is now bounded below by a positive constant. The moment proof remains valid since $k^2uH/(rH)=O(Hu/L)=o(1)$, and the other error terms still tend to zero. This proves (3).

Here is a graph theorem with no Ramsey-order assumption. Let $U=e^H$ bound the mean degree of a graph on $n$ vertices. Put $T=nH/U\to\infty$ and assume $\log H/\log T\to1/5$. Set $t=\lceil1.001 T\rceil$, $L=\log t$. Assume the preceding single clique cap, for instance it suffices that every such clique has at most $n(2U/n)^r$ common neighbors. If there are unit vectors with edge inner products at most $-3/H$ except on at most $1\%$ of edges where the upper bound is $3/H$, then for all sufficiently large parameters
$$
 \boxed{\displaystyle
 \alpha\ \ge\ 1.001\,\frac{nH}{U}.} \tag{4}
$$
Indeed $\log n=H+\log(T/H)=H+o(H)$. Suppose $\alpha<t$ and sample by a Gaussian threshold of mass $q=e^{-0.01H}$. Write $\mu$ for uniform edge measure. The same second-moment argument on the sample size as for (2) shows
$$
 0.945(1-1/L^2)
 \le \frac{2e/n^2}{H/t}\,\mathbb E_\mu F_z(X_e)
 \le (1.001+o(1))\left(0.99e^{-0.06}+0.01e^{0.06}\right)<0.9441
$$
for large parameters, a contradiction. Here $z^2=(0.02+o(1))H$, and an edgeless graph already violates (3). The density ratio is at most $t/T$. For the numerical bound use $e^{-0.06}\le1-0.06+0.06^2/2$ and $e^{0.06}\le1/(1-0.06)$. The vectors are only a sufficient condition. A set as in (3) with density below $0.944\,U/n$ also suffices directly.

## Transfer to the bonus and the remaining case

For fixed $0<d<\sigma/2$, suppose an avoiding graph has order at least $\exp(b_m-dm/L)$. Write $z_j$ for the largest link order of an $(m-j)$-clique, zero if none. The [actual-divisor estimate](actual-divisors.md#a-scalar-description-to-all-orders) and the nonexpanding recurrence give $z_j\le\exp(b_j+o(m/L))$ uniformly for $0\le j\le m$. Indeed the total error is $O(L^{10}+m^3L^2/t)=o(m/L)$, including the first rows. Maximize $z_j\exp(-b_j+\sigma j/L)$ at $i$. Comparison to $m$ gives $i\ge(1-d/\sigma-o(1))m$. Choose a maximizing link $J$ of order $n=z_i$ and set $H=b_{i-1}$. Then $\log n=H+O(L+m/L)$ and each $r$-clique in $J$ has at most
$$
 n\exp(\sigma r/L+b_{i-r}-b_i)\le n(p_0e^{\sigma/L})^r
$$
common neighbors, since the ideal heights increase. This includes the degree cap at $r=1$. All hypotheses above hold. For the stated example take $d=0.1$, $\sigma=0.25$, $a=1$, $K=5.5$. The right side of (2) is at most $5.75+o(1)$.

In particular if **no** fixed positive saving over $b_m$ is possible, along an escaping sequence one can use $\sigma\to0$ slowly. By taking fixed $a$ arbitrarily small and $K$ arbitrarily close to $K_\beta$ before diagonalizing, one obtains edge laws with
$$
 D(w\|U)=o(1/L),\qquad H B(w)\le K_\beta/2+o(1).
$$
This conclusion concerns the same edge law in both bounds. It also forces the link density to equal $p_0(1+o(1/L))$ by (1). An inverse argument would have to rule out such laws on the surviving links. The upper clique caps used above give no such exclusion in this proof.

For the stronger conditional saving at $\beta=1/5$, apply the same maximization with $0.0004m$ as the starting log deficit and $0.0009j$ as the tilt. Then $i\ge m/2$, $\log n=H+O(m+L)=H+o(H)$, and the maximum degree is at most $ne^{0.0009}H/t$. The required $r$ in (3) is $(0.017792+o(1))i<i$, so the previous cap argument gives $C_*=e^{0.0009}$. The Gaussian contradiction applies since $e^{0.0009}<1.001$. Consequently **if every candidate link admits the displayed vectors**, then $R(m+2,t)\le\lceil\exp(b_m-0.0004m)\rceil$. In this family the sufficient condition would even settle the stronger direction C target.

The aggregate saving $d m/L$ and a local divisor bonus $c$ have the same first-order scale. Adding $\log(1+c/L)$ in the divisor on all sufficiently large rows would save $(c+o(1))m/L$ by the attenuation formula in [the previous comparison](single-round.md#how-much-of-the-gap-closes). The local estimate (4) and the aggregate improvements are conditional on additional structure. We have not proved a positive bonus for all candidate graphs.
