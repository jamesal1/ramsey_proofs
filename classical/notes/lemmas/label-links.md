# A graph passing all three prefix tests

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. Proof flow. This tests the proposed incompatibility in the nested-link argument. It separates those three inequalities from the independence hypothesis. The calculations have not been formalized.

## Statement

Write $m=\lfloor t^{1/5}\rfloor$, $L=\log t$, $w_i=iL-(i+5)\log(iL)$, $p_i=w_i/t$, $P_0=t$ and $P_i=P_{i-1}/p_i$. For every sufficiently large integer $t$ there is a $K_{m+2}$-free graph $G$ of order $\lfloor P_m e^{-2m/L}\rfloor$ with the following properties.

* Every clique of length $s\le m$ has at most $P_{m-s}$ common neighbors.
* The vertices are partitioned into $m+1$ independent classes. Every pair within a class has at least $\lfloor |G|^{1/4}\rfloor$ vertex-disjoint $m$-cliques in its common neighborhood. Thus no $K_{m+2}$-free supergraph on these vertices can fix the independence problem by adding edges alone.
* For **every** clique of length $s\le m/2$, including the empty one, put $i=m-s$ and let $J$ be its common neighborhood of order $n$. Then $n=P_i e^{-O(m/L)}$. For $a=b=\lfloor i/2\rfloor$ its [mixed count](clique-branching.md#result) satisfies
$$
 Q_{a,b}(i)e^{-O(i^2/L)}\le M_{a,b}(J)\le Q_{a,b}(i).
$$
* For every such link, every $X,Y$ of orders at least $ne^{-0.01i},ne^{-0.0001i}$ respectively satisfy $e^\to(X,Y)<1.10p_i|X||Y|$.

There are $\exp((0.30+o(1))m^2L)$ ordered half-cliques, and every prefix passes. Thus the three numerical conditions are compatible even with the clique ceilings. **The graph has large independent sets.** In particular it does not settle direction C for graphs with $\alpha<t$.

## Independent labels reproduce the row product

Set $D=m+\lceil t/(w_m/m)\rceil$. Give each vertex independent uniform labels, one in each alphabet of size $d=m+1,\ldots,D$, with independence between vertices as well. Join two vertices exactly when their labels differ in every coordinate. The first coordinate is a proper coloring with $m+1$ colors.

Conditional on the labels of an $s$-clique, each other vertex belongs to its link independently with probability
$$
 \prod_{d=m+1}^D(1-s/d)
 =\frac{(m)_s}{(D)_s}
 =\prod_{j=m-s+1}^m p'_j,\qquad p'_j=\frac{j}{D-m+j},
$$
using falling factorials. Given the link membership, the surviving labels are independent and uniform on the remaining alphabets $i+1,\ldots,D-s$. In particular their edge probability is $p'_i$.

For all large $t$, $w_j/j$ is minimized on $[1,m]$ at $m$. Indeed its derivative has sign $5\log(jL)-j-5$, which changes from positive to negative once there, and the endpoint $m$ has the smaller value. Thus $p'_j\le p_j$ and
$$
 0\le\sum_{j=1}^m\log(p_j/p'_j)
 \le O\left(\frac{\sum_{j=1}^m(\log(m/j)+5\log(mL)/m)}{L}
        +\frac{m^2L}{t}\right)=O(m/L).
$$
This follows by subtracting $w_m/m$ from $w_j/j$ and using $w_m/m\sim 0.8 L$.

For any fixed candidate clique, conditional on its labels forming a clique, the mean link order lies between $P_i e^{-O(m/L)}$ and $P_i e^{-2m/L}$. For $i\ge m/4$ the mean is at least $\exp(\Omega(mL))$, so all such orders are within a factor two of their means with high probability by binomial tails and a union bound over $\exp(O(m^2L))$ candidate cliques. For the remaining indices the probability of exceeding $P_i$ is at most $(e^{1-2m/L})^{P_i}$ per clique, sufficient since $P_i\ge t$. The empty prefix satisfies its bounds directly.

The lower bounds can be multiplied successively. For half-cliques this gives the log count
$$
 \sum_{s<\lfloor m/2\rfloor}\log P_{m-s}+O(m^2/L)
 =(0.30+o(1))m^2L.
$$
Starting instead at any $i\ge m/2$ and continuing for $a=\lfloor i/2\rfloor$ steps keeps the remaining index at least $m/4$. Every resulting link of order $N$ has edge density at most $2p'_{i-a}$ with high probability, uniformly. Indeed conditional on membership the expected ordered density is at most $p'_{i-a}$, and changing one label vector changes this density by at most $2/N$, so the failure probability is $\exp(-\Omega(N(p'_{i-a})^2))$. A fraction $1-o(1)$ of ordered $b$-tuples with replacement are distinct and independent, since $b^2(1/N+2p'_{i-a})=o(1)$. Multiplying these estimates proves the mixed count assertion.

## An upper bound on density in the label space

Fix a link with remaining index $i$. Let $\pi$ be uniform on the product of its remaining alphabets. For two independent draws, condition on differing everywhere to obtain the joint law $K$. If $f,g$ are functions into $[0,1]$ with means $a,b>0$, then
$$
 \mathbb E_K f(U)g(V)\le (ab)^{1-2/i}. \tag{1}
$$

First consider one alphabet of size $d$. For any pair law $R$ supported off the diagonal with marginals $\mu,\nu$, let $u$ be uniform and $K_d$ uniform off the diagonal. Write $D_{\rm KL}$ for relative entropy. Put $E=D_{\rm KL}(\mu\|u)+D_{\rm KL}(\nu\|u)$ and $\rho=\sum_x\mu_x\nu_x$. Then
$$
 D_{\rm KL}(R\|K_d)=E+I_R(U;V)+\log(1-1/d)
 \ge E+\log\frac{1-1/d}{1-\rho}.
$$
Indeed the mutual information is at least $-\log(1-\rho)$ by conditioning the product of the marginals off the diagonal. With $F=d\mu$ and $H=d\nu$ viewed as densities, we have
$$
 1-d\rho= \mathbb E_u(1-FH)
 \le\mathbb E_u(\sqrt F-\sqrt H)^2\le2E .
$$
The first inequality follows after taking expectations from $(1-\sqrt{FH})^2\ge0$ and the unit means. The second uses the triangle inequality in squared form through the constant one and $(\sqrt x-1)^2\le x\log x-x+1$. Hence the log term is at least $-2E/(d-1)$.

Apply this inequality to each coordinate conditional on both past strings and sum by the chain rule. Convexity allows conditioning a marginal on just its own past on the lower-bound side. Since every $d\ge i+1$, for any law $R$ supported on allowed pairs,
$$
 D_{\rm KL}(R\|K)\ge(1-2/i)
 [D_{\rm KL}(R_U\|\pi)+D_{\rm KL}(R_V\|\pi)].
$$
For indicator functions, condition $K$ on the two events and use that a law supported on an event of probability $a$ has relative entropy at least $-\log a$. Integrating the indicator bound over level sets and using concavity gives (1) for functions.

## Uniform transfer to the sampled graph

Here are details to handle sets chosen after observing all labels. Conditional on the link membership and its defining labels, the $n$ vectors are independent samples from $\pi$. Write $p=p_i$, $k=\lceil t^4\rceil$ and $\epsilon=e^{-0.1i}$. Consider functions of a label vector obtained by thresholding its fraction of allowed pairs with an ordered list of $k$ sample vectors, repetitions allowed. There are at most $n^k(k+2)$ such descriptions.

With high probability, simultaneously for all pairs of descriptions, their sample proportions and their ordered edge counts divided by $n^2$ differ from the corresponding population quantities by at most $\epsilon$. To see this, fix the two index lists and thresholds, condition on the at most $2k$ indicated vectors and omit their indices. The remaining vectors are independent. The errors from omission and the diagonal are $O((k+1)/n)=o(\epsilon)$. Bounded differences gives failure probability at most $6\exp(-\Omega(n\epsilon^2))$ per description pair. This permits the union bound over all descriptions and all candidate prefix cliques since $n\ge\exp(\Omega(mL))$ in the required range.

Suppose a pair $X,Y$ violates the density assertion. Sample $k$ times from $Y$ with replacement to approximate every vertex's fraction of neighbors in $Y$ to within $0.005p$ simultaneously. Such a list exists by Hoeffding and a union bound since $kp^2\gg\log n$. Threshold at $1.08p$ to obtain a set $A$. At least $0.01p|X|$ vertices of $X$ have true fraction at least $1.085p$ by averaging, so $|A|\ge0.01p|X|$ and the density from $A$ to $Y$ is at least $1.075p$. Repeat from $A$ with threshold $1.055p$ to obtain $B$ of size at least $0.01p|Y|$ and density from $A$ to $B$ at least $1.05p$.

The corresponding population proportions satisfy $a\ge e^{-(0.01+o(1))i}$ and $b\ge e^{-(0.0001+o(1))i}$. Since $\epsilon=o(pab)$, (1) bounds the sampled density by
$$
 p'_i(ab)^{-2/i}+o(p)\le p\exp(0.0202+o(1))<1.05p .
$$
This contradiction finishes the simultaneous upper bound.

## Every pair in a first-coordinate class is blocked

Let $N=|G|$ and condition on the labels of two vertices agreeing in the first coordinate. After excluding their labels, the numbers of available symbols are at least $m$ in the first alphabet and $d-2$ in each later alphabet of size $d$. Pairs differing in the first coordinate have only $m-1$ choices there and can be joined without creating a forbidden clique. The obstruction concerns exactly the pairs needed to break up the color classes.

For $0\le h\le m$, let $B_h$ be the probability that $h$ specified other vertices form a clique in the common neighborhood of the pair. If $a_d$ is the number of available symbols in alphabet $d$, then for $0\le r<m$,
$$
 \frac{B_{r+1}}{B_r}=\prod_{d=m+1}^D\frac{a_d-r}{d}
 \ge\frac{m-r}{m+1}\frac{m!(D-2-r)!}{(m-1-r)!}\frac{m+1}{D!}
 =\frac{m-r}{m+1}\frac{m(m+1)}{D(D-1)}
   \frac{(m-1)_r}{(D-2)_r}.
$$
In particular $\log(B_{r+1}/B_r)\ge -(0.8L+O(1))r-O(L)$, since $(m-1)_r\ge ((m-1)/e)^r$ by averaging the largest $r$ logarithms. Therefore $-\log B_h\le (0.4+o(1))hmL$ uniformly for $1\le h\le m$.

Partition the other vertices into $\lfloor N^{1/4}\rfloor$ disjoint pools of order $S=\exp((0.60+o(1))mL)$ differing by at most one. Count the successful ordered $m$-tuples in one pool by $Z$. Two tuples sharing $h$ vertices have joint success probability $B_m^2/B_h$, since conditional on the shared vertices succeeding the two completion probabilities are both $B_m/B_h$ by symmetry of the available symbols. The probability that two random ordered tuples without repeats overlap in precisely $h$ points is at most $(m^2/(S-m))^h$ for $h\ge1$. Thus
$$
 \frac{\operatorname{Var}Z}{(\mathbb EZ)^2}
 \le \sum_{h=1}^m \frac{(m^2/(S-m))^h}{B_h}=o(1).
$$
Use twice as many pools, which preserves the same exponent for $S$. Conditional on the two label vectors, the pools succeed independently with probability at least $3/4$ for large $t$. The probability that fewer than $\lfloor N^{1/4}\rfloor$ succeed is $\exp(-\Omega(N^{1/4}))$, permitting a union bound over all pairs. In particular making even one within-class edge legal requires deleting at least $\lfloor N^{1/4}\rfloor$ original edges, since for that fixed pair the witnesses share no required edge.

## What the independence hypothesis adds

Here is a separate necessary condition on the genuine Ramsey family. Fix $0<\beta<1/3$, $m=\lfloor t^\beta\rfloor$ and $m/2\le i\le m$. Suppose a link $J$ has order $n=P_i e^{-O(i)}$, $\alpha(J)<t$ and every edge has at most $Cnp_i^2$ common neighbors for a fixed $C$. The last cap holds at the branching prefixes in the nested argument by the two-step extension test. Fix $\delta<1-3\beta$ with $\delta>0$. Then
$$
 |S|\ge nt^{-\delta}
 \quad\Longrightarrow\quad
 \frac{2e(S)}{|S|^2}\ge (1-O(1/L))p_i. \tag{2}
$$
Indeed choose $2\beta<\gamma<1-\beta-\delta$. If the density is below $(1-K/L)p_i$ for a sufficiently large constant $K$, apply [relaxed independence](clique-branching.md#independence-with-a-relaxed-cap) with $U=(1-K/L)|S|p_i$. The edge cap is at most $Ut^{-\gamma}$ since $p_i=t^{-(1-\beta)+o(1)}$. Also $\log U=w_i+O(i)$ uniformly, so $\alpha(S)\ge (1-O(1/L))t/(1-K/L)>t$. The constants in these errors can be taken uniform for $1-K/L\ge1/2$.

Suppose also that every $\ell$-clique for $\ell\le\lfloor0.01i\rfloor$ has at most $ne^{\sigma\ell}P_{i-\ell}/P_i$ common neighbors, with fixed $\sigma\ge0$. Then for all $X,Y$ of size at least $nt^{-\delta}$,
$$
 (2-e^\sigma-o(1))p_i
 \le \frac{e^\to(X,Y)}{|X||Y|}\le (e^\sigma+o(1))p_i. \tag{3}
$$
The upper bound uses the local proof of the cut estimate, taking fixed $c\le0.01$ arbitrarily small and then $u,v$ arbitrarily small. For disjoint equal-sized sets of this scale, apply (2) to their union and subtract the two internal upper bounds. For arbitrary sets, randomly split the vertices into two sides and take equally many uniform points from the first side of $X$ and the second side of $Y$. With high probability both have size at least a third of the respective original order, so the disjoint bound applies, using a slightly larger $\delta$ if needed. Conditional on the split, the expected density of the balanced samples equals the split density. The two split sizes are within relative $o(p_i)$ of half their orders except with probability $o(p_i)$ by binomial tails. The expected ordered edge count across the split is exactly a quarter of the original, giving (3).

At $\beta=1/5$ one may take $\delta=0.39$. In the constructed graph every prefix link admits a proper coloring with $i+1$ colors from the first remaining alphabet. Its largest class has size at least $n/(i+1)>nt^{-0.39}$ and density zero, violating (2). More generally **any** partition of a genuine link into $q\le t^{\delta'}$ classes for fixed $\delta'<\delta$ must retain at least
$$
 (1-o(1))\frac{p_i n^2}{2q}
$$
internal edges in total. Indeed the small classes together have order $o(n)$ and Cauchy applies to the others. This excludes approximate versions of the construction that insert too few edges within the color classes, even if the classes are unbalanced or chosen adaptively.

The [spherical construction](spherical-links.md) subsequently showed that the clique and mixed counts alone cannot force a sparse class on the proposed scale. Gaussian rounding excludes both examples under the independence hypothesis. The genuine Ramsey case remains open.
