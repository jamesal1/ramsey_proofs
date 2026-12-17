# Three hits and a switch back to two

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. See the proof flow. The extension uses the continuous proof of [two-hit deletion](two-hit.md). The Lean product theorem still has the original range.

## The intersection inequality

The [triple-intersection distribution](triple-hit-cycles.md) gives a separate way to use the cubic sum at the initial state for a leading gain on a restricted family.

Use the [size-biased move law](two-hit.md#two-random-hits). On a set $S$ of size $s>0$, let $p_v$ be the probability a move hits $v$, $p_e$ the probability it hits both ends of edge $e$, and $\theta=s^{-1}\sum_{v\in S}p_v$. For the deletion rules there, $p_e\le\delta=\min(1,(B+2)/D)$ where $B$ bounds edge codegrees and $D$ is the target degree. Take $j$ independent moves in the **same** current graph and let $Z$ count points of $S$ in their intersection. With $\alpha\le t$, convexity and the elementary independence inequality give
$$
 \mathbb EZ=\sum_{v\in S}p_v^j\ge s\theta^j,\qquad
 (\mathbb EZ)^2\le t\mathbb EZ+2t\sum_{e\in E(S)}p_e^j.
$$
Thus, putting $\rho=2e(S)/s^2$,
$$
 \theta^j\le t/s+\sqrt{t\rho}\,\delta^{j/2},\qquad
 \theta\le(t/s)^{1/j}+(t\rho)^{1/(2j)}\sqrt\delta. \tag{1}
$$
Indeed $u^2\le tu+b$ implies $u\le t+\sqrt b$. One can keep the sum of powers of $p_e$ in place of the maximum. Comparing the bounds obtained with $\rho\le1$, three hits lower the edge term by $t^{-1/12}$, but for $s>t$ the first term gets larger. At $s=tH^2$ the first terms are $H^{-1}$ and $H^{-2/3}$ respectively. A power of order $H$ in the crossing proof makes the latter too large.

## A larger range with the same product

Write $H=\log U$, $L=\log t$. In [the independence estimate](two-hit.md#independence-estimate) one may take $3L/2\le H\le t^a$ for any fixed $0<a<4/33$ with the same conclusion
$$
 \alpha\ge(n/U)(H-5\log H-O(1)).
$$
The hypotheses are average degree at most $U$, $\alpha\le t$, and edge codegrees at most $UH/t$.

Keep the original barrier $B(x)=C(UH/t)\exp(-\min(x,X_0))$ with $X_0=(H-2L-\log H)_+$, now taking $C=10^{14}$. When $X_0=0$ the cap is static. Otherwise write $u=X_0-x\ge0$ before freezing. Then $B=CtH^2e^u$. For $s\ge B/2$, until the first crossing we have $\delta=O_C(H^{3/2}/t)$ since $D=F e^{-x-w}$, $F\ge U$ and $e^w\le 2\sqrt H$. Apply (1) with $\rho\le1$ to obtain
$$
 \theta\le
 \begin{cases}
 (2/C)^{1/3}H^{-1}e^{-(u-\log H)/3}
    +O_C(H^{3/4}t^{-1/3}),& u\ge\log H,\\
 (2/C)^{1/2}H^{-1}e^{-u/2}
    +O_C(H^{3/4}t^{-1/4}),& 0\le u<\log H .
 \end{cases}
$$
The choice changes only the estimate, never the actual process. For the power $r=\lceil100H\rceil$, the two first terms contribute at most
$$
 101\left(3(2/C)^{1/3}+2(2/C)^{1/2}\right)<1/50
$$
to $r$ times the integral. The two edge terms contribute at most
$$
 O_C(H^{11/4}t^{-1/3}+H^{7/4}\log H\,t^{-1/4})=o(1).
$$
The respective exponent tests are $a<4/33$ and $a<1/7$. Also $r$ times the pointwise bound is below one. Thus the same [stopped moment calculation](two-hit.md#keeping-the-edge-cap-until-the-final-interval) applies. With two hits throughout, the corresponding integrated term would require $a<1/11$ by this estimate alone.

The [triangle estimate](two-hit.md#controlling-triangles) needs $H^{5/2}/t=o(1)$ for the initial interval and $H^{13/2}/t=o(1/H)$ for the integrated cost. Both hold since $4/33<2/15$. The late cost is $O_C(e^{-C_0}/H)$ as before, so increase the fixed stopping offset $C_0$ if necessary. The cap $\alpha\le t$ gives $n\le t(U+1)\le e^{2H}$ as in the original proof.

For any fixed $0<\beta<4/33$ choose $\beta<a<4/33$. In the [Ramsey induction](two-hit.md#from-the-independence-estimate-to-ramsey-numbers), $j\le t^\beta$ gives $jL\le t^a$ eventually. The denominators stay above $jL/3$ uniformly since $(1+5/j)\log(jL)/L\le\beta+o(1)$ using $\log j/j=O(1)$. Hence the bounds $jL-(j-1)\log(jL)\le\log U_j\le jL$ and $\log U_j\ge 3L/2$ for $j\ge2$ still hold. The same induction yields, uniformly for $1\le m\le t^\beta$ and sufficiently large $t$,
$$
 R(m+2,t)\le\left\lceil\frac{t^{m+1}}
 {m!\prod_{j=1}^m(L-(1+5/j)\log(jL))}\right\rceil .
$$
This extends the explicit product range. The relative error of this product is still small only for $m=o(L/\log L)$. It gives the same fixed-row leading coefficients.

## A use at five for more aggressive sampling

The [contact estimate for higher rows](uniform-links.md#a-contact-estimate-for-higher-rows) extends from $0<h<1/2$ to $0<h<2/3$ for every fixed $m=k-2\ge3$. Here $q=t^{-h}$, the degree ceiling used in that proof is $U=\Theta(qs_{m-1})$, $s_j=t^{j+1}/(j!L^j)$, and the original edge cap is $2s_{m-2}$. Three changes are needed.

1. Each covariance for vertices sharing a contact is at most $q$. Thus $\operatorname{Var}|X|\le |B|+O(q n L s_{m-1})=o(q^2n^2)$ for this range. The first moment edge estimate still works for $h<1$.
2. Write $T_0=n s_{m-1}s_{m-2}$. Unmarked triangles contribute $O(q^3T_0)$. Among triangles with a marked edge, those with no contact common to all three have survival probability at most $q^{3/2}$ by adding the three disjoint pairwise overlap counts, whose sum is at most half the total number of contacts counted with multiplicity. Their count is at most $O(nL s_{m-2}^2)=T_0 t^{-1+o(1)}$. Triangles sharing one common contact lie in the link of some point of $I$. Their count is at most $O(t s_{m-1}s_{m-2}s_{m-3})=T_0t^{-2+o(1)}$ by the three successive clique ceilings in that link, and each survives with probability at most $q$. Both contributions are $O(q^3 T_0)$ for $h<2/3$.
3. In the moving barrier calculation replace $tH^2$ by $tH^3$ and take $C=10^{14}$ as above. Use three hits throughout. On the moving interval the edge term is $O(t^{1/6} t^{(-1+h)/2+o(1)})=t^{-1/3+h/2+o(1)}$, polynomially small. The first term is at most $(2/C)^{1/3}H^{-1}e^{-u/3}$ with $u$ the time left before freezing. Here $H=\Theta(L)$, so the crossing estimates hold. The triangle switch moves earlier by $\log H$ up to an additive constant. Shorten the final time to $H-6\log H-C_0$ to keep the same late cost. This retains the leading factor needed in the contact estimate.

This strengthens the contact test on particular low-contact pools. It does not force those pools to exist. For fixed $k$ in the original unsampled graph, the two-hit edge term was already polynomially small. A third hit alone does not yield a strict leading improvement.

## Distinction from a third uniform root

At the five-clique ceiling, taking three independent uniform roots in the original graph instead of two gives expected intersection order $(9/2+o(1))t$ and expected twice-edge count $(18+o(1))tL$. These follow by cubing the vertex and edge survival probabilities from [the root count](random-root-neighborhoods.md#counting-the-roots-at-every-fixed-clique-size) and using degree and adjacent codegree saturation. The ratio of these expectations is about $4L$. The preceding two-root argument used degree of order $t$ to obtain a logarithm of order $L$. The same approach at the three-root scale supplies only a logarithm of order $\log L$. This is a limitation of that estimate, not an upper bound on independence in the intersection.
