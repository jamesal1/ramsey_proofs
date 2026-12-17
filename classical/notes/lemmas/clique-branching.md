# Counting clique extensions across a block

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. Proof flow. This uses the Lean-checked [shared-center moment and row bounds](shared-centers.md). The argument below is outside Lean. It gives a conditional exponential saving and a necessary count for graphs which escape it.

## Result

Fix $0<\beta<1/3$, $m=\lfloor t^\beta\rfloor$, $L=\log t$, $\lambda=1-\beta$ and
$$
 w_j=jL-(j+5)\log(jL),\qquad p_j=w_j/t,\qquad
 P_0=t,\qquad P_j=P_{j-1}/p_j.
$$
Let $G$ be $K_{m+2}$-free with $\alpha(G)<t$ and $n>0$. Write $D=\log(P_m/n)\ge0$. Take $a=\lfloor x m\rfloor$, $0<x<1$, and $b=\lfloor y m\rfloor$ for a fixed $y\ge0$. Let $M_{a,b}$ count ordered $a$-cliques with an ordered independent $b$-tuple of distinct vertices in their common neighborhood. Let
$$
 Q_{a,b}=\left(\prod_{s=0}^{a-1}P_{m-s}\right)P_{m-a}^{\,b},
 \qquad K_\beta=\frac{1-\beta}{1-3\beta}.
$$
The obvious upper bound is $M_{a,b}\le Q_{a,b}$ by applying the Ramsey ceilings at each extension. For each fixed $C$ and $D\le Cm$ we get the reverse estimate
$$
 \boxed{\displaystyle
 \log(Q_{a,b}/M_{a,b})\le
 \max\{x+y,K_\beta\}\,mD+o(m^2).} \tag{1}
$$
Thus a deficit $M_{a,b}\le Q_{a,b}e^{-\delta m^2}$ implies
$$
 n\le P_m\exp\left(-\left[\frac{\delta}{\max\{x+y,K_\beta\}}-o(1)\right]m\right).
$$
Here one may choose $C$ larger than the claimed saving coefficient, since larger $D$ already suffices. In particular at $\beta=1/5$, $a=b=\lfloor m/2\rfloor$, the coefficient is $\delta/2$.

When $D=o(m)$, one can restrict the count in (1) to orderings in which each prefix of length $s$ has at least $P_{m-s}e^{-o(m)}$ common neighbors. This strengthens the maximum comparison to a count and works in the original graph, without first passing to a tilted link. Indeed the maximum $B_a$ is then $P_{m-a}e^{-o(m)}$. At $x=1/2$ the Riemann sum below gives $(B_a/(np_m^a))^{1/a}=2/e+o(1)$. In the tilted link the same equality holds relative to $\mathbb EZ$ since its degree bounds give $\mathbb EZ=np_i^a e^{o(i)}$ with $m$ replaced by $i$. This is conditional on a sequence escaping the exponential saving.

## Independence with a relaxed cap

Fix $2\beta<\gamma<\lambda$. Uniformly for $L^3\le H=\log U\le 2mL$, a graph of order $N_0$ with mean degree at most $U$, $\alpha<t$ and edge codegrees at most $U t^{-\gamma}$ satisfies
$$
 \alpha\ge (1-O(1/L))N_0 H/U. \tag{2}
$$
Here and below constants can depend on the fixed parameters. The larger edge cap is important because it allows a forced edge to buy a positive multiple of $L$ in log order.

Use the [continuous deletion argument](two-hit.md#target-and-clock) with $F=U(1+1/L)$, $X=H-3L^2$, $W=\tfrac12\log(4L)$ and no triangle discards. Write $N,M$ for expected order and twice expected size, $q=FN/N_0$, $w=\log(N_0/N)-u$ at time $u$, and stop at $X$ or $w=W$. Select each vertex at rate $1/q$ and delete its closed neighborhood. Discard each vertex alone at rate $(q-d_v)_+/q$. Then $0\le w\le W$ before stopping. The deterministic finite-state law continues up to the stop since $q\ge Fe^{-X-W}>0$ there. Selection earns $N_0/F$ per unit time.

Use barrier $B(u)=e^2Ut^{-\gamma}e^{-u}$. Freeze the auxiliary ratios for all original edges simultaneously when the first reaches one, ignoring whether the original endpoints are still present. Their numerators are the surviving orders $s$ of the original common neighborhoods. Do not freeze the graph evolution. Before a crossing the current edge cap is $B$. If $s\ge B/2$, then $s\ge\exp(2L^2)$ and $B/q=O(\sqrt L\,t^{-\gamma})$. For open hits from selections and singleton hits from discards let $a_i$ be the number of counted losses, $\lambda_i/q$ the rate and $R=\sum_i\lambda_i a_i\ge sq$. By pair_moment with $j=\lceil L\rceil$ and budget $8\max\{(t/s)^{1/j},t^{1/j}B/q\}$, adding the singleton costs gives
$$
 \sum_i\lambda_i a_i^2\le z sR,\qquad z=O(\sqrt L\,t^{-\gamma})=o(H^{-2}).
$$
For $r=\lceil100H\rceil$ the drift of $V=(s/B)^r$ is bounded above by $r^2zV$ on this part. Indeed Taylor bounds the drift of $s^r$ by $-r s^{r-1}(R/q)(1-rz)$, and the shrinking denominator contributes $rV$. Below half the barrier the drift is at most $r2^{-r}$. Hence the expected frozen or current ratio power is at most $(e^{-2r}+rH2^{-r})\exp(r^2zH)$. Since $N_0\le t(U+1)\le e^{2H}$ by the random-order inequality, the probability of any crossing is at most $e^{-50H}$ for large $t$.

The quadratic potential $J=e^{2u}[(N/N_0)^2-M/(N_0 F)]$ starts at least $1/(L+1)$ and would be at most $1/(4L)$ at a $w$ stop. Up to the first deterministic time $J\le1/(4L)$ we have $M\le Nq$. The expected ordered triangle count is at most $BM+e^{-50H}N_0^3$ by separating paths that have crossed. The [drift identity](two-hit.md#the-quadratic-potential) gives
$$
 J'\ge-2e^u/F-e^{-2w}\frac{BM+e^{-50H}N_0^3}{Nq^2}.
$$
The integrated cost is $O(e^{-3L^2}+H\sqrt L\, t^{-\gamma}+e^{-30H})=o(1/L)$, excluding this stop. Reaching $X$ proves (2).

## Many vertices or a matching of edges

At depth $s$ of an ordered clique let $j=m-s$ and let $S$ be the common neighborhood with $N=|S|$ and $d=\log(P_j/N)$. Until depth $a$, $j\ge(1-x)m$. Uniformly for $0\le d\le(C+1)m$ we have
$$
 \log N=\lambda jL+O(m\log L),\quad
 \log(Np_j)=w_j+O(m).
$$
For the second estimate, $w_h/(hL)$ stays between $1/3$ and $1$ in the product, and $\sum_{h\le j}\log(j/h)=O(j)$. Set $\eta=L^{-1/2}$. We always have one of the following choices.

1. At least $\eta N$ vertices have degree at least $(1-10\eta)Np_j$ in $S$. Branch on all those vertices. Each child has deficit at most $d+20\eta$.
2. There is a matching of at least $\eta N$ edges of codegree at least $Np_j t^{-\gamma}/2$ in $S$. Orient each matched edge once and branch on all of them. Each child at depth $s+2$ has deficit at most
$$
 d-\log(t^{-\gamma}/(2p_{j-1}))\le d-(\lambda-\gamma-o(1))L .
$$

Indeed, if both fail, delete the high-degree vertices and the endpoints of a maximal matching among the high-codegree edges. At least $(1-3\eta)N$ vertices remain with mean degree at most $U=(1-10\eta)Np_j$ and edge cap at most $Ut^{-\gamma}$. By (2) their independence number is at least
$$
 t\,\frac{1-3\eta}{1-10\eta}(1-O(1/L))>t,
$$
since $\log U/w_j=1+O(1/L)$. This is impossible. At depth $a-1$ truncate a two-vertex move after its first endpoint. The matching still gives $\eta N$ distinct choices. That endpoint has at least $Np_j t^{-\gamma}/2$ neighbors, so this last truncation adds only $O(L)$ to the deficit.

## Counting the branches

Use a deterministic choice of branch type and matching at each node, so different paths give distinct ordered cliques. Put $\kappa=\lambda-\gamma$ and let $\rho=(\kappa-o(1))L$ be a common lower bound on the decrease at each full two-vertex move. On any path the deficit at a node starting at depth $s$ is bounded by
$$
 d_s\le D+20m\eta-\rho\,\#\{\text{earlier full two-vertex moves}\}.
$$
The last truncation adds $O(L)$ at the leaf. The bound on $d_s$ therefore stays in the required range by induction. All deficits are nonnegative by the Ramsey ceiling, so there are at most $(D+o(m))/\rho$ full two-vertex moves. At a skipped intermediate depth the first endpoint alone costs at most $O(L)$ extra, as for truncation.

Choose a child uniformly at each branch. The log cost relative to the full product of choices at the depths visited is at most $\sum_s(d_s+\log(1/\eta))$. For a full two-vertex move starting at $s$, also charge the skipped factor $\log P_{m-s-1}\le\lambda(m-s)L+O(m\log L)$. In summing the deficit bounds we may include skipped depths with the nonnegative bound $D+20m\eta$ minus $\rho$ for every **completed** move by that depth. The saving from a move at $s$ then applies at depths $s+2,\ldots,a-1$ and at each of the $b$ terminal draws.

For the terminal draws we need enough independent tuples inside the leaf. The next paragraph proves that a $1-o(1)$ fraction of the $N^b$ tuples work. Draw uniformly from them. Thus the cost of any particular output relative to $Q_{a,b}$, meaning the log of its probability times $Q_{a,b}$, is at most
$$
 (a+b)D+\sum_{s\ {\rm paired}}
 \big[\lambda(m-s)L-\rho(a+b-s-2)\big]+o(m^2).
$$
The terms $O(m\log L)$ per pair sum to $o(m^2)$, and the truncation costs $O(bL)=o(m^2)$. Each summand is at most $[\lambda-\kappa(x+y)+o(1)]mL$ because $\lambda>\kappa$. Using the bound on the number of pairs and taking the positive part gives $\max(x+y,\lambda/\kappa)mD+o(m^2)$. The probabilities sum to one. Letting the fixed $\gamma$ decrease to $2\beta$ after taking the asymptotic limit gives (1).

## Why the terminal tuples are independent

In fact every $K_{j+2}$-free graph with $\alpha<t$, $j=\Theta(m)$, $j\le m$, and $N=P_j\exp(-O(m))$ vertices has edge density at most $t^{-\lambda+o(1)}$. To see this, suppose the density $2e/N^2$ is at least $t^{-\lambda+\epsilon}$ for fixed $0<\epsilon<\lambda$. Choose $q=\lceil(1+\epsilon/(2\lambda))j\rceil$ uniform vertices with replacement. The expected order of their common neighborhood is at least $N t^{(-\lambda+\epsilon)q}$ by convexity, with logarithm at least $(\epsilon/2+o(1))jL$. Choose $h=\lfloor c j\rfloor$ for a sufficiently small fixed $c>0$, so this expectation exceeds $P_h+1$. Every $h$-clique has at most $P_{j-h}$ common neighbors. The expected number of $h$-cliques inside the sample intersection is bounded by
$$
 N^h(P_{j-h}/N)^q=\exp\big(-(\epsilon/2+o(1))jhL\big)=o(1).
$$
On some outcome the order minus this count exceeds $P_h$. Removing one vertex per clique gives a $K_h$-free graph above the $K_{h+2}$-free ceiling, a contradiction. For $b=O(m)$, the probability of a repeat or edge in the tuple is now at most $\binom b2(1/N+t^{-\lambda+o(1)})=o(1)$ since $2\beta<\lambda$.

## The mixed count at equality

Set $p=p_m$, $A(x)=x+(1-x)\log(1-x)$ and $F(x)=\int_0^x A(u)\,du$. If $D=o(m)$, then
$$
 \log\frac{M_{a,b}}{n^{a+b}p^{\binom a2+ab}}
 =-[F(x)+yA(x)]m^2+o(m^2). \tag{3}
$$
Indeed for $s\le a$, $\log(P_{m-s}/(P_m p^s))=-mA(s/m)+o(m)$ uniformly by the same Riemann sum as for one clique. Sum over the $a$ ordered choices and $b$ terminal vertices. At $x=y=1/2$ the coefficient is $F(1/2)+A(1/2)/2$.

For a uniform ordered independent $b$-tuple $R$, let $H_R$ be its common neighborhood and $C_a(H_R)$ its ordered clique count. The left count is also the sum of $C_a(H_R)$ over $R$. Thus testing only the **mean** number of cliques in those intersections recovers the same extremal scale from both directions if one simply inserts the row bounds. A new exclusion must force a strict gap or use more than this mean.
