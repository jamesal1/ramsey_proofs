# Localizing the two-hit independence bound

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

**Lean status, 15 December 2026.** local_two proves (1) under hypotheses 1 and 2 with loss $5\log H+1010$ for $\log H\ge5000$. The [continuous deletion proof](two-hit.md) below, its relaxations for exceptional pairs and edges, and the variant without an edge cap remain drafts. Proof flow.

## Statement

Let $G$ have $n>0$ vertices and average degree at most $U$, put $H=\log U$, and take
$$
 H^{12}\le t\le U^{2/3}.
$$
Assume $U$ is sufficiently large. First consider the following two hypotheses.

1. Each edge has at most $UH/t$ common neighbors.
2. Whenever four distinct vertices $x,y,u,v$ span **exactly the edge $xy$**, the graph on their common neighbors has independence number at most $t$.

Then, with an absolute constant, for arbitrary $n$,
$$
 \boxed{\displaystyle \alpha(G)\ \ge\ \frac nU\left(H-5\log H-O(1)\right).} \tag{1}
$$
Hypothesis 2 forbids a specific induced graph. Take an edge and two isolated vertices, and join all four to an independent set of $\lfloor t\rfloor+1$ vertices. In a $K_4$-free graph the common neighbors of $x,y$ are already independent, so one only needs an order bound for this four-fold intersection.

Here are two simultaneous relaxations.

* For each edge $xy$ and each $z\in N(x)\cap N(y)$, allow at most $t^4/H^2$ **ordered** pairs $u,v\in N(z)$ violating hypothesis 2 for this edge. The violation requires four distinct roots spanning exactly $xy$ and common-neighborhood independence exceeding $t$.
* Apply both hypotheses, including the exception count, to a spanning graph $P$ obtained from $G$ by setting aside edges of maximum degree at most $k$, $0\le k\le t$. All neighborhoods, adjacencies and independent sets in the hypotheses are then measured in $P$. The conclusion for the original graph becomes
$$
 \alpha(G)\ge\frac nU\left(H-5\log H-\log(1+k/H^3)-O(1)\right). \tag{2}
$$
In particular $k\le H^3$ preserves (1), and $k=U^{o(1)}$ preserves the leading coefficient. The exception edges may lie in arbitrarily many triangles. All actual selections and their deletions take place in $G$.

## Process and stops

Use the [target and clock](two-hit.md#target-and-clock) with
$$
 F=U(1+1/H),\quad W=\tfrac12\log(4H),\quad
 X=H-5\log H-\log(1+k/H^3)-C_0 .
$$
Here $C_0$ is sufficiently large and absolute. Write $N,M,T$ for expected current order, twice the expected edge count and expected triangle count, all in $G$. Set
$$
 D=FN/n,\quad w=\log(n/N)-x,\quad y=M/(ND),\quad
 J=(1-y)e^{-2w},\qquad g=6Te^{3x}/(nF^2).
$$
Use $\epsilon=(2+X-x)^{-2}$, $K=2/\epsilon^2$. Per unit clock $x$, select each vertex $i$ at rate $1/D$, deleting its closed $G$-neighborhood, or discard it alone at rate $h_i/D$, where $h_i=(D-d_i)_++KR_i/D$ and $R_i$ is twice its triangle count. We add forced single-vertex deletions at finitely many deterministic times below.

Stop at $X$ or when $J\le 1/(4H)$, including a crossing by a jump. Before stopping, $0\le w\le W$, $y\le1$. Indeed $w$ is nondecreasing and $J\le e^{-2w}$. Between forced deletions the standard finite-state forward equation is locally Lipschitz with $N\ge n e^{-X-W}$ before the stop. At a forced time use the polynomial expression $J=e^{2x}((N/n)^2-M/(nF))$ even if $N$ drops to zero. By [the quadratic potential identity](two-hit.md#the-quadratic-potential),
$$
 J(0)\ge1/(H+1),\qquad J'\ge-2e^x/F-(1+2K)e^w g . \tag{3}
$$
Each unit of clock still earns exactly $n/F$ expected selections.

## The local intersection calculation

Let $xy$ be a current edge of $P$, $S$ its current common neighborhood in $P$, $s=|S|>0$. Suppose all current $P$-edge codegrees are at most $B$. We deliberately undercount the vertices lost from $S$. For selection at $i$ count only $S\cap N_P(i)$ using the **open** current neighborhood. For a discard count $S\cap\{i\}$. Let $a_j$ be these hit sizes and $\lambda_j/D$ their rates, so
$$
 R_*=\sum_j\lambda_j a_j\ge s(D-k),\qquad
 \theta=\frac{\sum_j\lambda_j a_j^2}{s R_*}.
$$
Indeed each page has $d_P(i)+h_i\ge D-k$. Write $Q=D-k>0$. Draw two independent moves with probabilities $\lambda_j a_j/R_*$. A particular selection center has probability at most $1/Q$. The intersection of their counted hits has size $Z$ with $\mathbb E Z\ge s\theta^2$ by Cauchy. Each edge of $P[S]$ occurs in one hit with probability at most $B/Q$.

We estimate the contribution to $\mathbb E Z$ outside the permitted root pattern.

* A discard contributes at most one in total to the expectation on outcomes involving any discard.
* One selection center in $\{x,y\}\cup N_P(x)\cup N_P(y)$ has probability at most $(2+2B)/Q$. For instance $\sum_{i\in N_P(x)}a_{\rm select(i)}=\sum_{z\in S}|N_P(x)\cap N_P(z)|\le sB$. Pay for both draws.
* Repeated selection centers have probability at most $1/Q$. For adjacent centers, fix the first center $u$ and sum over $z$ hit by it. To also hit $z$, the second center must belong to $N_P(u)\cap N_P(z)$, giving contribution at most $sB/Q$. We only bound adjacent draws when the first is a selection.
* For the remaining four distinct roots spanning only $xy$, sum over $z\in S$ again. The exceptional pairs contribute at most $st^4/(H^2 Q^2)$. The graph is always induced on survivors, so any four remaining vertices have the same root pattern as originally.

Let $Z_0$ be $Z$ on the remaining good draws and zero otherwise. Their intersection is inside the common neighborhood of the four roots. By the random-order bound on that intersection and independence of the draws,
$$
 (\mathbb E Z_0)^2\le\mathbb E Z_0^2\le t\mathbb E Z_0+t s^2(B/Q)^2 .
$$
Combining all contributions gives
$$
 \boxed{\displaystyle
 \theta^2\le \frac{t+1}{s}+\frac{\sqrt t\, B+5B+5}{Q}
              +\frac{t^4}{H^2 Q^2}.} \tag{4}
$$
No assumption on the independence number of the original set $S$ is used.

## Enforcing the edge cap without a union bound over the graph

Take $C=10^8$, $X_0=(H-2\log t-\log H)_+$ and
$$
 B(x)=C(UH/t)\exp(-\min(x,X_0)).
$$
Then $B(x)\le C(UH/t)e^{-x}+CtH^2$. When $X_0=0$ the initial cap suffices. Otherwise for $0\le x\le X_0$ write $a=X_0-x$. Here
$$
 B=CtH^2e^a,\qquad D\ge t^2\sqrt H\,e^a/2,\qquad Q\ge D/2 .
$$
At each time the decreasing barrier reaches an integer, list all current edges of $P$ with codegree at least that integer **before** cleanup. Discard a chosen endpoint of each listed edge, taking the union of these vertices. Since codegrees are nonincreasing between deletions, this enforces the cap at every time. There are only finitely many such times for each fixed input. Continue to use the same rates on the new law.

For $s\ge B/2$, (4) gives
$$
 \theta\le u(x)=\frac{2}{\sqrt C\,H}e^{-a/2}
      +O_C(H^{3/4}t^{-1/4})+4H^{-3/2}e^{-a}.
$$
For $r=\lceil100H\rceil$ both $r u(x)<1$ and $r\int_0^{X_0}u(x)\,dx<1/10$ for large $H$, since $H^{11/4}t^{-1/4}\le H^{-1/4}$.

For each original edge of $P$ track $V=(s/B)^r$ **separately**. Set it to zero if that edge disappears without being listed, and freeze it at its pre-cleanup value if it is listed. If the process or the shrinking interval ends, freeze the ratio. A cleanup never increases this variable. Before freezing, the jump drift of $s^r$ is at most
$$
 -r s^{r-1}(R_*/D)(1-(r-1)\theta/2)
 \le -r s^r (1-k/D)(1-(r-1)u(x)/2)
$$
when $s\ge B/2$. This is Taylor's bound using only the counted losses. Thus the drift of $V$ is at most $(rk/D+r^2u(x)/2)V+r2^{-r}$, where the additive term covers $s<B/2$. We have $\int_0^{X_0}k/D\le2/(t\sqrt H)$. Integrating the stopped expectation up to the end of the shrinking interval or earlier deterministic stop gives
$$
 \Pr(\text{this edge is listed})\le(C^{-r}+rH2^{-r})e^{r/10}\le e^{-40H}.
$$
Indeed a listed edge has ratio at least one. No failure elsewhere stops this estimate.

There are at most $nU/2$ original edges. Hence the sum of the expected orders lost at cleanups is at most $(nU/2)e^{-40H}$. If a cleanup decreases $N$ by $\delta$, its decrease in $J$ is at most $2 e^{2X}\delta/n$, since $M$ cannot increase. The **total** potential cost is at most $e^{-37H}$. This cancellation is why no upper bound on $n$ is needed.

## Triangles involving the edges set aside

Write $g_P$ for the contribution from triangles consisting entirely of $P$-edges and $g_*$ for the remainder. For a $P$-edge its true codegree is at most $B+2k$. Also, each current triangle outside $P$ uses a set-aside edge. Sum the degrees of its endpoints over these edges to get $T_*\le kM/2$ after averaging, since each such triangle is counted at least twice. Thus before stopping
$$
 g_P'\le 3(B+2k)g_P/D,\quad g_P(0)\le H/t,\qquad
 g_*\le 3k e^{x-w} y/F\le3k e^x/F .
$$
For the first bound use inclusion-exclusion with $d_i+h_i\ge D$ on each triangle. Both $g_P$ and $g$ only decrease at cleanups. The [two-overlap hazard estimate](two-hit.md#controlling-triangles) applies to the true graph, so $g'\le(1+2\epsilon)g$ with no codegree requirement.

Take $b=\log(F/((C+2)tH^2))-W>0$. Up to $b$ or stopping, integration of the first coefficient for $g_P$ costs at most $3CH^2e^W/t+3\le4$. If $b$ is reached, use the estimate on **all** triangles from then on, with $\int_0^X2\epsilon\,dx\le1$. This gives throughout
$$
 g(x)=O\!\left((H/t)e^{(x-b)_+}+k e^x/F\right).
$$
In (3), the first term up to $b$ costs $O(H^{13/2}/t)=o(1/H)$. Its cost afterwards is $O(e^W(H/t)e^{X-b})=O(e^{-C_0}/H)$. The second term costs $O(e^W k e^X/F)=O(e^{-C_0}H^{-3/2})$. For the exponentially increasing terms use the finite integral $\int_0^\infty(1+4(2+v)^4)e^{-v}\,dv$ with $v=X-x$. The degree term costs at most $2e^X/F$.

For sufficiently large $C_0$ the total cost including cleanups is below $1/(2H)$, precluding the potential stop. The expected independent set therefore has size $nX/F$. Since $F=U(1+1/H)$, this proves (2).

## Replacing the initial edge cap by a four-root order bound

A different local condition permits **unrestricted edge codegrees**. Suppose that every set of four distinct roots with one root adjacent to all three others has at most $p=U^{1/4}$ common neighbors. Equivalently every vertex link excludes $K_{3,\lfloor p\rfloor+1}$ as a subgraph. Testing all root sets containing at least one edge is sufficient and strictly stronger. For instance, join an edge and two isolated vertices on one side to an independent set of size $\lfloor p\rfloor+1$ on the other. The four roots fail the stronger test, but for $p>4$ the graph has no spanning $K_{1,3,\lfloor p\rfloor+1}$ since it has no universal vertex. Then under the vertex-link hypothesis
$$
 \alpha(G)\ge\frac nU(H-6\log H-O(1)). \tag{5}
$$
This is a growing forbidden complete tripartite graph condition, $K_{1,3,\lfloor p\rfloor+1}$. For context, [Dhawan, Janzer and Methuku](https://arxiv.org/abs/2511.17191) give coefficient one for every fixed three-colorable forbidden graph. No priority claim is made for (5).

Here is the elementary counting input. In a current link of order $l>0$, take any $a$ vertices and let $m$ count all incidences from them to the link, including both directions on edges within the chosen set. Write $c_i$ for the number of these vertices adjacent to the $i$-th link vertex. Counting triples gives
$$
 (m-2l)_+^3\le l^2\sum_i(c_i-2)_+^3
 \le 6l^2\sum_i\binom{c_i}3\le p a^3 l^2 . \tag{6}
$$
This applies in every remainder since the order condition is hereditary.

First remove vertices with original degree greater than $UH$. At least $n'=n(1-O(1/H))$ remain and their average degree is at most $U/(1-1/H)$. Run (3) on this induced graph with $n'$ in place of $n$, $F=U(1+4/H)$ and $X=H-6\log H$. Use the same $W$ and potential stop. No forced deletions are needed. The initial potential exceeds $1/H$ for large $H$. In (6) take the whole link to get $m\le 2l+p^{1/3}l^{5/3}$. Summing over vertices and using the degree cutoff gives
$$
 g(0)=O(p^{1/3} U^{-1/3}H^{2/3})=O(U^{-1/4}H^{2/3}).
$$

Until $b=\log(F/(100pH^3))-W$ or stopping, $D\ge100pH^3$. Triangles with a vertex of degree at least $3D$ have disappearance rate at least three. Those with all three edge codegrees at most $D/H$ have rate at least $3-3/H$. At an endpoint of degree $l\le3D$, take the $a$ link vertices with internal degree greater than $D/H$. If $a>0$, (6) gives
$$
 a D/H < 2l + p^{1/3} a l^{2/3}\le 6D+aD/(2H).
$$
Hence $a\le12H$. Charge each remaining triangle to one such edge. Summing $12H$ times the endpoint degree bounds the number of charged triangles by $12H$ times twice the edge count. It follows that
$$
 g'\le (3/H)g+O(H e^x/F)
$$
since $M=yND$, $y\le1$ and $w\ge0$. Integrating until $b$, and applying the second triangle hazard after $b$, yields
$$
 g(x)=O\!\left(g(0)e^{(x-b)_+}+H e^x/F\right).
$$
The term $H e^x/F$ costs $O(H^{3/2}e^X/F)=o(1/H)$ in (3). The initial term costs $O(H^{11/2}g(0))=o(1/H)$ up to $b$ and
$$
 O(e^W g(0)e^{X-b})=O(H^{-4/3})
$$
afterwards. The degree cost is $O(H^{-6})$. Thus the clock finishes. Its reward $n' X/F$ proves (5).

### Transfer to other fixed numbers of roots

For fixed $s\ge2$, the same proof works when every $s+1$ distinct vertices with a universal root have at most $p=U^{1/(s+1)}$ common neighbors. It gives $H-(s+3)\log H-O_s(1)$ in (5). Indeed the analogue of (6) gives $m\le(s-1)l+p^{1/s}a l^{1-1/s}$. Thus $g(0)=O_s(U^{-1/(s+1)}H^{1-1/s})$. Until $D$ falls below $C_s p H^s$ for sufficiently large fixed $C_s$, the count of heavy edges at a moderate endpoint is $O_s(H)$. Use $b=\log(F/(C_s p H^s))-W$ and $X=H-(s+3)\log H$. The late cost of the initial term is $O_s(H^{-1-1/s})$.

## Structural tests and remaining case

* Arbitrarily many disjoint copies preserve the local hypotheses. They destroy the original bound $\alpha\le t$ once there are sufficiently many copies.
* Let $A=\lfloor U^{4/5}\rfloor$ for large integral $U$ and take the Cartesian product of $K_{A,A,A}$ with $K_{U-2A,U-2A}$. This is a connected regular $K_4$-free graph of degree $U$. Each edge in a tripartite fiber has $A$ independent common neighbors. An external center hits at most one of these pages, and every center in that fiber touches at least one root. Thus the induced four-root condition holds with $t=U^{1/5}$ even though the edge-link independence numbers can greatly exceed $t$. Edges in the other direction have no common neighbors.
* For a test of the exceptional-pair clause, take an edge plus $\lfloor t\rfloor$ isolated vertices and join them all to an independent set of order $\lfloor U^{4/5}\rfloor$, $t=U^{1/5}$. Only the initial edge has more than one common neighbor. It violates the strict local rule, but has at most $t^2$ ordered exceptional pairs per page. For the exceptional-edge clause one can instead set aside a matching within one side of a complete bipartite graph. The remaining graph has no triangles, even when the matching edges had very large codegrees.
* Disjoint cliques show why the induced-root condition alone is insufficient for arbitrary graphs. Balanced complete tripartite graphs are $K_4$-free and fail both the initial edge cap and the unrestricted-root order test. They have large independent sets. These examples test the hypotheses, not the truth of the unit coefficient for all $K_4$-free graphs.

For a $K_4$-free counterexample with edge codegree at most $UH/t$, (1) forces an edge $xy$ and a page $z$ witnessing more than $t^4/H^2$ ordered exceptional pairs in $N(z)$. For each pair the four roots have more than $t$ common pages, all independent. Without an initial codegree bound, (5) still forces a vertex link containing $K_{3,\lfloor U^{1/4}\rfloor+1}$. Converting concentrations of these configurations into a global independence gain remains open.

## A fixed deficit forces many witnesses

Suppose for fixed $0<\eta<1$ that $\alpha(G)\le(1-\eta)nH/U$. Put $c=1-\sqrt{1-\eta}$. In an arbitrary residual induced graph, mark any four roots with a universal root and more than $U^{1/4}$ current common neighbors. Delete just these four roots and repeat until none are available. If a proportion $b$ of vertices remains, its average degree is at most $U'=U/b$. The surviving graph meets the order condition in (5) since $U'^{1/4}\ge U^{1/4}$. If $b$ stays bounded away from zero, (5) yields
$$
 (1-\eta)nH/U\ \ge\ (b^2-o(1))nH/U .
$$
Consequently **every** such maximal sequence has at least $(c-o(1))n/4$ disjoint root sets. Their common neighbors can overlap. If instead we delete the four roots and $\lfloor U^{1/4}\rfloor+1$ common neighbors per step, the same estimate forces at least $(c-o(1))n/(\lfloor U^{1/4}\rfloor+5)$ vertex-disjoint copies of $K_{1,3,\lfloor U^{1/4}\rfloor+1}$.

Under the additional edge cap $UH/t$ of (1), delete triples $x,y,z$ witnessing more than $t^4/H^2$ exceptional ordered pairs per page. They form triangles. At termination apply (1) with the relaxed exception rule, $U'=U/b$, $H'=\log U'$ and $t'=t(H'/H)^{12}$. For $b$ bounded below, $t'\le(U')^{2/3}$ and $U'H'/t'\ge UH/t$ since $12\log(H'/H)\le12\log(1/b)/H$. Also $t'\ge(H')^{12}$, the allowed exception count only grows and a root pattern bad at $t'$ was bad at $t$ in this same remainder. Thus at least $(c-o(1))n/3$ disjoint witness triangles are necessary. All witnesses were present in the original graph by heredity of the induced root pattern and monotonicity of common-neighborhood independence. These packing consequences are mathematical deductions from the draft, not additional computational tests.

## Diagnostics

The exact arithmetic test runs on eight controls and 28 seeded graphs, each with and without a possible set of edges set aside. Priority-1 VM job `local_two_hit_links_1215` exited 0. It checked 1,262 nonempty edge links, 3,786 drift inequalities, 228 cleanup thresholds, 72 triangle hazard comparisons and 1,960 triple-count inequalities. The root classification included 433 one-edge pairs, 23 of them exceptional. SHA-256 of the checked script matched the workspace. These checks exercise the local inequalities, not the asymptotic integration or a formal proof.
