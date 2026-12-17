# Extending a global independent set in two-root intersections

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft, 15 December 2026. See the proof flow. The asymptotic arguments below are outside Lean and have not been independently reviewed.

## Result

Let $G$ have order $N$, mean degree $d$, independence number at most $t$ and at most $t$ common neighbors on each edge. Write $L=\log t$, $\ell=\log L$ and $N_0=t^3/(\sqrt8 L^{3/2})$. The resulting bound is
$$
 R(B_t,K_t)\le N_0\left[1+\frac1{2\sqrt{2L}}+
 \left(\frac14+\frac{3\gamma}4+o(1)\right)\frac{\ell}L\right],
 \qquad \gamma=\frac{(\sqrt2-1)^2}{8}. \tag{1}
$$
The coefficient of $\ell/L$ is about $0.2661$. At the same mean degree estimate, the extension alone saves $1/8$ in this coefficient. The leading term and the exponent remain unchanged. The proof uses the portfolio's [balanced discard estimate](balanced-cover.md#the-late-phase). A weaker version below uses only the earlier two-hit estimate for the degree step.

For each edge $e$ write $J_e$ for the graph induced on its common neighbors, $s_e=|J_e|$, and $B_q(J_e)$ for the number of **ordered distinct nonadjacent** pairs of pages with at least $q$ common neighbors in $J_e$. With $m=Nd/2>0$, put
$$
 (\beta,\kappa,b_q)=\frac1{mt^2}\sum_e(s_e^2,2e(J_e),B_q(J_e)).
$$
For $N\sim N_0$ and $q\ge L^3$ we obtain
$$
 \boxed{\quad 1-\beta+\kappa+b_q
 \ \le\ 1+\frac d{t^2}-\frac{d^3}{Nt^3}
 -\left(\frac14-o(1)\right)\frac{\ell}L .\quad} \tag{2}
$$
An additional disjoint charge for large ambient overlaps is possible. This bound is meaningful close to $N_0$. Below we give an example at the conjectured order illustrating why the estimate needed for the [exceptional-pair test](book-groups.md#a-test-below-the-upper-coefficient) cannot follow from the two caps alone uniformly in $N$.

## Two counts and their common budget

Take independent uniform roots $x,y$ with replacement, $H=G[N(x)\cap N(y)]$, $h=|H|$, $M=2e(H)$, and put $\mu_0=d^2/N$, $W=dt^2/N$. The [two-root identities](book-pairs.md#the-finite-comparison) give
$$
 \mathbb E h\ge\mu_0,\quad \mathbb E M=\beta W,\quad
 (\mathbb E h)^2\le\mathbb E h^2\le t\mathbb E(h+M),\quad
 d^3\le Nt(d+t^2).
$$
Throughout this section suppose $N\sim N_0$. The [two-hit degree bound](book-pairs.md#the-finite-comparison) gives $d\ge(2-o(1))NL/t$ by testing $U=(2-\epsilon)NL/t$ for each small fixed $\epsilon>0$. Thus $d\sim t^2/\sqrt{2L}$, $\mu_0\sim t\sqrt{2L}$, $W\sim2tL$ and $\mathbb E h\sim\mu_0$. In particular the degree variance is $o(d^2)$.

Form $H'$ by setting $H$ empty for repeated or adjacent roots, or when $h\ge tL^2$, and otherwise dropping every vertex of degree at least $q$ in $H$. Let $\mu'=\mathbb E |H'|$ and $M'=2e(H')$. Then
$$
 \mu'\ge\mu_0-\frac{d(1+t)}N-\frac{\mathbb E h^2}{tL^2}-\frac Wq
      \ge \mu_0(1-o(1/L)),\qquad
 \mathbb E M'\le W(\beta-\kappa-b_q). \tag{3}
$$
Indeed, adjacent roots account for exactly $\kappa W$ of the original twice-edge expectation. For distinct nonadjacent roots, the pair $x,y$ is counted at spine $ij$ precisely when $ij$ is an edge of $H$ of **codegree** at least $q$ in $H$. Both endpoints then have degree at least $q$. Such edges are all lost, even when the entire intersection is discarded. Both orientations of $ij$ are counted. The estimate also permits subtracting the normalized mass of the remaining edges of codegree below $q$ at distinct nonadjacent roots with $h\ge tL^2$.

In particular, if $N\ge N_0$ then
$$
 \mathbb E[M\,\mathbf1_{h\ge tL^2}]=O(W/\sqrt L). \tag{4}
$$
To see this, just discard the intersections with $h\ge tL^2$ and apply the random-order bound to the rest. The discarded mean order is at most $\mathbb E h^2/(tL^2)=o(\mu_0/L)$. After division by $W$ the lost mass is at most $1+d/t^2-d^3/(Nt^3)+o(1/L)$. Here $td/N\ge\log d-5\log\log d-O(1)=2L-O(\ell)$ by the two-hit bound at $U=d$, so $d^3/(Nt^3)\ge1-O(\ell/L)$. This proves (4) **before** any strengthening of the degree bound.

## A global independent set before the local choice

For a fixed induced subgraph $J$, we want to leave many independent choices in $J$ while selecting vertices anywhere in $G$. Put
$$
 X=\tfrac12\ell-2\log\ell,\quad p_0=e^{-X},\qquad
 f_p(k)=\int_0^p(1-u)^k\,du=\frac{1-(1-p)^{k+1}}{k+1}.
$$
We prove uniformly in $J$ that
$$
 t\ge (1-o(1))\frac{NX}d+\sum_{v\in J} f_{p_0}(d_J(v))
       -\frac{|J|(t+2)e^X}{d}. \tag{5}
$$
The cutoff in $f$ lets the random-order contribution survive thinning with a much smaller error than one gets by using only the new mean degree.

### Bounding the selection rates

Choose $\epsilon=o(1)$ slowly enough that $A=\{i:|d_i-d|\le\epsilon d\}$ has size $(1-o(1))N$. For **every** $v$, even outside $A$, we have $|N[v]\cap A|\le(1+o(1))d$. Indeed put $S=N(v)\cap A$, $s=|S|$, and intersect $S$ with the neighborhood of a uniform vertex $z$. The mean order lies between $s(1\pm\epsilon)d/N$ and the expected twice-edge count is at most $st^2/N$ since $\Delta(G[S])\le t$. Applying the independence bound on each intersection and averaging gives, for $s>0$,
$$
 s\le \frac{Nt((1+\epsilon)d+t^2)}{(1-\epsilon)^2d^2}\sim d .
$$

Choose $\eta=o(1)$ with $\eta\ge1/L$ large enough that $F=(1+2\eta)d$ satisfies $\max_v|N[v]\cap A|\le(1-\eta)F$. At time $x\in[0,X]$ let $D=F e^{-x}$, $R$ be the remaining vertices, and $k_v=|N[v]\cap A\cap R|$ for all original vertices. Select each $i\in A\cap R$ at rate $1/D$, deleting its closed neighborhood. Discard each $v\in R$ alone at rate $1-k_v/D$. At the first contact of any $k_v$ with $D$, stop selections and continue with singleton discards at rate one. The process has finitely many jumps. Every remaining vertex disappears at total rate one throughout. Two adjacent vertices disappear together at rate at most $(t+2)/D$.

Here is a bound on the probability of contact. For $S=N[v]\cap A\cap R$ of size $s$ before stopping, let moves of rates $\lambda_j$ delete $a_j$ members of $S$. Then
$$
 \sum_j\lambda_j a_j=s,\qquad
 \sum_j\lambda_j a_j^2
 \le s+\frac{t(\sum_{u\in S}d_u+2t e(G[S]))+4e(G[S])}{D}
 \le s+O(st^3/D). \tag{6}
$$
For the second estimate sum $|N(z)\cap S|^2\le t(|N(z)\cap S|+2e(G[N(z)\cap S]))$ over all $z$. This bounds the open-neighborhood simultaneous hits. In the off-diagonal sum closed neighborhoods add $4e(G[S])$. Finally $2e(G[S])\le s(t+2)$ since removing $v$ leaves a subset of its link.

Take $r=\lceil100L/\eta\rceil=O(L^2)$ and freeze every $(s/D)^r$ at the first contact. For $s\ge D/2$, (6) divided by $s^2$ is $t^{-1+o(1)}$. In the upper Taylor bound $(1-u)^r\le1-ru+\binom r2u^2$ the linear term cancels the growth of $D^{-r}$. The drift is thus at most the potential itself. Below $D/2$ the positive drift is at most $r2^{-r}$. Summing the expectations and integrating gives contact probability at most
$$
 Ne^X(e^{-100L}+Xr2^{-r})=o(t^{-10}).
$$
At contact at least one ratio equals one. Since $\mathbb E|A\cap R|=|A|e^{-x}$, the expected number selected is at least $|A|X/F-o(t^{-10})NXe^X/F=(1-o(1))NX/d$.

### Preserving the random-order contribution

At time $x$ put $p=e^{x-X}$. Track $\sum_{v\in J\cap R} f_p(k)$ where $k$ is the current degree of $v$ inside $J\cap R$. With separate rate-one removals the drift per vertex would be
$$
 p(1-p)^k-f_p(k)+k(f_p(k-1)-f_p(k))=0,
$$
with last term zero at $k=0$. The integral formula makes $f_p$ decreasing and convex in real $k\ge0$. Removing several neighbors together while retaining $v$ therefore gives at least the sum of the single-neighbor gains. Removing $v$ together with neighbors loses at most
$$
 \frac{t+2}D\, k(f_p(k-1)-f_p(k))\le \frac{t+2}D
$$
per unit time, by summing the joint rates over its neighbors. Integrate this loss. At $X$ we have $f_1(k)=1/(k+1)$, the probability that a vertex precedes all of its neighbors in a uniform ordering. These vertices are independent and extend every selected vertex because selections removed their closed neighborhoods. Applying the global cap proves (5).

### Averaging

Use (5) on $H'$ from (3), including the empty cases. Jensen over all surviving memberships gives a contribution at least $\mu'f_{p_0}(\mathbb E M'/\mu')$. By (3) and $\mu'^2\le t(\mu'+\mathbb E M')$, we have $\mu'\sim\mu_0$ and $\mathbb E M'/\mu'\sim\sqrt{2L}$. Hence the cutoff loses a relative $O(\exp(-c\ell^2))$, and the last error in (5) averages to $o(t/L)$. Since $NX/d\sim t\ell/(4L)$, we obtain
$$
 \mu'^2\le t\left(1-\left(\tfrac14-o(1)\right)\frac{\ell}L\right)
             (\mu'+\mathbb E M').
$$
Substitute the lower bound on $\mu'$ by monotonicity of $u^2/(u+a)$ for $u,a\ge0$, then the upper bound on $\mathbb E M'$. Dividing by $tW$ and using $d^3/(Nt^3)\to1$ yields (2).

### A weighted bound down to the typical degree

In fact let $r=\mu_0/t\sim\sqrt{2L}$ and $w_q=(1-r/(q+2))_+^2$. Then (2) holds with $w_q b_q$ in place of $b_q$ for **every** $q\ge0$. Thus at $N\ge N_0$ the same $O(t^2/\sqrt L)$ estimate for the average count holds already at $q=(1+\delta)\sqrt{2L}$ for any fixed $\delta>0$.

Keep every vertex of each intersection with distinct nonadjacent roots, setting the other intersections empty. Write $a=k+1$ for a closed degree in this graph and $c=-\log(1-p_0)$. Then
$$
 r^2 f_{p_0}(a-1)\ge 2r-a+\frac{(a-r)_+^2}{a}
                  -(2r+cr^2)e^{-cr}.
$$
For $a\ge r$ the first three terms on the right equal $r^2/a$, so the loss is at most $re^{-cr}$. For $a<r$ take the tangent of the convex left side at $r$. It is the tangent of $r^2/a$ minus the tangent of $r^2e^{-ca}/a$, the latter bounded above by $(2r+cr^2)e^{-cr}$ for $a\ge0$.

Each oriented edge of codegree at least $q$ has $a\ge q+2$ at its tail. Thus $(a-r)_+^2/a$ pays $w_q$ for each such outgoing edge, since the total outdegree is $a-1$. The tangent error summed over memberships in expectation is $o(W/L)$ because $cr\gg\ell$ with diverging ratio. With $\bar h$ the mean order after removing repeated and adjacent roots, (5) gives
$$
 r^2\big(t-(1-o(1))NX/d\big)
 \ge (2r-1)\bar h-W(\beta-\kappa)+Ww_qb_q-o(W/L).
$$
Here $\bar h\ge\mu_0-d(1+t)/N$. Substituting $r=\mu_0/t$ gives the weighted version. When $q\ge L^3$ the discount $1-w_q=o(1/L)$ is negligible. One may even charge every ordered nonadjacent pair of pages its own weight with $q$ equal to its actual common-neighbor count in the page graph.

## Mean degree from the large-overlap count

For $N\ge N_0$ on the above scale we claim
$$
 td/N\ \ge\ H-\gamma\log H-O(1),\qquad H=\log d . \tag{7}
$$
Here (4) replaces the triangle-free link estimate in the [survival argument](page-pair-survival.md#tracking-all-pairs-and-counting-surviving-books). We give the substitutions explicitly. This is a separate run of that process, with its own time, rates and stopping conditions.

Use [the process at two times](page-pair-survival.md#the-process-and-two-times) with $n=N$, $U=d$ and target $Y=H-\gamma\log H-C$ in place of its $X$. To distinguish quantities, denote its expected current order by $n_x$, degree target by $q_x$, and expected triangle count by $T(x)$. Use the [balanced late shift](balanced-cover.md#the-late-phase). Set
$$
 T_*=\frac{Ndt}6,\qquad \sigma=\tfrac12\log H,\qquad Q=t/\sqrt H.
$$
Use the early rates through the first time $\tau$ with $q_x=Q$. In that notation $P=1/q_x$, $z=6T/(n_xq_x^2)$, $s(0)=Y$, $v=s+100$, $\eta=v^{-4}$, $s'=-1+s(\eta-E)$ and $\rho=(\log P)'=D+b+E-\eta$. The early $D=1+a$ has $0\le a\le\sqrt E$ and $b=P+H^{10}z$. The [scalar estimates](book-cover.md#common-setup) use $\int E=O(\log H)$, $\int(b+s\eta)=O(1)$, and $\rho\ge1-\eta$ in this phase. They apply up to the prescribed stops because $Y\sim H$, $Q\gg H^{30}$ and the stopping thresholds are unchanged. Before $\sigma$ we have $P\le t^{-2+o(1)}$ so the switch cannot occur. The initial codegree bound $t$ persists by deletion. Every triangle disappears at rate at least $3-3tP$, hence $T(x)=O(T_*e^{-3x})$ up to $\sigma$. This excludes the early $z=H^{-30}$ stop there since $z(0)\le t/d$ and the logarithmic rates are bounded.

Suppose $\sigma$ is reached. For an original edge $ij$ and ordered distinct pages $x,y$, their four vertices disappear as a set at rate at least
$$
 4-\min(1,h_{xy}P)-5(t+2)P,\qquad h_{xy}=|N(x)\cap N(y)|
$$
where disappearance means loss of any one. Indeed use open-neighborhood hits and singleton discards, as in [the four-vertex hazard](page-pair-survival.md#tracking-all-pairs-and-counting-surviving-books). The two page hazards combine to at least $\max(1,2-h_{xy}P)$, and the other five overlaps have the edge cap. For $h_{xy}<tL^2$, integrating the minimum costs at most $\sigma tL^2 t^{-2+o(1)}=o(1)$. Thus survival is $O(e^{-4\sigma})$. For larger $h_{xy}$ use $O(e^{-3\sigma})$. By (4) the latter group contains at most $O(N^2W/\sqrt L)=O(tT_*/\sqrt L)$ ordered books, and the total is at most $3tT_*$. Adding the diagonal $3T(\sigma)$ proves
$$
 \mathbb E\sum_{ij\text{ surviving edge}} c_{ij}(\sigma)^2
 \le O(Q T_*e^{-3\sigma}). \tag{8}
$$
Here $c_{ij}(\sigma)$ counts surviving common neighbors. No control of individual nonedge trajectories is needed.

Label each surviving triangle with the maximum of its three codegrees at $\sigma$. Their sum is bounded by the square sum in (8), and each label is at most $t$. The [weighted triangle comparison](page-pair-survival.md#from-the-second-moment-to-the-later-switch) applies with this $Q$ since the maximum weight is $O(1+t/Q)=O(\sqrt H)$, within the allowance for the $H^{10}$ discard rate. Its initial weighted total is $O(T_*e^{-3\sigma})$ in expectation. It decays at relative rate at least $3-2H^{-2}-\eta$. Using $-n_x'/n_x=D+b$ and $-q_x'/q_x=\rho$ gives
$$
 z(x)\le O(1)\frac td\exp\left(\int_0^x(3a+2E)\right)
       \le\exp(-L+o(L)),\quad \sigma\le x\le\tau .
$$
This excludes early contact. If the switch is reached, $\tau\le H-\log Q+O(1)\le 3Y/4$. Multiply the last bound by $1=QP(\tau)=Qe^{-H}\exp\int_0^\tau\rho$. The prefactor $Qt/d$ is bounded, and the exponent after $-H$ is at most $\int_0^\tau(1+5\sqrt E+4E)+O(1)$. The [prefix estimate](book-cover.md#common-setup) bounds this by $Y-s(\tau)+O(1)$. Direct integration of $\rho$ gives the same bound for $P$. Therefore
$$
 \max(P(\tau),z(\tau))\le O(1)e^{-H+Y-s(\tau)}.
$$
From here the [balanced cover calculation](balanced-cover.md#both-stopping-quantities) applies verbatim. Its two growth rates are bounded by $1+\lambda\sqrt E+O(E+b)$ with $\lambda^2/4=\gamma$. Integration gives $\max(P,z)\le O(1)e^{-C-s}v^{-\gamma}$. Choose fixed $C$ sufficiently large to preclude either late stop. Reaching $s=0$ pays for $NY/d$ independent selections in expectation. This proves (7). None of the clique-specific inputs to the earlier page count enters this application.

## Expansion

By the earlier leading bound it suffices to treat avoiding sequences with $N=N_0(1+w)$ and $w\ge0$ tending to zero. Suppose $td/N\ge 2L-a\ell-O(1)$. By (2), using $1-\beta+\kappa+b_q\ge0$, substitute $d_0=(N/t)(2L-a\ell-O(1))$ for $d$ since $d^3/(Nt^3)-d/t^2$ is increasing there. This gives
$$
 (1+w)^2\left(1-\frac{3a}2\frac{\ell}L+O(1/L)\right)
 \le 1+\frac{1+w}{\sqrt{2L}}-\left(\frac14-o(1)\right)\frac{\ell}L .
$$
First $w=O(1/\sqrt L)$, then $w\le 1/(2\sqrt{2L})+(3a/4-1/8+o(1))\ell/L$. Use $H=2L-\ell/2+O(1)$ in (7) to get $a=1/2+\gamma$, proving (1) after absorbing rounding. Using just the earlier two-hit bound with $a=11/2$ instead gives coefficient $4$ in place of $33/8$. Neither version suppresses the $1/\sqrt L$ term from the order summand in the random-order inequality.

## A construction with many exceptional pairs at every edge

Fix $0<c<1/16$. For all sufficiently large $t$ there is a graph on $N=\lfloor ct^3/L^2\rfloor$ vertices with $\alpha<t$, every pair of distinct vertices having fewer than $t$ common neighbors, and
$$
 B_{\lfloor\delta t\rfloor}(J_e)\ge \tfrac12\lfloor\delta t\rfloor^2
 \qquad\text{for every edge }e
$$
for some constant $\delta>0$ depending on $c$. In particular this holds at the smaller threshold $t\exp(-L^{3/4})$ as well.

Choose $a>4$ with $ca^2<1$, then $\epsilon,\delta>0$ so small that $(1+\epsilon)^3ca^2+28\delta<1$. Put $r=\lfloor\delta t\rfloor$. In each of $b$ independent blocks sample four disjoint parts of size $r$ uniformly and add all cross edges. Take their union, where
$$
 p=\frac{12r^2}{N(N-1)},\qquad b=\left\lceil\frac{aL}{tp}\right\rceil.
$$
Here $p$ is the probability of any specified edge in one block.

* **Independence.** For a fixed $t$-set the chance of seeing an edge in a block is at least $\binom t2p(1-O(tr/N))$. Count the disjoint events of exactly two members being sampled and placed in different parts. Since $tr/N=o(1)$, the expected number of independent $t$-sets is at most $\exp((2-a/2+o(1))tL)=o(1)$.
* **Codegrees.** With high probability every vertex occurs in at most $(1+\epsilon/2)4rb/N$ blocks by Chernoff, as the mean is $\Theta(t/L)$. Also every pair occurs together in at most seven blocks by a union bound of order $N^2 O((L/t)^8)=o(1)$. For distinct $x,y$ expose the block memberships of just these two vertices, including their parts. Shared blocks contribute at most $28r$ vertices in total. In the blocks containing $x$ alone, the number of slots opposite $x$ is at most $K=(1+\epsilon)aNL/t$ on the stated membership bound, and likewise for $y$. Reveal the union of the opposite slots for $x$. Among opposite slots for $y$ each successive draw hits that union with conditional probability at most $K/(N-2-4r)$. Thus the number of hits is dominated by a binomial variable with $\lceil K\rceil$ trials and that success probability. Its mean is at most $(1+\epsilon)^3ca^2t$ eventually. The probability of reaching $t-28r$ is exponentially small in $t$. This argument conditions only on the two vertices' memberships satisfying the bounds, so the union bound over pairs is valid.
* **Nonedges on pages.** In a fixed block condition on its parts and take $u$ in one part $S$. In all other blocks expose only the memberships and parts of $u$. Under its membership bound there are at most $K$ opposite slots. Each successive draw hits $S$ with conditional probability at most $2r/N$. The binomial upper bound has mean $O(L)$, so with high probability every such $u$ has fewer than $r/4$ neighbors in its part, by a union bound over polynomially many choices. Each edge belongs to some block. Its two unused parts $S,T$ are both in $J_e$ and complete to one another. There are at least $r(r-1-r/4)\ge r^2/2$ ordered nonedges inside $S$, each with all of $T$ as common neighbors in $J_e$.

The three properties therefore hold simultaneously. This example does not address sequences with $NL^2/t^3\to\infty$. In particular it does not refute the possibility that a stronger global argument controls the exceptional count on precisely those sequences.

## Checks and remaining gap

The exact diagnostic ran as jobs `book_extension_1215` and `book_extension_weight_1215`, exit code zero. Eight controls and 32 seeded graphs gave 120 recounts with 9,000 charged incidences, 2,346 second-moment checks and 5,022 vertex drift checks. The second pass also checked 4,692 tangent bounds (using $c\le 2p$ for the two interior cutoffs and exact equality to the reciprocal at $p=1$) and 8,289 weighted incidence bounds. The uncorrected drift was negative on 4,238 checks, so the joint-deletion error in (5) matters. These test finite identities only. They do not certify the continuous argument or asymptotics.

For $N\ge N_0$, (2) by itself gives average exceptional count $O(t^2/\sqrt L)$ at the proposed threshold. The $7/4$ test asks for $O(t/\sqrt L)$ on a positive fraction, and needs it below $N_0$ too. Estimate (4) includes every pair of ambient overlap at least $t\exp(3L^{3/4})$ arising in the dense alternative of the [path argument](book-paths.md). But it still allows the same large number of incidences. The exponent gap remains open.
