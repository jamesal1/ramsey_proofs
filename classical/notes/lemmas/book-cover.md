# Books and a minimum triangle cover

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

15 December 2026. Mathematical draft, without independent review or Lean verification. This develops the [adaptive calculation](adaptive-degree.md) and uses the [two-hit inequality](two-hit.md#two-random-hits). The earlier finite proof remains the machine-checked benchmark. See the proof flow.

## Statement and Ramsey consequence

Put $L=\log t$, $H=\log U$ and fix $c\ge2$. Consider a graph of order $n>0$, average degree at most $U$, independence number at most $t$, and edge codegrees at most $B_0=UH/t$. Assume $3L/2\le H\le cL$. The claim of this draft for large $t$ is
$$
 \alpha\ge\frac nU\left(H-(1+\xi)\log H-O_c(1)\right),
 \qquad \xi=\frac{(\sqrt2-1)^2}{4}. \tag{1}
$$
The bound has no clique hypothesis. Controlling the average over triangles saves the two log units from the moving codegree cap. The cover and the new discard rates replace the remaining scalar loss of one log unit by $\xi$.

For the [Ramsey induction](adaptive-degree.md#claim-and-applications), let $U_1=t$, $U_{j+1}=tU_j/D_j$, $D_1=L-4$. For each fixed $j\ge2$, a $K_{j+2}$-free graph with $\alpha<t$ has degree at most $U_j$ and edge codegrees at most $U_{j-1}$ by the previous rows. We have $H_j=\log U_j=jL-(j-1)\log L+O_j(1)$ and $tU_{j-1}/U_j=D_{j-1}\le H_j$. Thus (1) allows
$$
 D_j=jL-(j+\xi)\log L-C_j
$$
for sufficiently large fixed constants. For $m=k-2\ge2$ fixed, taking the ceiling of $U_{m+1}$ and expanding the finite product gives
$$
 R(k,t)\le\frac{t^{m+1}}{m!L^m}
 \left(1+B_k\frac{\log L}{L}+O_k(1/L)\right),\qquad
 B_k=m-1+\xi\sum_{j=2}^m\frac1j.
$$
In particular $B_4=1+\xi/2$ and $B_5=2+5\xi/6$. The leading coefficients are unchanged. The constants depend on the fixed row.

## Common setup

Use the finite-state law from [the adaptive argument](adaptive-degree.md#remaining-reward-and-degree-excess). Write $N,M,T$ for expected remaining order, twice expected edges, and expected triangles. Brackets denote expected vertex sums divided by $N$. In each outcome $R_i$ is twice the number of triangles through vertex $i$, and $c_e$ is the current codegree on edge $e$. Start $F=U$ and $s=X=H-(1+\xi)\log H-C$, where $C$ is fixed sufficiently large in terms of $c$. At time $x$ put
$$
 q=FN/n,\quad P=1/q,\quad y=M/(Nq),\quad z=6T/(Nq^2),\quad
 v=s+100,\quad \eta=v^{-4},\quad r_i=d_i/q.
$$
Select each vertex at rate $1/q$ and remove its closed neighborhood. Discard it alone at rate $h(r_i)+K R_i/q^2$. Put
$$
 D=\langle r+h(r)\rangle,\quad b=P+Kz,\quad
 E=\min\{1,\,2\langle(r-1)(r+h(r)-1)\rangle\}.
$$
Run $F'/F=\eta-E$ and $s'=-1+s(\eta-E)$. The two sets of rates are
$$
\begin{array}{c|cc}
 & h(r)& K\\ \hline
 q>t & (1-r)_+ &H^{10}\\
 q\le t &\max\{0,(1-r)/2,3/4-r\}&8192.
\end{array}
$$
In either case $0\le E\le1$. Let $\tau$ be the first time $q=t$. Stop at $s=0$, at $z=H^{-30}$ before the switch or at $\max(P,z)=v^{-10}$ afterwards. The initial $z$ is at most $H/t$. At the switch $P=1/t$ and the early tolerance for $z$ is smaller than the late one for large $H$.

The vertex and edge loss identities give
$$
 -N'/N=D+b,\qquad \rho=(\log P)'=D+b+E-\eta,
$$
$$
 y'\le -2\langle r(r+h(r))\rangle+z+2y(D+b)+y(E-\eta).
$$
At $y=1$ the right hand side is at most $z+2b-\eta<0$ by the two stopping tolerances. Hence $y\le1$, $3/4\le D\le 2$ and $1/2<\rho<4$. The switch is unique. Each phase is a locally Lipschitz finite probability evolution until a stop, with $N,F$ positive by their bounded logarithmic derivatives. The selected set is independent. Its expected growth is $n/F$ and $(s/F)'=-1/F$, so reaching $s=0$ suffices.

We use the following scalar facts on any interval $[u,x]$ before stopping. Write integrals in the time variable, suppressing its differential.
$$
 x\le X+O(1),\quad \int_0^x(b+v^{-2}+s\eta)=O(1),\quad
 \int_u^x\frac1v\le\log\frac{v(u)}{v(x)}+O(1).
$$
These follow from $-s'\ge1-v^{-3}$. Also $\int E=O(\log H)$ by integrating $E=-s'/s-1/s+\eta$ while $s\ge1$. For fixed $p,d\ge0$,
$$
 \int_u^x(1+p\sqrt E+dE)
 \le s(u)-s(x)+\frac{p^2}{4}\log\frac{v(u)}{v(x)}+O_{p,d}(1). \tag{2}
$$
Subtract $-s'$ from the integrand. For $s\ge 2d+1$ the remainder is at most $s\eta+p^2/[4(s-d)]$ by completing the square. Replace $1/(s-d)$ by $1/v+O_d(v^{-2})$. Bounded $s$ costs a constant.

On a prefix $[0,u]$ with $u\le(1-\delta)X$ for fixed $\delta>0$, the logarithmic term in (2) can be absorbed in $O_{p,d,\delta}(1)$. This follows directly if $s(u)\ge\delta X/2$. Otherwise $\int_0^u sE\ge\delta X/2$. Keep half of the negative term $-sE$ when completing the square, leaving $O_{p,d}(\log H)$ to be absorbed by the other half.

## First phase, counting pairs of pages

Here $D=1+a$ with $a=\langle(r-1)_+\rangle\le\sqrt E$, by Jensen and $y\le1$. Consequently $\log P=-H+x+o(H)$ uniformly, since $\int\sqrt E=O(\sqrt{H\log H})$. Define
$$
 \sigma=(\log(B_0/t))_+,\quad
 B(x)=10^8\max\{B_0 e^{-x},tH^2\},\qquad
 T_*=\frac{nU^2 H}{6t}.
$$
Then $T(0)\le T_*$. When $\sigma=0$, $B_0\le t$, so the initial book bound $\sum_e c_e^2\le 3tT(0)$ suffices and all paths are good at labeling. Otherwise $P\le t^{-2+o(1)}$ up to $\sigma$ or the first stop. In particular the switch cannot precede $\sigma$. For this positive-length interval the [two-hit crossing proof](adaptive-degree.md#codegrees-and-triangles) is unchanged. Each vertex disappears at rate at least one, and $BP\le t^{-1+o(1)}$ using the formula for $\log P$ on the moving part and $P\le t^{-2+o(1)}$ on the constant part. The earlier proof uses the moving-part estimate, the lower bound on the vertex rate, the independence cap and $n\le t(U+1)\le e^{2H}$. After the barrier becomes constant counts cannot increase. Thus the probability of a bad path is at most $e^{-40H}$.

Let $W=\mathbb E\sum_{e} c_e^2$, summing over current unordered edges. A common neighbor is a page of the book based at $e$. For a good outcome and a fixed edge of codegree $l>0$, let $A_1,A_2$ be the sums of jump rates times, respectively, the number of pages removed and its square. Count pages deleted even when the edge itself dies. By the [two-hit inequality](two-hit.md#two-random-hits),
$$
 A_1\ge l,\qquad A_2\le l A_1\min\{1,\sqrt{t/l}+t^{1/4}\sqrt{(B+2)P}\}.
$$
The edge dies at rate at least $2-BP$. If it survives, losing $j$ pages reduces the square by $2lj-j^2$. Adding the two losses overcounts joint jumps by at most $2l$ times the number of pages deleted on them. For each page, simultaneous removal with either endpoint has rate at most $2(B+2)P$ by the two adjacent codegree bounds. Single discards make no joint contribution. Thus the total rate of decrease of this summand is at least
$$
 (2-BP)l^2+2l A_1-A_2-4l^2(B+2)P
 \ \ge\ (4-\omega)l^2-\sqrt t\,l^{3/2},
$$
where $\omega=t^{-1/5}$ suffices for large $t$.

On bad paths use nonincrease. Since $\sum_e c_e=3\,\#K_3$ and $\sum_e c_e^2\le n^4$, Cauchy and the three-vertex loss bound give
$$
 T'\le-(3-3BP)T+e^{-25H},\qquad
 W'\le-(4-\omega)W+\sqrt{3tTW}+e^{-25H}.
$$
In particular $T\le O(1)T_* e^{-3x}$. For $w=e^{3x}W/T_*$ we get $w'\le-(1-\omega)w+O(\sqrt{tw})+1$. Applying the integrating factor to $\sqrt{1+w}$ gives
$$
 w(x)\le O(1)(B_0e^{-x}+t)
$$
since $w(0)\le3B_0$ and $\omega H=o(1)$. At $\sigma$, therefore, $W\le O(1)tT_* e^{-3\sigma}$. This estimate concerns the sum over surviving edges. Counting common-neighborhood sizes after endpoint death would lose the factor from survival of the edge.

## Carrying the average to the switch

The remaining interval to $\tau$ is long enough for a worst-case codegree bound to lose two logs. On each good outcome at $\sigma$, label each triangle by the maximum $l$ of its three codegrees at that time. Keep this label until the triangle dies. Then $l\le10^8 tH^2$ and $\sum l\le\sum_e c_e^2$ at labeling. For $\sigma\le x\le\tau$ use the deterministic weight
$$
 f_l(x)=\exp\{g(3l/t)-g(3lP(x))\},\qquad
 g(u)=\begin{cases}u&0\le u\le1,\\1+\log u&u\ge1.\end{cases}
$$
It satisfies $1\le f_l\le O(1)(1+l/t)\le O(H^2)$ and $-(\log f_l)'=\rho\min(3lP,1)$. At labeling, the expected weighted triangle count on good outcomes is $O(T_*e^{-3\sigma})$ by the book bound.

Write $\epsilon=H^{-2}$. The disappearance rate of each triangle is at least $3-3lP$. Ignoring the $K$ term, it is also at least $2-2\epsilon$ whenever at most one edge has codegree above $\epsilon q$. Indeed one endpoint pays for the largest overlap. The remaining triangles number at most $\sum_i R_i^2/(2\epsilon^2q^2)$ by counting pairs of heavy incident edges. Their weighted shortfall against $3-\min(3lP,1)-2\epsilon$ is at most three times this bound times $\max f_l$. The weighted loss from the extra discard is at least $K\sum_i R_i^2/(2q^2)$, which covers it since $K=H^{10}$. All triangles on each good path are labeled, so using all of this last sum is valid.

As $\rho\ge1-\eta$ before the switch, the weight derivative pays for $\min(3lP,1)$ up to $\eta$. The expected weighted count on paths good at $\sigma$ decreases at rate at least $3-2\epsilon-\eta$ times itself. The omitted bad paths contribute at most $n^3e^{-40H}$. Integrating and combining with the earlier estimate gives
$$
 T(x)\le O(1)T_*e^{-3x},\qquad
 z(x)\le O(1)(H/t)\exp\left(\int_0^x(3a+2E)\right)
 \quad (x\le\tau). \tag{3}
$$
The second estimate follows by differentiating $\log(Nq^2)$ and using $\int b=O(1)$. It is at most $\exp(-L+o(H))$, excluding the early stop. All arguments to this point apply to a truncated interval if a stop occurs first.

At $\tau$, $1=tP(\tau)=(t/U)\exp\int_0^\tau(1+a+b+E-\eta)$. This gives $\tau\le H-L+O(1)\le(1-1/(2c))X$ for large $H$. Multiplying (3) by this identity and using the prefix form of (2) with $p=4,d=3$ yields
$$
 z(\tau)\le O_c(1) H e^{-H+X-s(\tau)}. \tag{4}
$$
The same upper bound holds for $P(\tau)$ by applying the prefix estimate to its logarithmic derivative alone. If $s=0$ is reached before the switch, the proof is already complete.

## A minimum cover after the switch

In each current graph choose a subset $J$ of its edges minimizing
$$
 \Phi_q=\min_J\left(\#\{\text{triangles meeting no edge of }J\}
       +\sum_{e\in J}\frac1{32}\max(q,c_e/8)\right).
$$
This is an analytical potential. No optimization is needed to run the process. If $T_G$ denotes the triangle count in that graph then
$$
 T_G/256\le\Phi_q\le T_G.
$$
Indeed each chosen edge covers at most $c_e$ triangles and the empty choice is allowed. Every chosen edge has $c_e\ge q/32$ by removing it from the cover. An unchosen edge lies in at most $\max(q,c_e/8)/32$ uncovered triangles by adding it.

For a jump, retain the old chosen edges whose endpoints survive. No new uncovered triangle is created, since a surviving triangle keeps every edge. Codegrees only decrease. At fixed graph use the same old optimizer for an upper right derivative as $q$ decreases. These comparisons apply to the expectation by the finite forward equation, or almost everywhere since each minimum is locally Lipschitz in $q$.

* **Chosen edges.** The hazard of $ij$ is at least $\max(r_i,r_j)+h(r_i)+h(r_j)\ge1$, using $h(r)\ge(1-r)/2$. If $c_e<8q$, its price also decreases at relative rate $\rho$. If $c_e\ge8q$, the hazard is at least $8>1+\rho$ even without differentiating its price. This also handles equality.
* **Uncovered triangles.** Each has hazard at least $2+1/16$. If all overlaps are at most $q/16$, use $3(3/4)-3/16$. If an overlap is at least $8q$, one endpoint already suffices. Otherwise an edge with $q/16<c_e<8q$ lies in at most $q/32$ uncovered triangles. More than $q/32$ pages are covered by another edge incident to one of the two endpoints. At least one endpoint $i$ has more than $q/64$ distinct chosen edges, each of codegree at least $q/32$. Then $R_i\ge q^2/2048$ and its extra discard alone has rate at least four.

It follows for $Z=6\mathbb E\Phi_q/(Nq^2)$ that $z/256\le Z\le z$ and
$$
 Z'\le\big(D+b+2\rho-\min(1+\rho,2+1/16)\big)Z. \tag{5}
$$
The use of a minimum is important. Independently marking every large book could charge a single page several times at the instant the price changes.

## Paying for the reduced discard rates

We claim
$$
 2(D-1)\le(\sqrt2-1)\sqrt E+O(E). \tag{6}
$$
For $E=1$ this follows from $D\le2$. Otherwise put $u=(r-1)_+$, $w=(1-r)_+$ and $l=\min(w/2,1/4)$. Then $r+h(r)=1+u-l$, $\langle w\rangle\ge\langle u\rangle$, and $E=2\langle u^2+wl\rangle$. When $w>1/2$, we have $w\le4wl$ and hence the contribution of this range to $\langle w\rangle$ is $O(E)$. Thus
$$
 D-1\le\tfrac12\langle u\rangle+O(E),\qquad
 \sqrt{E/2}\ge\langle u+\sqrt{wl}\rangle
 \ge(1+1/\sqrt2)\langle u\rangle-O(E).
$$
This proves (6). In particular $(\rho-1-1/16)_+\le O(E)+b$ by bounding $(C_1\sqrt E-1/16)_+$ by a constant times $E$. Substitute in (5) to get
$$
 Z'\le\big(1+(\sqrt2-1)\sqrt E+O(E)+O(b)\big)Z .
$$
The same coefficient bounds $P'/P$. Apply (2) to both, with $p=\sqrt2-1$. Using (4) and $v(\tau)=O(H)$ gives
$$
 \max(z,P)\le O_c(1)H e^{-H+X-s}
 \left(\frac{v(\tau)}v\right)^\xi
 \le O_c(1)e^{-C-s}v^{-\xi}.
$$
The constants are independent of the fixed $C$ for sufficiently large $H$. Choosing $C$ large excludes both late contacts since $(s+100)^{10-\xi}e^{-s}$ is bounded for $s\ge0$. This completes the draft derivation of (1).

## Checks and limits of this argument

The exact diagnostic evaluates the minimum cover afresh after each possible deletion. It also computes the active slopes at ties, taking the largest left slope as $q$ decreases. Priority-1 job `bookcover_check_1215` exited 0 on 15 December 2026. The sample used eight controls and 32 seeded random graphs, each at nine values of $q$. Of these 360 inputs, 270 had triangles and 40 had tied optimizers with different slopes. Testing the two endpoints and the breakpoint of the piecewise linear drift inequality in $\rho$ gave 1,080 passes. This checks the local cover inequality underlying (5) on those inputs. The time evolution, the earlier book estimate and the asymptotic deductions remain mathematical arguments.

* If the edge codegree bound is already $t$, then up to $q=t$ integrating $3tP$ costs $O(1)$ since $\rho\ge1/2$. This gives (3) directly, bypassing all the book and weighted estimates before the switch. The four-clique case uses this shorter proof.
* For a triangle-free remainder the cover is empty and (5) holds with both sides zero. For a book with $l$ independent pages and one spine, the spine endpoint degrees are $l+1$ and its codegree is $l$. At $q=l+1$ the selection hazard of the spine is $1+1/q$ and its extra discard hazard is $4Kl/q^2$. Thus a uniform fixed gain over one in the late edge hazard fails even in a four-clique-free graph. This example does not saturate the full Ramsey inequalities.
* The scalar coefficient in (6) is approached by a mean-one two-point degree law with positive deviation $u_0$ and negative deviation $\sqrt2 u_0$, in proportions making the mean deviation zero. Then both $u+\sqrt{wl}$ values equal $u_0$. This tests the scalar relaxation only. A further improvement could couple the degrees actually seen on chosen edges to this distribution. A strict leading gain needs additional information beyond reducing the loss in (1).
