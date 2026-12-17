# Two random deletion moves and a uniform factorial bound

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


The [Lean proof](../../../off-diagonal/README.md) verifies the product bound, the growing-clique asymptotic, the quantitative bound at five and the independence estimate below using a finite sequence of probability updates. This note, first drafted on 14 December 2026, presents a separate continuous-time argument. The leading upper coefficient at five remains $1/6$.

Write $L=\log t$, $m=k-2$. Uniformly for integers $1\le m\le t^{1/20}$ and sufficiently large $t$, the claim is
$$
 R(m+2,t)\le
 \left\lceil\frac{t^{m+1}}
 {m!\prod_{j=1}^m(L-(1+5/j)\log(jL))}\right\rceil. \tag{1}
$$
Consequently the multiplicative error relative to $t^{m+1}/(m!L^m)$ tends to zero throughout $m=o(L/\log L)$. Keeping the row losses separately at five gives
$$
 R(5,t)\le\frac{t^4}{6 L^3}
 \left(1+\frac{13}{3}\frac{\log L}{L}+O(1/L)\right). \tag{2}
$$
The $13/3$ is an upper estimate on the correction. No sharpness is claimed. For $t\ge\exp(\exp 5000)$ the finite proof permits $1000/L$ in place of the $O(1/L)$ in (2).

The [previous thinning proof](clique-thinning.md) used higher clique intersections to control the second moment of a hit. We can instead intersect two independently sampled deletion moves. Every edge has small probability of lying in both. The independence cap then controls the intersection size. A second change chooses a target proportional to expected order, giving an exact expression for selections and a useful quadratic potential.

## Independence estimate

Suppose a nonempty graph $G$ has $\alpha(G)\le t$, average degree at most $U$ and maximum edge codegree at most $UH/t$. Write $H=\log U$. For sufficiently large $t$ suppose
$$
 3L/2\le H\le t^{1/12}.
$$
No clique hypothesis is needed. We prove
$$
 \alpha(G)\ \ge\ \frac nU(H-5\log H-O(1)) \tag{3}
$$
with an absolute constant. The finite proof gives $H-5\log H-1010$ in (3) when $\log H\ge 5000$ under the displayed range. The random-order bound gives $n\le t(U+1)\le e^{2H}$.

### Target and clock

Let $F=U(1+1/H)$, $X=H-5\log H-C_0$ for a sufficiently large absolute constant $C_0$. At clock $x\in[0,X]$ write $N,M,T$ for expected remaining order, twice the expected edge count and the expected triangle count. Angle brackets denote expected sums over remaining vertices divided by $N$. Use
$$
 D=FN/n,\quad w=\log(n/N)-x,\quad y=M/(ND),\quad z=6T/(ND^2).
$$
Set $\epsilon=(2+X-x)^{-2}$ and $K=2/\epsilon^2$. For each current vertex of degree $d_i$ in $R_i/2$ triangles, use the following rates per unit $x$.

* At rate $1/D$ select the vertex and remove its closed neighborhood.
* At rate $h_i/D$ discard that vertex alone, where $h_i=(D-d_i)_++K R_i/D$.

Only one move occurs at a jump. This is a finite-state forward equation with deterministic time-dependent rates evaluated on the current law. On $N>0$ the vector field is locally Lipschitz and preserves probability. One can include the selected vertices in the state. Stop at $X$ or when $w=W=\tfrac12\log(4H)$, whichever comes first. On this interval $N\ge n e^{-X-W}>0$, so the law continues to the stop. The selected set is independent. Its expected growth rate is exactly $N/D=n/F$.

### The quadratic potential

The vertex loss is $-N'=N(1+\langle d+h\rangle)/D$, hence
$$
 w'=1/D+\langle(d-D)_+\rangle/D+Kz\ge0 .
$$
For an edge $ij$ the union of the two closed neighborhoods has order $d_i+d_j-c_{ij}$ for open codegree $c_{ij}$. Summing gives
$$
 M'=N(-2\langle d^2+dh\rangle+6T/N)/D .
$$
Put $J=(1-y)e^{-2w}=e^{2x}[(N/n)^2-M/(nF)]$. Differentiating, using $d+h=D+(d-D)_++KR/D$, gives
$$
 e^{2w}J'=
 \frac{2\langle(d-D)_+^2\rangle}{D^2}
 -\frac2D-z+\frac{2K\langle(d-D)R\rangle}{D^3}
 \ge -\frac2D-(1+2K)z . \tag{4}
$$
Initially $J\ge1/(H+1)$. At a $w$ stop it would be at most $1/(4H)$ since $y\ge0$. The degree error in (4) costs at most $2e^X/F$ after multiplying by $e^{-2w}$ and integrating. It remains to bound the triangle error.

### Two random hits

Work in one current graph with edge codegrees at most $B$. Let $S$ be any nonempty set of $s$ current vertices. List moves by their deleted sets $P_i$ and rates $\lambda_i/D$, allowing repetitions. Put
$$
 a_i=|S\cap P_i|,\qquad R_*=\sum_i\lambda_i a_i\ge sD,\qquad
 \theta=\frac{\sum_i\lambda_i a_i^2}{sR_*}.
$$
The lower bound uses $1+d_v+h_v\ge D$ for each $v\in S$. Sample two independent moves with probabilities $\lambda_i a_i/R_*$. Let $Z$ count the vertices of $S$ in both deleted sets. A single sampled move hits $s\theta$ vertices of $S$ in expectation, so Cauchy gives $\mathbb E Z\ge s\theta^2$.

An edge lies in at most $B+2$ selection neighborhoods. Discards hit no edge. Its probability of inclusion in one sample is at most $s(B+2)/R_*\le(B+2)/D$. Apply $Z^2\le t(Z+2e)$ to the intersection, where $e$ counts its edges. This follows from the random-order bound, including the empty case. Thus
$$
 (\mathbb E Z)^2\le t\mathbb E Z+ts^2((B+2)/D)^2,\qquad
 \boxed{\ \theta\le \sqrt{t/s}+t^{1/4}\sqrt{(B+2)/D}.\ } \tag{5}
$$
This holds for arbitrary $S$, with no degree bound inside $S$.

### Keeping the edge cap until the final interval

Take $C=10^8$ and
$$
 X_0=(H-2L-\log H)_+,\qquad B(x)=C (UH/t)\exp(-\min(x,X_0)).
$$
Thus $B(X_0)\le CtH^2$. If $X_0=0$ the initial bound suffices for all times. Otherwise $X_0<X$ for large $t$ and $B(x)=CtH^2 e^{X_0-x}$ up to $X_0$.

For every original edge count the current vertices of its original common neighborhood, even if its endpoints disappear. Stop these auxiliary counts and their denominators together at the first time any count reaches $B(x)$, or at $X_0$ or the deterministic stop, whichever comes first. The graph process itself continues to its deterministic stop. Before this first crossing, all current edge codegrees are at most $B(x)$.

Put $r=\lceil100H\rceil$. For an individual count $s\ge B(x)/2$ before stopping the auxiliary process, (5) gives
$$
 \theta\le u(x)=\frac{\sqrt{2/C}}{H}e^{-(X_0-x)/2}
          +O_C(H^{3/4}t^{-1/4}),
$$
since $D=F e^{-x-w}$ and $e^w\le2\sqrt H$. Uniformly, $r u(x)<1$ and $r\int_0^{X_0}u(x)\,dx<1/10$ for large $t$. Indeed the integrated contribution of the second term after multiplication by $r$ is $O_C(H^{11/4}t^{-1/4})=o(1)$.

A move hitting $a_i$ vertices reduces $s$ by exactly $a_i$. Taylor's inequality bounds the jump drift of $s^r$ above by
$$
 -r s^{r-1}(R_*/D)\left(1-\tfrac{r-1}{2}\theta\right)
 \le -r s^r\left(1-\tfrac{r-1}{2}u(x)\right).
$$
Consequently the drift of $V=(s/B)^r$ is at most $r^2 u(x)V/2$. When $s<B/2$ the count cannot increase, so the drift is at most $r2^{-r}$ from the shrinking denominator alone. Frozen ratios have zero drift. Integration of the stopped expectation gives
$$
 \mathbb E V_{\rm end}\le(C^{-r}+rH2^{-r})e^{r/20}.
$$
The first crossing is continuous in the ratio from below because jumps only decrease counts. On a crossing one frozen ratio is at least one. Summation over at most $e^{4H}$ original edges gives crossing probability at most $e^{-40H}$ for large $t$. After $X_0$ the cap is constant, so at every time the probability of a graph violating the cap is at most $e^{-40H}$.

### Controlling triangles

Two estimates apply, as in [discard deletion](discard-deletion.md#two-bounds-on-triangle-loss). In a graph respecting the cap, each triangle disappears at rate at least $3-3B(x)/D$ by inclusion-exclusion and $d_i+h_i\ge D$. In every graph the total triangle loss rate is at least $(2-2\epsilon)$ times the triangle count. To see the latter, call an edge heavy if its codegree exceeds $\epsilon D$. In a triangle with at most one heavy edge, one endpoint's degree pays for the largest overlap and two contributions at least $D$ remain before subtracting the two smaller overlaps. The other triangles are at most $\sum_i R_i^2/(2\epsilon^2D^2)$ in number by counting pairs of heavy edges at a vertex. Charging a shortfall of 2 to each is covered by the extra discard rates, whose total contribution is $K\sum_i R_i^2/(2D^2)$.

Put $g=z e^{-3w}=6T e^{3x}/(nF^2)$. Initially $g\le H/t$ by the edge codegree cap. The bad outcomes contribute at most $n^3e^{-40H}$ triangles in expectation. Therefore
$$
 g'\le (3B(x)/D)g+e^{-30H},\qquad g'\le (1+2\epsilon)g . \tag{6}
$$
Take $b=\log(F/(CtH^2))-W>0$. Up to $\min(b,X)$ or the stop, $\int 3B/D\le 3CH^2 e^W/t+3\le4$. This follows by using $B\le C(UH/t)e^{-x}+CtH^2$. Integrate the first inequality up to $b$, then the second, using $\int_0^X2\epsilon\,dx\le1$. Thus throughout the process
$$
 g(x)\le C_1(H/t)\exp((x-b)_+)
$$
for an absolute $C_1$. Since $z e^{-2w}=g e^w$, the integrated triangle cost in (4) up to $b$ is $O(H^{13/2}/t)=o(1/H)$. After $b$ it is at most
$$
 C_1(H/t)e^W e^{X-b}
 \int_0^\infty (1+4(2+u)^4)e^{-u}\,du
 =O(e^{-C_0}/H).
$$
The constant here is independent of $C_0$. If the process ends before $b$ this second cost is zero. Choose $C_0$ large enough. The combined costs in (4) are then less than $1/(2H)$ for large $t$. This rules out the $w$ stop. Selections earn $nX/F$, proving (3).

## From the independence estimate to Ramsey numbers

Let $U_1=t$ and recursively put
$$
 U_{j+1}=\frac{tU_j}{jL-(j+5)\log(jL)}.
$$
For $j\le t^{1/20}$ all denominators are positive and at least $jL/3$ for large $t$. We claim every $K_{j+2}$-free graph of independence number less than $t$ has order strictly below $U_{j+1}$. The starting order bound for $K_2$-free graphs is $U_1$. For $j=1$ the graph is triangle-free with maximum degree below $t$. [Shearer's bound](https://doi.org/10.1016/0012-365X(83)90273-X) gives $\alpha\ge n(L-1)/t$ for large $t$ by monotonicity of $(d\log d-d+1)/(d-1)^2$.

For $j\ge2$ apply the earlier rows in vertex and edge common neighborhoods. The average degree is at most $U_j$ and edge codegrees are at most $U_{j-1}$. Put $H=\log U_j$. Uniformly,
$$
 jL-(j-1)\log(jL)\le H\le jL\le t^{1/12},
 \qquad tU_{j-1}/U_j=(j-1)L-(j+4)\log((j-1)L)\le H.
$$
The upper range follows from $L=o(t^{1/30})$. The lower bound gives $H\ge3L/2$ and the last inequality follows from $(j-1)\log(j/(j-1))\le1<L$. By (3),
$$
 \frac{U_j\alpha}{n}\ge H-5\log H-O(1)\ge jL-(j+5)\log(jL).
$$
The error is absolute, so this holds simultaneously for all the stated $j$. The independence cap proves the induction. Taking the ceiling gives (1). Its multiplicative factor before rounding is $\exp(O(m\log(mL)/L))$ relative to the factorial expression, by taking logarithms of the product.

### Keeping the smaller losses at five

For this calculation use separate ceilings. First take $U=t^2/(L-1)$ from the triangle-free row. At four, $H=\log U=2L-\log L+O(1)$, and the edge codegree bound is $t$. Repeat (4) and (6) with the constant cap $B=t$, no bad paths,
$$
 b=\log(F/t)-W,\qquad X=2\log(U/t)-2\log H-C_0 .
$$
Now $g(0)\le t/U$. Up to $b$ the integrated coefficient is at most 3 and the triangle cost is $O(H^{11/2}t/U)=o(1/H)$. After $b$ the same integral bounds the cost by $O((t/U)e^W e^{X-b})=O(e^{-C_0}/H)$. The degree cost $2e^X/F$ is $O(H^{-3})$. Thus the same stopping argument gives
$$
 \alpha\ge (n/U)(2L-4\log L-O(1)).
$$
Choose a sufficiently large absolute $C_2$ so the order ceiling at four is
$$
 V=\frac{tU}{2L-4\log L-C_2}.
$$
At five, take degree ceiling $V$ and edge codegree ceiling $U$. We have $tU/V\le\log V$ and $\log V=3L-2\log L+O(1)$. By (3) the order is strictly below
$$
 \frac{t^4}{(L-1)(2L-4\log L-C_2)(3L-7\log L-C_3)}
$$
for a sufficiently large absolute $C_3$. Inverting the product gives the correction $4/2+7/3=13/3$ in (2), since $(\log L/L)^2=o(1/L)$. The ceiling changes the bound by less than one.

## Diagnostics and limits

Exact checks use two-graph laws, varying target degrees, eight controls and 32 seeded random graphs. Run `two_hit_1214_check` exited 0 with 5,064 two-move checks and 120 pooled drift and hazard checks. These verify local calculations on the inputs only.

The clock gives an exact reward $n/F$ per unit time. For $F$ close to $U$, continuing to a fixed factor beyond $\log U$ cannot itself give a proportional gain. Indeed $w\ge0$ implies $N\le n e^{-x}$. At $x=\log U$ even taking the entire remainder earns at most $n/U$ on average. The first interval needs either a lower effective degree or a way to recover additional independent vertices outside the remainder to change the leading coefficient.
