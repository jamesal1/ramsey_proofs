# A signed comparison for the late phase of deletion

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


15 December 2026. Book problem and proof flow. Mathematical draft outside Lean. The finite diagnostics below check local inequalities. Independent review of the process and the asymptotic deductions is still needed.

## Results

Write $L=\log t$, $\ell=\log L$, $N_0=t^3/(\sqrt8 L^{3/2})$. The book application gives
$$
 \boxed{\displaystyle R(B_t,K_t)\le N_0\left(
 1+\frac{1}{2\sqrt{2L}}+\frac{\ell+\log\ell}{4L}
 +O(1/L)\right).} \tag{1}
$$
In particular the coefficient of $\ell/L$ in the [previous draft](book-extension.md) drops from $1/4+3(\sqrt2-1)^2/32$ to $1/4$. This does not improve the exponent $3/2$ or the leading constant. Near the ceiling we obtain $td/N\ge\log d-O(1)$ for mean degree $d$.

A separate general consequence for any simple graph on $n>0$ vertices with mean degree at most $U\ge1$ is
$$
 C_2=\frac{1}{nU}\sum_{ij\in E^\to}c_{ij}^2,\qquad
 \boxed{\displaystyle \alpha\ge\frac nU
       \left(\log\frac{U^2}{U+C_2}-O(1)\right),} \tag{2}
$$
where $c_{ij}$ is the open codegree. Thus $C_2=O(U)$ suffices for an additive-constant error relative to $(n/U)\log U$ in units of $n/U$. Direct use of (2) with $C_2\le t^2$ loses half a log of a log near $N_0$. The book proof uses the joint survival of two pages before switching.

The transferable point from [initial slack](slack-bias.md) is to keep opposing signs in the same comparison. For books the original edge cap already excludes positive triangle excess on large remainders as long as their edge density is controlled. The difficulty occurs later. Below we retain the decrease of the normalized cover cost relative to the inverse degree. We do not assume a sharp cap on any individual surviving codegree.

## Setup and exact drift

Use a finite-state continuous deletion process as in [the minimum cover](book-cover.md#common-setup). Write $N,M,T$ for expected current order, twice the expected number of edges and expected number of triangles. Brackets mean expected sums over surviving vertices divided by $N$. In one outcome write $R_i$ for twice the triangles through vertex $i$. Put
$$
 q=FN/n,\quad P=1/q,\quad y=M/(Nq),\quad z=6T/(Nq^2),
 \quad r_i=d_i/q,\quad u_i=r_i-1.
$$
Start with $F=U$ and remaining reward parameter $s=X>0$. Set $v=s+100$, $\eta=v^{-4}$. Each vertex selects itself at rate $P$, deleting its closed neighborhood. Its individual discard rate is $h_i+K R_i/q^2$. Put
$$
 D=\langle r+h\rangle,\quad b=P+Kz,\qquad F'/F=\eta-E,\quad s'=-1+s(\eta-E).
$$
The expected number of selections increases at rate $n/F$ and $(s/F)'=-1/F$. Thus reaching $s=0$ guarantees $\alpha\ge nX/U$.

The expected vertex loss rate is $N(D+b)$. An edge disappears under a selection at rate $(d_i+d_j-c_{ij})/q$. Including discards and dropping a nonpositive term gives
$$
 \rho=(\log P)'=D+b+E-\eta,\qquad
 y'\le-2\langle r(r+h)\rangle+z+2y(D+b)+y(E-\eta).
$$
At $y=1$ it suffices that $E\le 2\langle u(r+h-1)\rangle$ and $z+2b<\eta$ to keep $y\le1$. The rates below are locally Lipschitz functions of the finite probability law and $F,s$ on $N,F>0$ within each phase. All max and min operations are finite. The switch, if reached, is made once. Bounded logarithmic derivatives of $N,F$ and $-s'\ge0.99$ before the stops give continuation. Selections are always independent.

## A late estimate with an additive constant

Start the late phase at $\tau$ with $y\le1$, $s\ge0$. Stop at zero remaining reward or at $\max(P,z)=v^{-10}$ from below. Take $K=8192$. Then $b\le8193v^{-10}$ and $z+2b<\eta$. We will show that up to either stop
$$
 \boxed{\displaystyle \max(P,z)e^s\le C\max(P(\tau),z(\tau))e^{s(\tau)}} \tag{3}
$$
for an absolute constant $C$. A sufficiently small right side excludes the bad stop since $\sup_{s\ge0}(s+100)^{10}e^{-s}<\infty$.

In each state minimize over edge subsets $J$ the cost
$$
 \Phi=\min_J\left(\#\{\text{triangles uncovered by }J\}
        +\frac1{32}\sum_{ij\in J}\max(q,c_{ij}/8)\right).
$$
Let $Z=6\mathbb E\Phi/(Nq^2)$ and $R=Z/P$. Then $z/256\le Z\le z$ since an edge covers at most $c_{ij}$ triangles. Every edge of a minimizing cover has $c_{ij}\ge q/32$ by the removal test. Thus the continuous weights
$$
 w_i=\min(1,32R_i/q),\quad m=\langle w\rangle
 \quad\text{satisfy}\quad m\le32qz\le8192R. \tag{4}
$$
They equal one at both endpoints of every chosen edge. No evolution rate depends on which minimizing cover is used.

### Two discard rules

Let $V=\min(1,\langle u^2\rangle)$, $\beta=1/v$, $\delta=1/64$. Define
$$
\begin{array}{c|cc}
 &h_i&E\\ \hline
 \text{local}&\max(0,3/4-r_i,w_i(\beta-u_i)/2)& V/4-\beta^2 m\\
 \text{uniform}&\max(0,3/4-r_i,(\delta-u_i)/2)& V/4 .
\end{array} \tag{5}
$$
Set $A=2^{20}$ and take the convex combination of both columns with uniform-rule fraction $\lambda=\min(1,(AR-1)_+)$. In particular the local rule acts alone at $AR=1$. Use the same combination of shifts $\xi=(1-\lambda)\beta+\lambda\delta$.

For the local rule $2u_i(u_i+h_i)\ge u_i^2/4-\beta^2 w_i$. On the floor the left side is $-u_i/2$ with $-1\le u_i\le0$. On the weighted branch use $(2-w_i)u_i^2+\beta w_i u_i\ge u_i^2/2-\beta^2w_i$. For the uniform rule $2u_i(u_i+h_i-\delta/2)\ge u_i^2/4$ by the same floor check, equality of the affine expression to $u_i^2$ on the shifted branch, and $u_i\ge\delta$ on the zero branch. At $y=1$ the centering term vanishes. This proves the required barrier for $y$. Also $3/4\le D\le2$, $1/2<\rho<4$ and $-s'\ge1-s(\eta+\beta^2)>0.99$. The possibly negative correction in $E$ is deliberate.

For the two pure rules separately, using $\langle u\rangle\le0$,
$$
 D_{\rm loc}\le1+4V+\tfrac12\sqrt{mV}+\tfrac12\beta m,\qquad
 D_{\rm unif}\le1+\delta/2+34V. \tag{6}
$$
For $V<1$ the floor surcharge is at most $4u_i^2$ in the first rule. Apply Cauchy to $w_i|u_i|$. For the second rule expand $r_i+h_i$ about $1+\delta/2+u_i/2$. The extra upper tail is $(u_i-\delta)_+/2\le u_i^2/(2\delta)$ and the floor surcharge is at most $2u_i^2$. At $V=1$ use $D\le2$.

### Where the negative sign comes from

Each chosen edge has removal rate at least $\max(r_i,r_j)+h_i+h_j\ge1+\xi$. Its price also falls at relative rate $\rho$ if $c_{ij}<8q$. At or above $8q$ the removal rate alone is at least eight. Keep the old cover after a jump, restricted to surviving edges. The price of a surviving edge cannot increase. For the deterministic price derivative keep the old optimizer, which gives an upper derivative bound even at ties.

An uncovered triangle with all three overlaps at most $q/16$ has hazard at least $3(3/4)-3/16=33/16$. An overlap at least $8q$ suffices by itself. For an intermediate overlap $q/16<c_{ij}<8q$, the addition test shows at most $q/32$ uncovered triangles on that edge. More than $q/32$ other pages must use a chosen edge at one endpoint or the other. One endpoint has more than $q/64$ chosen edges, so $R_i\ge q^2/2048$ there and its extra discard rate is at least four. Consequently
$$
 Z'\le [D+b+2\rho-\min(1+\xi+\rho,33/16)]Z
      = [\rho+D+b-1-\xi+(\rho+\xi-17/16)_+]Z. \tag{7}
$$
This holds almost everywhere, including for mixed rates. The bracket on the right is convex in the mixture at fixed state. It bounds the logarithmic growth of $Z$ wherever positive. At zero use the undivided inequality.

Use the single potential
$$
 W=\max(P+AZ,\ 2AZ).
$$
For an active term let $a$ be its fraction from $Z$, so $a=AR/(1+AR)$ on the first and $a=1$ on the second. At the tie check both. By (7) its logarithmic growth is bounded by
$$
 \rho+a[D+b-1-\xi+(\rho+\xi-17/16)_+]. \tag{8}
$$
The negative shift is important. Charging both $P$ and $Z$ at the larger of their growth rates would lose it.

For each pure rule $(\rho+\xi-17/16)_+\le36V+b$. Indeed use (6), $E\le V/4$ and $\sqrt V/2\le1/64+4V$. If the uniform rule has positive weight, the second term of $W$ is active alone, so $a=1$. In this case (8) for the uniform rule is at most $1+128(V+b)$ since the two $\delta/2$ contributions cancel $\delta$. For $s\ge4096$ this is at most $1+sE_{\rm unif}+128b$.

Where the local rule has positive weight, $AR\le2$ and $a\ge AR/3$. Expression (8) for this rule is at most
$$
 1+128(V+b)+\sqrt{mV}+\beta m-a\beta .
$$
Subtract $1+sE_{\rm loc}+128b$. For $s\ge4096$ use
$\sqrt{mV}\le sV/8+2m/s$, $2/s\le3\beta$ and $s\beta^2\le\beta$. The remainder is at most
$$
 (128-s/8)V+\beta(5m-a)\le0
$$
by (4) and $A/3>5\cdot8192$. Convexity proves $(\log W)'\le1+sE+128b$ for the actual rule. Adding $s'$ leaves at most $s\eta+128b$, which has bounded integral. The part with $s<4096$ lasts a bounded time and (8) is bounded above there. Now $W$ is comparable to $\max(P,z)$ with absolute constants, proving (3).

## An early estimate with no maximum codegree hypothesis

We give the proof of (2) to clarify the scope of the signed comparison. Write $Q=\sqrt{U+C_2}$ and $Y=2\log(U/Q)$. We only need $Y$ sufficiently large. Then $Q\ge e^{Y/2}$ and $Q/U=e^{-Y/2}$. Start at $X=Y-C_0$ for a sufficiently large absolute constant $C_0$. Until $q=Q$, take
$$
 h_i=(1-r_i)_+,\quad K=Y^{10},\quad E=\min(1,2\langle (u_i)_+^2\rangle).
$$
Stop early at $z=Y^{-30}$ or at $s=0$. Initially $z\le\sqrt{C_2}/U$ by Cauchy. Up to these stops $D=1+d$ with $0\le d\le\sqrt E$ when $y\le1$, using $d\le y$ for $E=1$. The mean-degree barrier holds since $P\le1/Q$ and $z+2b<\eta$ for large $Y$. Thus $\rho\ge1-\eta$, $\int b=O(1)$, $-s'\ge0.99$ and $\int E=O(\log Y)$ by integration of $E=-s'/s-1/s+\eta$ until $s=1$, followed by a bounded interval.

We record the prefix comparison used here and for books. For fixed nonnegative $p_1,p_2$ and $x\le3X/4$ before stopping,
$$
 \int_0^x(1+p_1\sqrt E+p_2 E)\le X-s(x)+O_{p_1,p_2}(1). \tag{9}
$$
Subtract $-s'$ in the integrand. On $s\ge4p_2+1$ bound $p_1\sqrt E$ by $sE/4+p_1^2/s$, leaving a negative term of at least $sE/2$ and an integrable $s\eta$. The rest costs a constant. If $s(x)\ge X/8$ the integral of $1/s$ is bounded. Otherwise $\int_0^x sE\ge X/8$ absorbs $O(\log X)$.

### Charging triangles with two heavy edges

Label each triangle by the largest initial codegree $l$ on its three edges. Use its weight at target $q\ge Q$
$$
 f_l=\frac{g(6l/Q)}{g(6l/q)},\qquad
 g(u)=\begin{cases}2/(2-u)&0\le u\le1,\\2u&u\ge1.\end{cases}
$$
The logarithmic slope of $g$ is $u/(2-u)$ up to one and one thereafter. Hence
$$
 1\le f_l\le\min(q/Q,1+12l/Q),\qquad
 -(\log f_l)'\ge \rho\min(3l/q,1).
$$
Let $\widetilde T$ be the expected weighted triangle count. Initially $\sum l\le nUC_2/2$ since each unoriented edge contributes at most its codegree squared. Also $6T(0)\le nU\sqrt{C_2}$, so $\widetilde T(0)=O(nUQ)$.

Write $\epsilon=Y^{-2}$. In a state call an edge heavy if its current codegree exceeds $\epsilon q$. A triangle with at most one heavy edge has disappearance rate before the triangle discards at least $3-\min(3l/q,1)-2\epsilon$. Use open-neighborhood hits and individual discards, combine the two endpoints of the largest overlap at rate at least one, and subtract the two smaller overlaps. Together with the weight derivative this gives a decay rate of at least $3-2\epsilon-\eta$.

A uniform bound on the largest initial label could be very expensive. Instead let $H_i$ count heavy edges at $i$ and let $\widetilde R_i$ be twice the weighted triangles there. Every triangle on a heavy edge has $l\ge\epsilon q$ and hence $f_l\ge\epsilon q/Q$ by the formula for $g$. Thus
$$
 R_i\ge\epsilon q H_i,\qquad
 \widetilde R_i\ge\epsilon^2 q^2 H_i/Q .
$$
Triangles with at least two heavy edges have total weight at most
$$
 \frac q{2Q}\sum_i H_i^2
 \le \frac{1}{2\epsilon^3 q^2}\sum_i R_i\widetilde R_i .
$$
Their shortfall is at most three times this. The extra discard rate contributes $K\sum_i R_i\widetilde R_i/(2q^2)$, enough since $K\ge3\epsilon^{-3}$. This proves
$$
 \widetilde T(x)\le O(nUQ)e^{-3x},\qquad
 z(x)\le O(Q/U)\exp\left(\int_0^x(3d+2E)\right).
$$
The implicit constant uses $\int(\epsilon+\eta+b)=O(1)$. By Cauchy the exponential factor is $\exp(o(Y))$. This excludes the early triangle stop, even if $U$ grows much faster than $e^Y$.

At the switch $\tau\le \log(U/Q)+O(1)\le3X/4$ for sufficiently large $Y$. Multiply the bound on $z$ by $1=QP(\tau)=(Q/U)\exp\int_0^\tau\rho$. By (9),
$$
 z(\tau)e^{s(\tau)}\le O(1)(Q/U)^2 e^X=O(e^{-C_0}).
$$
Direct integration of $\rho$ gives $P(\tau)e^{s(\tau)}\le O(e^X/U)\le O(e^{-C_0})$. Equation (3) now proves (2). The constants in these comparisons for sufficiently large $Y$ are independent of the chosen fixed $C_0$. For bounded $Y$ enlarge the final absolute constant.

### A local consequence for the pages of a book

For a spine $wv$ let $J_{wv}$ denote the graph on its pages, and put $S_{wv}=\sum_{i\in J_{wv}}d_{J_{wv}}(i)^2$. For each vertex $w$, and $X\to\infty$ with $X\le L$, we get
$$
 \boxed{\displaystyle
 \#\{v\sim w:S_{wv}\le t^3 e^{-X}\}
 \le \frac{t^2}{X-O(1)} .} \tag{10}
$$
Indeed take this set as $A$ and apply (2) to $G[A]$ with $U=t$ by the page cap. For $v\in A$ each edge $vi$ there has codegree at most $d_{J_{wv}}(i)$ in $G[A]$. Thus $C_2\le t^2e^{-X}$, and $\log(t^2/(t+C_2))\ge X-\log2$. Use $\alpha<t$. This counts all ordered two-edge walks, including returns, so it does not replace a bound on **induced** paths.

In particular when $NL^2/t^3\to\infty$, $t^2/d\to\infty$ and $t^2/d=o(L)$ by [the two-root bounds](book-pairs.md#the-finite-comparison). For fixed $c>1$ use $X=ct^2/d$. At least $1-1/c-o(1)$ of the spines have $S_{wv}>t^3\exp(-ct^2/d)$. A fixed positive fraction with $S_{wv}\le t^3e^{-L^\theta}$, $1/2<\theta\le1$, would imply $N=O(t^3/L^{1+\theta})$. Large values of $S_{wv}$ remain possible under the available counts.

## Applying the signed estimate to the book ceiling

Take a graph avoiding $B_t$ and an independent $t$-set, on $n\ge N_0$ vertices of mean degree $d$. Independent uniform roots with replacement give an intersection of order $h$ and twice-edge count $M_h$. Write
$$
 \mu_0=d^2/n,\qquad \mu=\mathbb E h=\sum_i d_i^2/n^2,\qquad W_0=dt^2/n .
$$
The [finite two-root count](book-pairs.md#the-finite-comparison) gives
$$
 \mu\ge\mu_0,\qquad \mathbb E M_h\le W_0,\qquad
 \mu^2\le\mathbb E h^2\le t(\mu+W_0),\qquad d^3\le nt(d+t^2).
$$
The degree bound $d\le t^2$ follows by greedy coloring in each link. Apply (2) with target $U=(2L-2\ell)n/t$ if $d\le U$. As $C_2\le t^2$ and $U\gtrsim t^2/\sqrt L$, the logarithm is at least $2L-\ell-O(1)$ by monotonicity of $U^2/(U+t^2)$. This contradicts $\alpha<t$. Hence $d>U$. The cubic first implies $n=O(N_0)$, then $d=O(t^2/\sqrt L)$. Substituting back gives
$$
 n=N_0(1+O(1/\sqrt L)),\qquad
 d=\frac{t^2}{\sqrt{2L}}(1+O(1/\sqrt L)),\qquad
 \frac{d^3}{nt^3}\ge1-O(\ell/L).
$$
In particular $\mu_0\sim t\sqrt{2L}$ and $W_0\sim 2tL$. The square inequality gives $\mu/\mu_0=1+O(1/\sqrt L)$, so the degree variance is $O(d^2/\sqrt L)$.

### The first half log of the clock

Discard the root samples with $h\ge tL^2$. Their contribution to $\mu$ is at most $\mathbb E h^2/(tL^2)=O(t/L)$. Applying the same square inequality with those samples set to zero gives
$$
 \mathbb E[M_h\mathbf1_{\{h\ge tL^2\}}]=O(W_0/\sqrt L).
$$
Indeed the kept edge expectation is at least $(\mu_0-O(t/L))^2/t-\mu$, and $\mu_0^2/(tW_0)=d^3/(nt^3)$. This step supplies the overlap input independently of the sharper degree conclusion.

Start the process with $U=d$, $H=\log d$, $X=H-C_0$ and the early rates above using $H$ in place of $Y$. Set
$$
 \sigma=\tfrac12\log H,\quad Q=t/\sqrt H,\quad T_*=ndt/6.
$$
Through $\sigma$ or an earlier stop $P\le t^{-2+o(1)}$ by the bounded rate, so $q$ has not reached $Q$. Every triangle has hazard at least $3-3tP$ by open-neighborhood hits. Thus $T(x)=O(T_*e^{-3x})$, excluding the early triangle stop on this short interval since $z(0)\le t/d$.

If $\sigma$ is reached, count a surviving edge and two distinct surviving pages. As in [the joint survival calculation](book-extension.md#mean-degree-from-the-large-overlap-count), the four-vertex hazard is at least
$$
 4-\min(1,hP)-5tP
$$
where $h$ is the initial common order of those pages. Combine the two pages at rate at least $\max(1,2-hP)$ and use the edge cap for all five other overlaps. For $h<tL^2$ the survival probability is $O(e^{-4\sigma})$. For larger $h$ it is $O(e^{-3\sigma})$, but there are only $O(n^2 W_0/\sqrt L)$ such ordered configurations by the discarded-root count. The total before deletion is at most $n^2W_0$. Adding the diagonal from triangles gives
$$
 \mathbb E\sum_{ij\in E(\sigma)} c_{ij}(\sigma)^2
       =O(Q T_* e^{-3\sigma}).
$$
Now label the triangles at $\sigma$ by the largest **current** incident codegree. The weighted count there is $O(T_*e^{-3\sigma})$. The same weighted calculation as for (2) gives $z(x)\le O(t/d)\exp\int_0^x(3(D-1)+2E)$ up to the switch, excluding the early triangle stop. The switch time $\tau\le H-\log Q+O(1)$ is at most $3X/4$. As before multiply by $QP(\tau)=1$. This time $Qt/d=O(1)$, so (9) gives
$$
 \max(P(\tau),z(\tau))e^{s(\tau)}\le O(1)e^{X-H}.
$$
Apply (3) and increase the fixed $C_0$ to conclude
$$
 \boxed{\displaystyle td/n\ge H-O(1)=2L-\tfrac12\ell-O(1).} \tag{11}
$$
This proof only needs an aggregate bound on surviving squared codegrees at one early time. It allows large individual values throughout.

### The independent-set extension with a quantified cutoff

Use [the global extension](book-extension.md#a-global-independent-set-before-the-local-choice) in a separate run, with
$$
 X_0=\tfrac12\ell-\log\ell,\qquad p_0=e^{-X_0}=\ell/\sqrt L .
$$
Here are details to track the errors. The set $A_0$ of vertices within $d/\ell$ of the mean degree misses fraction $O(\ell^2/\sqrt L)$ by the variance estimate above. For every $v$ intersect $N(v)\cap A_0$ with one uniform neighborhood. The square inequality for this intersection, whose expected twice-edge count is at most $|N(v)\cap A_0|t^2/n$, gives
$$
 |N(v)\cap A_0|\le
 \frac{nt((1+1/\ell)d+t^2)}{(1-1/\ell)^2d^2}
 \le d(1+O(1/\ell)).
$$
Choose $F_0=(1+C/\ell)d$ with $C$ sufficiently large. Until any closed neighborhood has at least $D_0=F_0 e^{-x}$ remaining vertices in $A_0$, select each surviving member of $A_0$ at rate $1/D_0$ and top up individual removal rates to one with singleton discards. After contact use only rate-one singleton discards. The [stopped power argument](book-extension.md#bounding-the-selection-rates) applies since the initial margin is at least $1/\ell$ and $D_0\ge t^{2-o(1)}$ throughout. Explicitly, for $j$ current members of a monitored set, rate-weighted first and second hit moments are $j$ and at most $j+O(jt^3/D_0)$ by (6) there. For $j\ge D_0/2$ the latter divided by $j^2$ is $t^{-1+o(1)}$. The power $\lceil100 L\ell\rceil$ of $j/D_0$ therefore has drift at most itself above $1/2$, and at most the power exponent times two to its negative below. Stopping all ratios at contact and summing gives probability $o(t^{-10})$. The expected number of selections is at least $(n/d)(X_0-O(1))$.

For any fixed induced $J$, the same process leaves an independent extension of expected size at least
$$
 \sum_{i\in J} f_{p_0}(d_J(i))-|J|(t+2)e^{X_0}/d,\qquad
 f_p(k)=\int_0^p(1-u)^k\,du .
$$
Indeed [the drift calculation](book-extension.md#preserving-the-random-order-contribution) uses only the equal individual rates, the joint rate bound $(t+2)/D_0$ for adjacent vertices and convexity of $f_p$ in $k$. At the endpoint $f_1(k)=1/(k+1)$ is realized by keeping local minima of a random ordering.

Use all root samples $J$ and Jensen on their vertex occurrences. Since $f_p$ decreases, the contribution before the error is at least
$$
 \mu f_{p_0}(W_0/\mu)\ge\mu_0 f_{p_0}(W_0/\mu_0)
 =\frac{\mu_0^2}{\mu_0+W_0}\big(1-o(1/L)\big).
$$
Here $W_0/\mu_0=t^2/d\sim\sqrt{2L}$, so the omitted fraction is at most $\exp(-(\sqrt2+o(1))\ell)$. The joint removal error averages to $o(t/L)$. Using $td/n=2L+O(\sqrt L)$ gives
$$
 \mu_0^2\le t(\mu_0+W_0)
 \left[1-\frac{\ell}{4L}+\frac{\log\ell}{2L}+O(1/L)\right].
$$
Divide by $tW_0$ and write $n=N_0(1+w)$, $w=O(1/\sqrt L)$. By (11),
$$
 (1+w)^2\left(1-\frac{3\ell}{4L}+O(1/L)\right)
 \le 1+\frac1{\sqrt{2L}}-\frac{\ell}{4L}+\frac{\log\ell}{2L}+O(1/L).
$$
This is (1) after expansion and absorption of integer rounding. The $1/\sqrt L$ correction still comes from the order summand in the two-root inequality.

## Consequence for the fixed clique rows

This application uses the earlier [fixed-row induction and early phase](balanced-cover.md#induction-and-the-early-phase), including its marked-path input. No such clique-specific input was used in (1) or (2). For fixed $m\ge2$ write $\mathcal H_m=\sum_{j=1}^m1/j$. Substituting (3) gives the draft bound
$$
 R(m+2,t)\le\frac{t^{m+1}}{m!L^m}
 \left(1+(m-\mathcal H_m)\frac{\ell}L+O_m(1/L)\right).
$$
Indeed use $A_1=t^2/(L-4)$, $A_j=tA_{j-1}/(\log A_{j-1}-C_j)$ for successively chosen large constants. At row $j$ put $H_*=\log A_{j-1}$, $U$ the mean, $\delta_*=1-U/A_{j-1}$ and $H=\log U$ on the high-degree branch $U\ge(1-1/(2j))A_{j-1}$. Set
$$
 X=H-\log(1+H\delta_*)-C .
$$
The earlier low-degree argument still has a fixed margin. The early estimate (8) of that proof uses the preceding order and deficit bounds, $X\sim H$ and the switch on a fixed prefix. All still hold inductively. It gives $\max(P,z)e^{s(\tau)}=O_j((1+H\delta_*)e^{-H+X})=O_j(e^{-C})$ at the switch. Apply (3). As in that proof $X\ge H_*-\log(1+H_*\delta_*)-O_j(1)$, whence $X-(1-\delta_*)(H_*-C_j)\ge H_*\delta_*/3$ by increasing $C_j$. This proves both $n\le A_j$ and $\delta_*=O_j(1-n/A_j+1/L)$, restoring the input for the next row. The corrections sum to $\sum_{j=2}^m(j-1)/j$. At four and five these are $1/2$ and $7/6$ as in [the second-selection draft](second-selection.md), now with an $O(1/L)$ remainder. This substitution does not carry over the extra reward for paired selections.

## Verification and limitation

Exact diagnostic, jobs `book_signed_1215` and `book_signed_1215b`. The second run repeated the first and added the early weights. Both exited zero. On 40 graphs the late test recomputed the minimum cover after every possible move. It checked 3,240 drift inequalities including 2,430 with positive price. There were 40 ties with different slopes. Rational degree laws gave 1,882 checks of the active logarithmic derivative bound, with 215 mixed laws, 106 ties and 98 negative values of $E$. The early check used 4,392 triangle labels across 720 weighted graph inputs, of which 258 had triangles with two heavy edges. These are local checks, no proof of the continuous comparison or the asymptotics.

For the exponent problem the remaining obstruction is substantial. In a link, (2) only yields a logarithm of the inverse normalized squared codegree. At $d\asymp t^2/\sqrt L$ the necessary normalized second moment from (10) can be as small as $\exp(-O(\sqrt L))$ on the scale of that test. The present proof does not rule this out or obtain a fixed vector advantage in the [two-page law](book-laws.md). A stronger argument would have to use the way large triangle codegrees are shared between different links, or gain in the two-root step itself.
