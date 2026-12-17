# A smaller error in the exponential discount

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft, 15 December 2026. Proof flow. The result uses the entropy method from [common pages](clique-crossing.md) and a new discrete deletion step. It has not been independently reviewed or verified in Lean.

## Comparison with the ideal recurrence

Write $L=\log t$, $m=k-2$. Define the ideal logarithmic ceiling by
$$
 b_0=L,\qquad b_i=b_{i-1}+L-\log b_{i-1}.
$$
For every fixed $0<\beta<1/2$, $m=\lfloor t^\beta\rfloor$, the draft gives a real ceiling $W_m$ with $R(m+2,t)\le\lceil W_m\rceil$ and
$$
 0\le\log W_m-b_m
 =O_\beta\left(L+\frac{m^4 L^7}{t^{3/2}}\right). \tag{1}
$$
In particular the loss relative to the ideal recurrence is at most a polynomial factor in $t$ for every fixed $\beta<3/8$. The bound also compares to the [actual-divisor draft](actual-divisors.md) $V_m$ in the following way.
$$
 \boxed{\displaystyle
 \log(V_m/W_m)=
 \left(\frac{2048}{3}(1-\beta)^2+o(1)\right)\frac{m^3L^2}{t}
 \quad(1/3<\beta<1/2).} \tag{2}
$$
At and below $1/3$ the comparison is $\log(V_m/W_m)=\Theta_\beta(L^8)$ due to the original starting threshold, as detailed at the end. All gains are relative to specified unrounded upper bounds. The leading coefficient of $m/L$ relative to $P_m$ is unchanged.

The ideal recurrence also gives a method-specific limit. Any positive divisors at most the preceding log order give log orders at least $b_i$ by induction since $s\mapsto s+L-\log s$ is increasing for $s\ge1$. This says nothing about the optimality of $b_m$ for the Ramsey problem itself.

## Parameters and induction

Use $W_0=t$ and $W_i=tW_{i-1}/D_i$. At each row let $U=W_{i-1}$, $H=\log U$ and $p_0=H/t$. Take $D_1=L-4$. For $2\le i\le\lceil L^9\rceil$ take $D_i=H-5\log H-1010$. For the larger rows put $r_0=\lceil L\rceil$ and let $R$ be the largest $2^j r_0$, $j\ge0$, at most
$$
 \min\left\{\sqrt{H/(1000L)},\ \sqrt t/(HL^3)\right\}.
$$
Define
$$
 p=\frac{H-\log H-100\log L}{t},\qquad
 D_i=pt-100\log L-C H^2p_0 L/R \tag{3}
$$
with a sufficiently large absolute constant $C$. Uniformly for the large rows $H\ge L^9$, $H\le mL$, $R$ exists, $R<i$ and $p\sim p_0$. Indeed throughout the induction $1\le D_i\le H\le iL$ and $H\ge i(L-\log(iL))\ge iL/3$, by the preceding divisor bounds. This also gives $H p_0=o(1)$ and $R\log H/H=o(1)$.

We induct on $i$ to prove that a $K_{i+2}$-free graph of independence number below $t$ has order strictly below $W_i$. The first row uses [the triangle-free base](../../../off-diagonal/Discard/HitThree.lean), and the remaining small rows use [the two-hit estimate](two-hit.md#independence-estimate). Its range holds since $3L/2\le H\le O(L^{10})$, and the edge cap is at most $U D_{i-1}/t\le UH/t$ by monotonicity of the heights. Now suppose a counterexample exists at a large row. Restrict it to $n=\lceil tU/D_i\rceil$ vertices. Then $U/p_0\le n\sim U/p_0$, maximum degree is at most $U$, and every $s$-clique for $s\le R$ has at most
$$
 W_{i-s}=U\prod_{j=i-s+1}^{i-1}(D_j/t)\le n p_0^s
$$
common neighbors. We derive $\alpha\ge t$.

## One choice per round

Set $Z=L^5$, $h=-\log(1-p)$, $K=\lfloor(H-Z)/h\rfloor$, and $a_j=(1-p)^j$. At round $j$ write $a=a_j$ and $z=H-jh$. Stop and drop a history if its order goes below $na/\sqrt H$ at a checkpoint. For each size $s=2,r_0,2r_0,\ldots,R$ mark all original common neighborhoods of $s$-cliques, and add the blocks of a partition of the whole graph into sets of size at most $\lfloor B_s\rfloor$, with $B_s=np_0^s$. Test for a crossing if any mark has at least $2B_s a$ survivors. Size 2 and $r_0$ are monitored through $K$. Larger sizes are monitored through the last checkpoint with $z\ge100s^2 L$. Record a crossing before dropping the history. Initial sizes respect all bounds. Each active size bounds the order by $6na$ by its partition.

At the beginning and after each random step trim vertices of current degree at least $pN-1$, where $N$ is the current order, recalculating after every removal. Use a fixed tie rule. Check crossings at the new time just before trimming, and check small order after trimming. Only states that pass are continued. Thus on a live state with degrees $d_v$ the closed-neighborhood proportions $x_v=(d_v+1)/N$ are at most $p$.

Choose one uniform vertex and delete its closed neighborhood. Independently flag each vertex $v$ with probability $(p-x_v)/(1-x_v)$ and discard any flagged survivors. Each vertex is deleted with probability exactly $p$ before trimming. Every complete history earns exactly $K$ independent vertices. Put $M=2e$ and consider
$$
 J=\frac{N^2-M/p}{(na)^2}.
$$
A trimming deletion loses at most $2/p$ in the numerator since the change is $-2N+1+2d_v/p$. After trimming $J\ge0$. The total normalized cost of trimming, including the start, is $O((K+1)e^{-Z})$ as $pna\gg e^Z$ up to a constant and before trimming the order is at most $7na$. Dropping at small order costs at most $1/H$ in total on average, since a path is dropped at most once. Crossings cost at most $49$ times their probability.

## Two uses of the clique cap

At any live state use the largest monitored size $s\ge r_0$. For any vertex law $\nu$ with maximum atom $\le e^{-50s^2L}$, fewer than $Nt^{-5}$ centers have
$$
 \nu(N(v))>u_s=p_0\exp(20L/s). \tag{4}
$$
Indeed use the [weighted clique test](clique-crossing.md#a-weighted-clique-test) with $l=\lceil 4s^2\rceil$, $M_0=\binom{t+s-1}{s-1}\le e^{2sL}$ and cap $2na p_0^s$. Its atom hypothesis holds. If the set of centers has size at least $Nt^{-5}$, the cap divided by this size and by $u_s^s$ is at most $2\sqrt H\,t^5e^{-20L}\le e^{-14L}$. Raised to $l$ this contradicts the required lower bound $1/(2^{s+1} M_0^s)$. The same proof works for any monitored $s\ge r_0$, and size 2 marks use the test with $r_0$.

First apply (4) with $\nu$ uniform on a vertex neighborhood of order $d_v\ge Nt^{-2}$. Its size suffices since $\log N\ge z-O(L)$ and $z\ge100s^2L$. The ordered edge density there is at most $u_s+t^{-3}$. For smaller neighborhoods use the trivial bound $d_v^2\le N^2t^{-4}$. Thus for the ordered triangle count
$$
 T\le (u_s+t^{-3})\sum_v d_v^2+N^3t^{-4}
 \le p^3N^3(1+O(L/s)).
 \tag{5}
$$
Here $p_0/p=1+O(\log H/H)$ and $s\le R$. The second use of (4) controls crossing probabilities below.

## Why the triangle cost cancels

For an ordered edge $vw$ put $c_{vw}=|N(v)\cap N(w)|$ and $l_v=(1-p)/(1-x_v)$. Conditional on the current graph, the probability that both endpoints survive before trimming is exactly
$$
 (1-p)^2+l_v l_w((c_{vw}+2)/N-x_v x_w).
$$
The $+2$ counts the two endpoints in the closed intersection. We have $1-p\le l_v\le1$. Write $B=pN^2-M\ge0$. Since $\sum_v(p-x_v)\le B/N$ and $d_v\le pN$,
$$
 \sum_{v\sim w}x_v x_w
 \ge p^2 M-2p\sum_v d_v(p-x_v)\ge p^2 M-2p^2 B .
$$
The sum is over ordered edges. By (5) the total correction to $(1-p)^2M$ in expected surviving edge count is at most
$$
 T/N+2M/N-(1-p)^2(p^2M-2p^2B)
 \le O\big(p^2 B+p^3N^2 L/s+pN\big).
$$
The order has expected value $(1-p)N$, so Jensen supplies the matching square in $J$. Dividing by $p(na_{j+1})^2$ shows that before cleanup
$$
 \mathbb E[J_{\rm next}\mid G_j]\ge
 (1-O(p^2))J-O(p^2 L/s+1/(na)).
$$
The negative product term in the exact survival probability is essential. The continuous-time estimate paid for all of $T$.

Over $K$ steps the multiplicative loss is $1-O(Hp)$ and the sum of the additive density errors is $O(Hp L/R)$. Indeed the largest size runs for at most $K$ steps. A smaller size $s$ is largest for at most $O(s^2L/p)$ steps since the size $2s$ just stopped, and $\sum_{s<R} s=O(R)$ with $R^2L\le H$. Extinct paths are assigned zero potential. The initial potential before trimming is at least
$$
 1-\frac{U}{pn}\ge\frac{100\log L+C H^2p_0 L/R}{pt}.
$$
Thus a total crossing probability $o(1/H)$ guarantees a positive final potential for large enough $C$. At least one complete path then has order $\ge na_K/\sqrt H$ and edge cap $\le 2na_Kp_0^2$.

## Crossings with simultaneous discards

Here is the required change to [the common-page proof](clique-crossing.md#information-at-a-page). Do the calculation separately for each mark size $s$, with $s'=\max(s,r_0)$. Let $P$ be the probability of a recorded first crossing of this size, resolving ties deterministically. End the calculation at the last monitored checkpoint for this size, and freeze paths that stop for any other reason. In the crossing potential use the state before the trimming or cleanup at a stop. Suppose $P\ge t^{-2}$.

Use the same posterior probabilities $\pi_e$ of the recorded mark, page weights $h_v=\sum_{e:v\in S_e}\pi_e$, and entropy telescopings as in the cited proof. Here $b=B_sa$ and $f_v$ is the indicator of deletion by selection or flags, before trimming. Crucially $\mathbb E_i f_v=p$ at each active history, where $i$ denotes the entire next random move. Additional trimming can only reduce the two nonnegative page potentials. Thus with $\tau=e^{-12s'L}$ the same inequalities give
$$
 I=O(PHs'),\qquad A_*\ge(1-p)P,\qquad
 I_1=O(s'L(P+A_*)).
$$
Indeed the log list size is $O(Hs')$, the derivative of the truncated page entropy is $O(s'L)$ and $n/B_s\le e^{s'L}$. Only the marginal deletion probabilities enter these telescopings. At an earlier stop with no recorded mark of the given size the terminal posteriors for this size vanish.

Sample $k_j=\lfloor z/(1000s'L)\rfloor$ marks through a page as in [the conditional page calculation](clique-crossing.md#the-conditional-page-distribution). Here $z\ge100(s')^2L$, also for size 2 since it uses the $r_0$ cutoff $Z=L^5$. Apart from tuple mass at most $e^{-z/4}$ the conditional vertex law has largest atom at most $\tau^{-k_j}e^{z/4}/b\le e^{-0.7z}$, using $\log b\ge z-O(s'L)$. For each such tuple the conditional hit fraction $F_{\mathbf e}=\sum_v\nu_v f_v$ has mean $p$. With probability at least $1-t^{-5}$ the selected vertex covers mass at most $u_{s'}+e^{-0.7z}$ by (4). The independent flags cover mass at most $2p$ except with probability $\le \exp(-2p^2 e^{0.7z})$ by weighted Hoeffding. Hence $F_{\mathbf e}\le u=O(p)$ except with probability $\le2t^{-5}$.

In [the clipped estimate](clique-crossing.md#paying-for-simultaneous-jumps) the omitted small weights and rare tuples cost at most $O(Kp(\tau n/B_s+e^{-Z/4}))=o(P)$, and the exceptional moves cost at most $4PKt^{-5}=o(P)$. For the retained hit fraction $F_*$,
$$
 \mathcal E F_*^2\le2uPKp,\qquad
 \mathcal E(F_*^2/k_j)\le 2uP\sum_j p/k_j=O(uPs'L^2).
$$
The sum uses $h\ge p$ and $\log(H/Z)\le L$. The same three bounds for the page term, clipped tail and conditional sampling error give, with $a_*=A_*/P$,
$$
 1-p\le a_*\le o(1)+O\left(
 \sqrt{pHs'L(1+a_*)}+pHs'+\sqrt{pH(s')^2L^2}\right).
$$
Since $pHR^2 L^2\le L^{-4}$, division by $a_*$ gives a contradiction uniformly. The union over $O(L)$ sizes now costs $O(Lt^{-2})=o(1/H)$. There is no union bound over possible deletion histories.

## Recovering the end of the clock

Fix a complete history, with $N$ vertices in its final graph. Its mean degree is at most $Q=pN$, and writing $Y=\log Q$ gives
$$
 Z-\tfrac12\log H-O(1)\le Y\le Z+O(1).
$$
Also $pK=H-Z-o(1)$ since $Hp=o(1)$. The independence number of this remainder is at most $T_0=2Z/p$, because any independent set in it extends the $K$ chosen vertices and $p(t-K)\le 2Z$. Its edge codegrees are at most $Q\rho$ with $\rho=4p\sqrt H$, by the size 2 cap and the lower bound on $N$. We claim the remaining graph contributes at least
$$
 \frac1p\left(Y-\log(T_0\rho)-6\log Y-O(1)\right). \tag{6}
$$
Together this gives at least $(H-\log H-35\log L-O(1))/p>t$ independent vertices, the desired contradiction. In particular the $Z$ reserve is spent on further selections.

Here are details of (6), since the initial cap differs from the one in [the two-hit proof](two-hit.md). Use its process and quadratic potential with $F=Q(1+1/Y)$, $W=\tfrac12\log(4Y)$, $X=Y-\log(T_0\rho)-6\log Y$, and the same time-varying triangle discard. In its notation $D=Fe^{-x-w}$ is the running degree target, with $w\le W$ until the stop. Take a barrier
$$
 B(x)=C_0\max(Q\rho e^{-x},T_0Y^2),\qquad C_0=10^8 .
$$
The switch $x_0=\log(Q\rho/(T_0Y^2))$ is positive and less than $X$ since $Y\sim L^5$ and $\log T_0,\log(1/\rho)=\Theta_\beta(L)$. Up to the switch the two-hit budget at a count of at least $B(x)/2$ is bounded by
$$
 \sqrt{2/C_0}\,Y^{-1}e^{-(x_0-x)/2}
 +O_{C_0}(T_0^{1/4}\rho^{1/2}Y^{1/4}).
$$
The second term times $Y^2$ tends to zero because $T_0\rho^2=32ZpH$ decays polynomially in $t$ for fixed $\beta<1/2$. Thus the [stopped power estimate](two-hit.md#keeping-the-edge-cap-until-the-final-interval) with exponent $\lceil100Y\rceil$ gives bad probability at most $e^{-40Y}$, using $N\le e^{2Y}$.

For clarity, apply the two [triangle loss inequalities](two-hit.md#controlling-triangles) to $g=6\mathbb E(\#\text{triangles})e^{3x}/(NF^2)$, initially at most $\rho$. Up to $b=\log(F/(C_0T_0Y^2))-W$ the integral of $3B/D$ is at most $3C_0\rho Ye^W+3\le4$. From $b$ use $g'\le(1+2\epsilon)g$ with $\epsilon=(2+X-x)^{-2}$. Hence $g=O(\rho e^{(x-b)_+})$, including the negligible bad-event error. The integrated degree error is $O(e^{X-Y})$ and the integrated triangle error in the quadratic potential is at most
$$
 O\left(\rho e^W Y^5+\rho e^W e^{X-b}\right)
 =O\left(\rho Y^{11/2}+Y^{-3}\right)=o(1/Y).
$$
The second term integrates the polynomial discard cost against $e^{x-X}$. This prevents the order stop and yields $NX/F$, proving (6).

## How much of the gap closes

For any of the ceilings write $g_i$ for the log order after row $i$ and $\epsilon_i=\log(g_{i-1}/D_i)$ for its own divisor cost. Then
$$
 g_i=f(g_{i-1})+\epsilon_i,\qquad f(v)=v+L-\log v.
$$
For both constructions $g_{i-1}=i(L-\log i+O(\log L))$ uniformly by summing $\log D_j=\log(jL)+O(1)$. The same estimate holds for $b_{i-1}$. By the mean value theorem each contribution $\epsilon_i$ to $g_m-b_m$ is multiplied by
$$
 \prod_{j=i+1}^m (1-1/\xi_{j-1})
 =(1+o(1))\frac{L-\log m}{L-\log i}, \tag{7}
$$
where $\xi_{j-1}$ lies between the two input heights. Indeed summing $1/[j(L-\log j)]$ and comparing to the integral gives $\log((L-\log i)/(L-\log m))+O(1/L)$ uniformly. The errors from the height approximation and the quadratic terms are $O_\beta(\log L/L)$ in total.

For $W$, the first $\lceil L^9\rceil$ rows cost $O((\log L)^2/L)$ altogether. On later rows the cost is
$$
 O\left(\frac{\log H}{H}+\frac{H^2 L}{t R}\right).
$$
The first term sums to $O(L)$. The second sums to
$$
 O\left(\frac{m^{5/2}L^3}{t}+\frac{m^4L^7}{t^{3/2}}\right)
$$
by the choice of $R$. The first summand tends to zero for $\beta\le1/3$ and is dominated by the second for $\beta>1/3$. This proves (1). In fact for $0<\beta<3/8$ the second cost is $o(1)$ in total. Expanding the first cost from (3) and using (7) with $v=(\log i)/L$ gives
$$
 \boxed{\displaystyle
 \log W_m-b_m
 =L(1-\beta)\int_0^\beta\frac{v\,dv}{(1-v)^2}+o(L)
 =\big(\beta+(1-\beta)\log(1-\beta)+o(1)\big)L.}
$$
Here the $\log L$ terms in (3) and in $\log H=\log i+O(\log L)$ contribute only $O_\beta(\log L)$, and the quadratic terms in the log expansion cost $o(L)$.

For $V$ the first $\lceil L^9\rceil$ rows use the original $w_i$. Their cost before attenuation is $(1+o(1))L^8$. Indeed for $L^2\le i\le\lceil L^9\rceil$, Stirling and $\log(w_j/(jL))=O(\log L/L)$ give $g_{i-1}-w_i=i(1+o(1))$ uniformly, while the earlier rows cost $O(L^2)$ by the crude bounds. The multiplier (7) on these terms is $1-\beta+o(1)$. For all subsequent rows $Z_i=L^5$ eventually at fixed $\beta$. Their terminal reserves contribute $O_\beta(L^5)$ in total. The remaining cost is $(2048+o(1))H_i^2/t$ per row, by expanding the logarithm after separating the terminal reserve. On $i\in[\delta m,m]$ for fixed $\delta>0$, (7) is $1+o(1)$ and $H_i/(iL)=1-\beta+o(1)$. The earlier part is $O(\delta^3 m^3L^2/t)$. Sending $\delta$ to zero proves (2) for $\beta>1/3$ and gives
$$
 \log(V_m/W_m)=(1-\beta+o(1))L^8\qquad (0<\beta\le1/3).
$$
The $L^8$ term reflects the particular initialization of $V$. It can also be recovered by changing that initialization alone. For $\beta>1/3$ the saving in (2) comes from reducing the accumulated triangle loss.

## Finite diagnostic

On 15 December 2026 recorded check `discount_step_1215` checked the new one-round calculation with exact rational arithmetic. It used a six-vertex path, cycles of orders six and seven, $K_{3,4}$, and disjoint unions $K_3\cup P_4$, $K_4\cup 3K_1$ and $C_4\cup P_3$. Here $P_j$ denotes a path. For each graph take $p=\max x_v+\theta(1-\max x_v)$ with $\theta$ equal to $1/4,1/2,3/4$. For each selected vertex enumerate all surviving subsets of its nonneighbors with their independent flag probabilities. The expected order, 144 edge survival identities, total correction bound and unnormalized quadratic inequality passed over 21 parameter choices and 2,340 outcomes. This tests the discrete step only. The crossing estimate and the asymptotic argument depend on the mathematical proof.

## Remaining restriction

The estimate for the conditional sampling error requires $pHR^2L^2$ small. At the same time the bound on excess triangle density has relative error $O(L/R)$. This leaves the second term in (1) for larger exponents. Achieving a larger leading coefficient of $m/L$ than the ideal recurrence would require a gain beyond its divisor limit, for instance an independence bound with an additional positive multiple of $H/L$ on a positive proportion of the large rows.
