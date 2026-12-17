# Information in the first edge to cross

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. Proof flow. This extends [the cubic proof](shared-centers.md) on paper. The new argument has not been checked in Lean. All probability spaces below are finite.

## Results

**Subsequent argument.** [Common pages and the half exponent](clique-crossing.md) reaches $m^2L^5\log L\le ct$ without assuming (9) below. The new proof weights the large jumps by the fraction hit after conditioning on sampled marks. It leaves the raw jump estimate undecided.

Write $L=\log t$, $m=k-2$, $s_m=4(m-100L^2)_+/(5L)$, and
$$
 V_m=\frac{t^{m+1} e^{-s_m}}
 {m!\prod_{i=1}^m(L-(1+5/i)\log(iL))}.
$$
For some absolute $c>0$ and all sufficiently large $t$, the argument below gives
$$
 \boxed{\quad m^3 L^{5/2}\le c t\quad\Longrightarrow\quad R(m+2,t)\le\lceil V_m\rceil.\quad} \tag{1}
$$
This improves the maximum $m$ in the Lean theorem by a factor of order $\sqrt L$. It leaves the polynomial exponent at $1/3$. The same proof gives the range $m\le t^\beta$ for every fixed $\beta<1/2$ **conditional on a bound on the large posterior jumps** in (9) below.

## One row and a finite chain

Let $H=\log U$, $t^{1/25}\le H\le\sqrt t$, and suppose a graph of order $n\ge U$ has mean degree at most $U$, edge codegrees at most $B=UH/t$ and $\alpha\le t$. We have $n\le t(U+1)$ by the random-order inequality. Put
$$
 F=U(1+1/(10L)),\qquad X=H-H/(100L),\qquad
 p=100H\sqrt L/t .
$$
The goal in the range $H^3\le ct\sqrt L$ is $\alpha\ge Xn/F$. In the conditional version assume $H\le t^{1/2-\epsilon}$ for fixed $\epsilon>0$. Both ranges have $Hp=o(1/L)$.

Mark the original common neighborhood of each edge. Add a partition of the whole vertex set into at most $3n/B$ sets of size at most $B$ using blocks of size $\lfloor B\rfloor$. Keep all marks even when their endpoints disappear. For a mark $e$ let $S_e$ be its original set and $s_e$ the current number of survivors in it. The number of marks is at most $e^{4H}$.

Use $J_*$ steps of size $d=X/J_*$ with $J_*$ sufficiently large. At step $\ell$ put $a=(1-d)^\ell$, $b=Ba$. We can take $d\le e^{-10H}$. Thus $b\ge\exp(H/(200L))$ throughout. At the first time any $s_e\ge 2b$, record one such mark by a fixed tie rule and empty that path. Just before emptying, the crossing mark has size at most $2b/(1-d)$, and the partition gives order at most $7na$. Before a crossing the order is at most $6na$ and every current edge codegree is at most $2b$.

Let $N,M$ be expected order and twice expected edges after emptying crossed paths. Define
$$
 q=FN/n,\qquad J=\frac{(N/n)^2-M/(nF)}{a^2}.
$$
Stop the entire chain at the first deterministic step with $J<1/(100L)$, or at the end. On a current path with vertex degrees $d_v$, select vertex $v$ with probability $d/q$ and remove its closed neighborhood, or discard just $v$ with probability $d(q-d_v)_+/q$. All these events are disjoint and the residual probability does nothing. The notation $d/q$ uses the step size. These probabilities are valid since before the stop
$$
 Fa/(10\sqrt L)\le q\le Fa.
$$
The lower bound follows from $J$, the upper bound from $N\le na$ by induction since each vertex is removed with probability at least $d$. Each step earns $dn/F$ expected independent vertices.

Here is the cost of running this chain. Let $T$ count expected ordered triangles in the current state. The two moment identities from [the quadratic potential](two-hit.md#the-quadratic-potential), with the extra triangle discard coefficient zero, give before emptying the next crossings
$$
 J_{\rm next}\ge\frac{(1-2d)J-d(2N+T/q)/(nFa^2)}{(1-d)^2}.
$$
Indeed the first-order contribution left over from degree excess is nonnegative and the second-order term from squaring the new $N$ is nonnegative. Since $M\le nFa^2$, $T\le 2bM$, $2b/q\le p$, and $J\le1$, the total loss is $O(Hp+Hd+H\exp(-H/(200L)))=o(1/L)$. On emptying a path the edge loss helps. The expected order loss is at most $7na_{\rm next}$ times the probability of a first crossing at that step. As the pre-cleanup mean order is at most $na_{\rm next}$, the additional total cost is at most $14P$, with $P$ the probability of a crossing by the deterministic stop. Since $J_0\ge1/(10L+1)$, it suffices to rule out $P\ge L^{-2}$.

## Two information budgets

Assume $P\ge L^{-2}$. The random label is the recorded mark if a crossing occurs, and a null symbol otherwise. Use the history of the chain including the identity of each move. For a current history before a crossing let $\pi_e$ be the conditional probability of label $e$ for each non-null mark. Write $\mathbf E_i$ for averaging over the next move $i$ at that history, including the idle move, and $r_e(i)=\pi'_e(i)/\pi_e$, with value one at zero prior mass. A prime indicates the posterior after observing the move, including its crossing test. At a crossing use the surviving set just before emptying for the terminal accounting. At a non-crossing final stop all non-null posteriors vanish. Sums over time below include the outer expectation and only histories still active.

Put $\Phi(r)=r\log r-r+1$, with $0\log0=0$. Telescoping the entropy of the label and dropping the nonnegative null contribution gives
$$
 I:=\sum_\ell\mathbb E\mathbf E_i\sum_e \pi_e\Phi(r_e(i))
 \le P(4H+\log(1/P)+1)=O(PH). \tag{2}
$$
Indeed the probabilities are martingales, so the linear terms cancel, and the initial label entropy is at most binary entropy plus $4HP$.

At a live vertex $v$ set $h_v=\sum_{e:v\in S_e}\pi_e$. Let $D_v(i)$ be the indicator that the actual move removes $v$, before any path cleanup. Set $\rho_v=d/\mathbf E_i D_v\le1$, $f_v(i)=\rho_v D_v(i)$. Thus $\mathbf E_i f_v=d$. Define
$$
 A=\sum_\ell\mathbb E\frac1b
 \sum_{v\ {\rm live}}\mathbf E_i f_v(i)(h_v-h'_v(i))_+ .
$$
Here $h'_v$ uses the original membership even on moves removing $v$. Tracking $\sum_v h_v/b$ until the individual stop gives
$$
 2P\le P+A/(1-d),\qquad A\ge (1-d)P. \tag{3}
$$
The initial value is at most $P$, the final value at least $2P$. In one step, upper bound surviving mass by using $1-f_v$ in place of $1-D_v$ and divide by $b(1-d)$. We also have $\sum_v h_v/b\le2\sum_e\pi_e$, whose outer expectation on active histories is at most $2P$.

Set $\tau=t^{-10}$ and take the concave function $\psi$ with $\psi(0)=0$, $\psi'(u)=1+\log((1+\tau)/(u+\tau))$ for $0\le u\le1$. This derivative lies between one and $O(L)$. The following is the budget for a **single page**, including the moves that destroy it:
$$
 I_1:=\sum_\ell\mathbb E\frac1b\sum_{v:h_v\ge\tau}
 \mathbf E_i\frac{(h_v-h'_v(i))_+^2}{h_v}
 \le O(L)(P+A). \tag{4}
$$
To see it, put $u=h_v$, $v'=h'_v(i)$ and $T_*=\psi(u)+\psi'(u)(v'-u)$. Concavity gives $T_*\ge\psi(v')\ge0$. On a non-killing move the gap $T_*-\psi(v')$ is at least $(u-v')_+^2/(2(u+\tau))$ by integrating $-\psi''$. On a killing move the uncounted fraction $(1-\rho_v)T_*$ is at least $(1-\rho_v)(u-v')_+^2/(2(u+\tau))$ as well. Consequently
$$
 \mathbf E_i(1-D_v)\psi(v')
 \le (1-d)\psi(u)+\psi'(u)\mathbf E_i f_v(u-v')_+
 -\mathbf E_i(1-f_v)\frac{(u-v')_+^2}{2(u+\tau)} .
$$
After dividing by $b(1-d)$ the potential telescopes, starts at $O(L)P$ and ends nonnegative. For $u\ge\tau$ the missing $f_v$ part of the square divided by $u$ is paid by $f_v(u-v')_+$. This proves (4).

## Sampling several marks through one page

Use $k_0=\lfloor H/(10^5L^2)\rfloor$. At each active history give a live vertex with $h_v\ge\tau$ mass $h_v/b$. Given this vertex, sample $k_0$ marks independently from $\pi_e{\bf1}_{v\in S_e}/h_v$. This is a finite measure, with expected total mass at most $2P$ per step. Given the tuple $\mathbf e$, denote the law of the vertex by $\nu$, and let $F_{\mathbf e}(i)=\sum_v\nu_v f_v(i)$. Except for tuples of total mass at most $\exp(-H/(500L))$ per history, we have
$$
 \max_v\nu_v\le\exp(-H/(500L)),\qquad
 \mathbf E_i F_{\mathbf e}(i)^2\le C d p . \tag{5}
$$
For the first assertion the tuple mass is $(\prod_j\pi_{e_j})Z/b$, where $Z$ sums $h_v^{1-k_0}$ over its eligible common pages. Tuples with $Z<b\exp(-H/(500L))$ have the stated total mass bound. For the rest use $\tau^{-k_0}\le\exp(H/(10^4L))$ and the lower bound on $b$.

For the second assertion put $c_{vu}=\mathbf E_i f_v f_u/d$. This kernel lies in $[0,1]$, and on edges it is at most $(2b+2)/q\le p$, counting closed neighborhoods. With $j=\lceil L\rceil$ the [shared-center count](shared-centers.md#counting-all-shared-centers) in weighted form gives
$$
 \sum_{v,u}\nu_v\nu_u c_{vu}^j
 \le t\left(\sum_v\nu_v^2+p^j\right).
$$
Indeed for each of $j$ draws with measure $\Pr(i)/d$, retain vertex $v$ independently given $i$ with probability $f_v(i)$. Intersect the retained sets and apply the weighted random-order inequality $(\sum w_v)^2\le t(\sum w_v^2+\sum_{vu\ {\rm ordered\ edge}}w_vw_u)$ with weights $\nu_v$ on the intersection. This inequality follows by transferring weight between adjacent vertices to minimize the quadratic expression at fixed total mass until the support is independent. Each diagonal has total integrated probability one and contributes at least $\nu_v^2 c_{vv}^j$ to the left. Jensen and $\exp(-H/(500L))\le p^j$ give (5). This argument requires no bound on individual degrees.

## Truncation and the quantitative obstruction

For $K\ge e^2$ put $g_e(i)=1-\min(r_e(i),K)$ and
$$
 T_K=\sum_\ell\mathbb E\mathbf E_i\sum_e\pi_e(r_e(i)-K)_+ .
$$
On each sampled tuple put $G_{\mathbf e}(i)=(k_0^{-1}\sum_{e\in\mathbf e} g_e(i))_+$ with multiplicities. The positive part of the untruncated conditional mean at $v$ is $(h_v-h'_v)_+/h_v$. Jensen bounds it by the conditional expectation of $G_{\mathbf e}$ given $v$. The vertices below $\tau$ contribute at most $6H\tau n/B=o(P)$ to $A$. On exceptional tuples use $G_{\mathbf e}\le1$, $\mathbf E_i F_{\mathbf e}=d$, so their cost is also $o(P)$. On the other tuples apply Cauchy over time, histories, tuples and moves using (5). Writing $\int$ for summation against the tuple mass at a history, this yields
$$
 A\le o(P)+\left(CPHp\sum_\ell\mathbb E\int\mathbf E_i G_{\mathbf e}^2\right)^{1/2}. \tag{6}
$$
For fixed $v,i$, the positive part of the clipped mean is at most
$$
 (h_v-h'_v)_+/h_v+
 \min\left(1,\frac{\sum_{e:v\in S_e}\pi_e(r_e-K)_+}{h_v}\right).
$$
The conditional variance of the empirical mean is at most the conditional second moment of $g_e$ divided by $k_0$. Use $(1-\min(r,K))^2\le 2K\Phi(r)$, obtained by integrating $\Phi''=1/r$ up to $K$ and then monotonicity. Squaring the preceding bound and using that the positive part is 1-Lipschitz gives
$$
 \sum_\ell\mathbb E\int\mathbf E_i G_{\mathbf e}^2
 \le C\big(I_1+T_K+KI/k_0\big).
$$
Here the tail and variance terms are summed using $s_e/b\le2$ before crossing. Consequently, for $a_*=A/P$,
$$
 a_*\le o(1)+
 C\sqrt{Hp\big[L(1+a_*)+T_K/P+K L^2\big]}. \tag{7}
$$
All constants are absolute. In particular $a_*\ge1-d$ forces
$$
 1\le C' Hp\big(L+T_K/P+K L^2\big). \tag{8}
$$

**Unconditional estimate.** Take $K=\sqrt H$. By (2) and $\Phi(r)\ge r(\log K-1)$ for $r>K$, $T_K/P=O(H/L)$. Also $\sqrt H L^2=o(H/L)$. Thus the right side of (8) is at most $C''H^3/(t\sqrt L)$. Choosing $c$ sufficiently small contradicts (8). This proves the row estimate.

**Sufficient condition for the half exponent.** Suppose that in the same stopped chains whenever $P\ge L^{-2}$ one has, uniformly,
$$
 K=t^{o(1)},\quad K\ge e^2,\qquad T_K/P\le t^{o(1)}. \tag{9}
$$
Then $H\le t^{1/2-\epsilon}$ contradicts (8). A useful reformulation is that $T_K/P$ is the conditional expected sum, given a crossing, of $(1-K/r_e(i))_+$ along the realized trajectory for the revealed mark. This follows by change of measure on each next move. Thus an obstruction needs many steps with a large increase in the posterior of the eventual witness. No bound on the largest individual jump is needed.

**Why the direct entropy bound stops.** One cannot generally replace the truncated second moment with $O(\Phi(r))$ uniformly in $K$. For a uniform label on $M$ symbols, reveal the exact label. At each outcome one ratio equals $M$ and all others vanish. The average square of $1-r$ is $M-1$, whereas the average entropy cost is $\log M$. Revealing independent coordinates one at a time can repeat this example. This is an obstruction for generic information inequalities. It does not realize the deletion process. The open question is whether the sets of pages attached to actual edges can realize such repeated jumps while contributing substantially to the loss in (3).

### A weaker sufficient condition using only coincident jumps

One can replace $T_K$ in (7) and (8) by
$$
 C_K=\sum_\ell\mathbb E\frac1b\sum_{v:h_v\ge\tau} h_v\,
 \mathbf E_i\left[\min\left(1,
   \frac{\sum_{e:v\in S_e}\pi_e(r_e(i)-K)_+}{h_v}
 \right)^2\right].
$$
This keeps the square in the proof of (7) instead of bounding it by the first power. In particular $C_K\le2T_K$. Expanding the square before clipping would count pairs of jumping marks sharing the same page. Dispersed jumps with small total excess through each page have less effect.

For instance, take $K=L^2$ and suppose (8) holds at $H\le t^{1/2-\epsilon}$. Then $C_K/P\gtrsim t/(H^2\sqrt L)$. Write $z$ for the clipped quantity being squared. For any $0<\delta<1$, the terms with $z\le\delta$ contribute at most $2\delta T_K$. By (2) one may take $\delta$ a sufficiently small absolute constant times
$$
 \min\left(1,\frac{t\log L}{H^3\sqrt L}\right)
$$
and still retain at least half the required lower bound from $z>\delta$. Thus a proof only needs to exclude substantial, repeated concentration through common pages. The criterion $C_K/P=t^{o(1)}$ (or smaller) would suffice.

### Finite check

The small-graph diagnostic holds the degree target fixed at three and uses a coarser mesh to force actual crossings. It computes the posterior by backward recursion. The mass and crossing inequalities use rational arithmetic. The concave potential uses logarithms with a tolerance of $10^{-12}$. Priority-one broker job `first_crossing_1215` exited 0 on eight graphs, with 1,895 states, 318 crossing states, 3,623 page inequalities and 651 next-move ratios exceeding eight. Six graphs had positive tail cost. The check tests the accounting in (3) and (4), leaving (9) open.

## Ramsey induction

Use the [verified induction with savings](shared-centers.md#spending-the-row-savings) through $i\le t^{1/20}$, where the cubic range holds for large $t$. For later rows write $U=V_{i-1}$ and $D_i=tV_{i-1}/V_i$. The same elementary row estimates hold here. Indeed $3\log(iL)+\log L\le L$ was used to invoke the earlier independence estimate. For positivity of $w_i=iL-(i+5)\log(iL)$ only $1\le w_i\le iL$ is needed. For $i\ge10$ this follows from $\log(iL)\le (1/2+o(1))L$, and the finitely many smaller indices are immediate. As before,
$$
 i(L-\log(iL))+0.99(i-1)\le H=\log U\le iL,\qquad
 D_i\le w_i+0.82i,\qquad D_{i-1}\le H .
$$
In particular $H\ge t^{1/25}$ in the new rows. If $m^3L^{5/2}\le ct$, then $H^3\le ct\sqrt L$. In the conditional range $m\le t^\beta$, $\beta<1/2$, one has $H\le t^{1/2-\epsilon}$ for a fixed $\epsilon>0$.

In an avoiding graph the vertex and edge links give mean degree at most $U$ and edge codegrees at most $V_{i-2}=UD_{i-1}/t\le B$. If $n<U$ the conclusion is immediate since $D_i<t$. Otherwise the row estimate gives
$$
 \alpha\ge \frac{Xn}{F}\ge\frac nU(H-0.11i)\ge\frac{nD_i}{U}.
$$
The last inequality uses the displayed lower bound on $H$ and the spare $0.99-0.82-0.11>0$. As $\alpha<t$, this proves $n<V_i$ and closes the induction.
