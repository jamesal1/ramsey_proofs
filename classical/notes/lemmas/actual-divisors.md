# Direction B with the actual row divisors

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft, 15 December 2026. Proof flow. This refines the mathematical [common-page proof](clique-crossing.md). The [earlier Lean theorem](../../../off-diagonal/Discard/HalfBound.lean) has the saving coefficient $4/5$. The new Lean theorem compares the log order directly with the ideal recurrence. The explicit series calculation below remains outside Lean.

## Result

Write $L=\log t$, $m=k-2$, $w_i=iL-(i+5)\log(iL)$, $P_0=t$ and $P_i=tP_{i-1}/w_i$. For $m=\lfloor t^\beta\rfloor$, fixed $0<\beta<1/2$, let $\lambda=1-\beta$ and $C=1-\log\lambda$. The bound proved below is $R(m+2,t)\le\lceil V_m\rceil$ with
$$
 \boxed{\displaystyle
 \log\frac{P_m}{V_m}
 = \frac{C}{\lambda}\frac{m}{L}
 +\frac{(C+1)\log L-(C+2)^2/2}{\lambda^2}\frac{m}{L^2}
 +O_\beta\left(\frac{m(\log L)^2}{L^3}\right).} \tag{1}
$$
The coefficient of $m/L$ is the predicted one. The second term includes the cost of feeding the smaller ceilings back into later rows. These are expansions of our upper bound, with no assertion of equality for the Ramsey numbers.

There is also a uniform version for $L^{14}\le m$ and $m^2L^5\log L\le e^{-100}t$. In (1) use $\lambda=1-(\log m)/L$ and $C=1-\log\lambda$, with an absolute error constant. For fixed polynomial growth the scalar differential equation below describes the log bound to every fixed order in $1/L$.

## A smaller reserve in the independence bound

Use the notation and graph assumptions of [the graph estimate](clique-crossing.md#the-graph-estimate-and-the-stopping-rule). Explicitly, $U=e^H\le n$, mean degree at most $U$, $\alpha\le t$, $p=4H/t$, $r=\lceil L\rceil$, edge codegrees at most $Up$ and common neighborhoods of $r$-cliques of order at most $B=Up^{r-1}$. For all sufficiently large $t$ suppose
$$
 L^9\le H\le\sqrt t,\qquad L^5\le Z\le H/L^3,\qquad
 H^2L^3\log(H/Z)\le 3e^{-100}t .
$$
Set
$$
 \eta=1/H+512Hp,\qquad F=U(1+\eta),\qquad X=H-Z .
$$
Then
$$
 \alpha\ge \frac{nX}{F}
 \ge\frac nU\left(H-Z-1-2048H^3/t\right). \tag{2}
$$

Here are the details of the parameter changes. We use the finite mesh proof in the note, including its partition into marks and clipped posterior argument. The estimates below specify the dependence on the reserve, which matters when the old fixed fraction of $H/L$ is removed.

### Degree and triangle costs

Use mesh size $d\le e^{-10H}$ with integer $X/d$, time $x=\ell d$, $a=(1-d)^\ell$, $b=Ba$. As before empty paths at the first mark reaching $2b$ and record the mark and the state before emptying. We still have $\log b\ge0.99(H-x)$ since $H-x\ge L^5$. The random-order bound gives $n\le t(U+1)$, so $n/B\le e^{2L^2}$ and the list has at most $e^{5HL}$ marks. Before crossing every path has order at most $6na$, edge codegrees at most $6Upa$ and common neighborhoods of $r$-cliques of order at most $2b$.

Use the same selection and discard probabilities with $q=FN/n$, where $N,M,T$ denote expected order, twice the edge count and ordered triangle count. Stop at $X$ or at the first deterministic time
$$
 J=((N/n)^2-M/(nF))/a^2<\eta/4 .
$$
Initially $J\ge\eta/(1+\eta)\ge\eta/2$. Before stopping $N\le na$, $q\ge Fa/(2\sqrt H)$ and $M\le Nq$. The last inequality also occurs in the [relaxed independence argument](clique-branching.md#independence-with-a-relaxed-cap). Retaining it gives the following bound for the triangle term.
$$
 \frac{T}{qnFa^2}\le\frac{6UpaM}{qnFa^2}
 \le 6p\,\frac UF\,\frac{N}{na}\le6p.
$$
In particular there is no inverse power of the reserve here. The total loss in $J$ from the mesh, vertex and triangle terms is at most $O(Hd+He^{-Z})+12Hp$. Indeed the per-step loss before cleanup is at most $(d^2+ d(2N+T/q)/(nFa^2))/(1-d)^2$ by the old update, since $J\le1$. Emptying crossing paths costs at most $14P$ in total, with $P$ the probability of a crossing by the deterministic stop. Thus $P<H^{-2}$ suffices to exclude a deterministic stop before $X$. Every active step earns $dn/F$ expected selections across the law, including the weight of emptied paths through the definition of $q$.

### Diffuse samples and the crossing probability

The [weighted clique test](clique-crossing.md#a-weighted-clique-test) still gives fewer than $qt^{-3}$ centers with $\nu(N[v])>u=e^{12}p$ for every probability law with largest atom at most $e^{-L^5/2}$. Indeed for $l=\lceil L^3\rceil$, $z=u/2$ the atom condition follows from $\log M_0=O(L^2)$ and $l\log(1/z)=O(L^4)$. The current clique cap $D=2b$ satisfies $D\le4\sqrt H\,q p^{r-1}$, so for a set of centers of size at least $qt^{-3}$,
$$
 \frac{D}{qt^{-3}z^r}\le4\sqrt H\,t^3p^{-1}(2e^{-12})^r\le e^{-6L}.
$$
The same contradiction follows on raising to $l$. This uses $H\le\sqrt t$ and does not require the old polynomial lower bound on $H$.

Suppose $P\ge H^{-2}$. Keep the quantities $I,A_*,I_1$ of [the two entropy telescopings](clique-crossing.md#information-at-a-page), with $\tau=e^{-10L^2}$. Their proofs give
$$
 I\le 10PHL,\quad A_*\ge (1-d)P,\quad I_1\le100L^2(P+A_*).
$$
Indeed the label entropy costs at most $P(5HL+1+\log(1/P))$, the page derivative is at most $12L^2$, and for $h_v\ge\tau$ the tangent gap pays at least $(h_v-h'_v)_+^2/(4h_v)$ on surviving fractions. The missing fraction costs at most $A_*$. These bounds only use the crossing threshold, the mark count and the deletion probability floor.

Use $k_x=\lfloor(H-x)/(1000L^2)\rfloor$ independent marks through a page as in [the conditional law](clique-crossing.md#the-conditional-page-distribution). Except for tuple mass at most $e^{-(H-x)/4}$ at each history, the conditional maximum atom is at most
$$
 \tau^{-k_x}e^{(H-x)/4}/b\le e^{-0.7(H-x)}\le e^{-L^5/2}.
$$
For each good tuple the conditional hit fraction has move mean $d$ and exceeds $u$ with probability at most $dt^{-3}$. The discarded small page weights, exceptional tuples and exceptional centers cost at most
$$
 6H\tau n/B + H e^{-Z/4}+2PHt^{-3}=o(P)
$$
in total. In the [clipped estimate](clique-crossing.md#paying-for-simultaneous-jumps), write $F_*$ for the retained hit fraction and $\mathcal E$ for the integral over steps, histories, moves and page samples. Its bounds become
$$
 \mathcal E F_*^2\le2uPH,\qquad
 \mathcal E(F_*^2/k_x)\le4000uPL^2\log(H/Z).
$$
The latter uses the left Riemann sum for $1/(H-x)$. Put $a_*=A_*/P$. Applying Cauchy to the page change and the sampling error, and the first moment bound to the clipped tail, gives
$$
 1-d\le a_*\le o(1)
 +\sqrt{200uHL^2(1+a_*)}
 +40uHL+\sqrt{320000uHL^3\log(H/Z)} .
$$
The first two displayed error terms after $o(1)$ divided by $a_*$ tend uniformly to zero. The last term is below $1/100$ by the hypothesis and $u=4e^{12}H/t$. This is impossible, proving (2).

## The recursive ceiling

Assume $m^2L^5\log L\le e^{-100}t$. Use $i_0=\lceil L^9\rceil$ and $V_i=P_i$ through $i_0$. For $i>i_0$ define
$$
 H_i=\log V_{i-1},\qquad
 Z_i=\begin{cases}
 L^5 & H_i^2 L^4\le e^{-100}t,\\
 H_i/L^3 & \text{otherwise},
 \end{cases}
 \qquad
 D_i=H_i-Z_i-1-2048H_i^3/t,\qquad V_i=tV_{i-1}/D_i. \tag{3}
$$
Set $D_i=w_i$ in the initial rows. This recurrence uses only $i,t$ and the preceding ceiling.

We prove that $V_i$ is a strict upper bound on the order of any $K_{i+2}$-free graph with $\alpha<t$. The initial statement follows from [ramsey_uniform](../../../off-diagonal/Discard/HitProduct.lean) since $i_0^{20}\le t$ eventually, with $V_0=t$ immediate. Inductively $1\le D_j\le jL$ on the preceding rows. Hence
$$
 iL/3\le i(L-\log(iL))\le H_i=iL-\sum_{j<i}\log D_j\le iL .
$$
In particular $H_i\ge L^9$ and $H_i^2L^3\log L\le e^{-100}t$. In the first case for $Z_i$, $\log(H_i/Z_i)\le L$ and in the second it is $3\log L$, so (2) applies in both. We have $D_i/H_i=1-O(L^{-3})$, proving the divisor bounds at $i$.

For the graph at row $i$, every degree is at most $U=V_{i-1}$. For $a=2$ or $r$, the common neighborhood of any $a$-clique has order at most
$$
 V_{i-a}=U\prod_{j=i-a+1}^{i-1}(D_j/t)
 \le U(4H_i/t)^{a-1}.
$$
This proves both caps without any monotonicity assumption on the reserve. For $n<U$ the claim follows from $D_i<t$. Otherwise (2) gives $\alpha\ge nD_i/U$ and hence $n<V_i$, as required.

## Averaging the gains

Here all sums over row indices start at 1. Put
$$
 a_i=L-\log(iL),\qquad b_i=1-\log(a_i/L).
$$
Throughout the range $a_i\ge L/3$, $b_i=O(1)$. For the large rows write $D_i=H_i(1+O(L^{-3}))$. To justify two substitutions in this implicit formula, the crude bounds $D_j\asymp jL$ give
$$
 H_i/i=a_i+O(1+L/i),
 \qquad
 \frac1i\sum_{j<i}\log(jL)=\log(iL)-1+O(L/i).
$$
Here $D_j\asymp jL$ holds for the initial rows as well. For $j\le i_0$ use $D_j/j=a_j-5\log(jL)/j$ directly. Thus uniformly $\log(D_j/j)=\log a_j+O(1/L+1/j)$. The first substitution gives
$$
 H_i/i=a_i+b_i+O(1/L+L/i),
$$
using $a_j=a_i+\log(i/j)$ and $\sum_{j<i}\log(i/j)\le i$. Consequently
$$
 \log(D_j/j)=\log a_j+b_j/a_j+
 O\left(L^{-2}+1/j+{\bf1}_{j\le i_0}/L\right).
$$
For the next substitution use $\sum_{j<i}\log(i/j)=i+O(\log i)$ and $\sum_{j<i}\log^2(i/j)\le2i$ by integration. Taylor expansion on $[L/3,L]$ gives
$$
 \frac1i\sum_{j<i}\log(a_j/L)=\log(a_i/L)+1/a_i+O(L^{-2}+L/i),
 \qquad
 \frac1i\sum_{j<i} b_j/a_j=b_i/a_i+O(L^{-2}+1/i).
$$
The actual logarithmic height and the new divisor therefore satisfy, for $i>i_0$,
$$
 D_i/i=a_i+b_i-\frac{1+b_i}{a_i}
 +O\left(L^{-2}+L/i+i_0/(iL)\right).
$$
Taking the log relative to $w_i/i$ gives
$$
 \log(D_i/w_i)=\frac{b_i}{a_i}
 -\frac{1+b_i+b_i^2/2}{a_i^2}
 +O\left(L^{-3}+1/i+i_0/(iL^2)\right). \tag{4}
$$
In the sum to $m$ the errors, including restoring the first $i_0$ main terms, total $O(m/L^3+L^{10})$. Write $A=a_m$ and $b=b_m$. The derivative of $(1-\log(a/L))/a$ is $-(1+b(a))/a^2$, where $b(a)=1-\log(a/L)$. The average shift $a_i-A=\log(m/i)$ has mean $1+O(L/m)$ and bounded second moment. Thus
$$
 \log(P_m/V_m)=
 m\left(\frac bA-\frac{(b+2)^2}{2A^2}\right)
 +O(m/L^3+L^{10}). \tag{5}
$$
The two copies of $1+b$ in the second coefficient come from the recursion and from averaging over the rows. Substituting $A=\lambda L-\log L$ proves (1). For fixed $\beta$ the floor in $m$ changes $\lambda$ by $O(1/(mL))$, which the remainder absorbs.

## A scalar description to all orders

For a complementary check, let $y(1)=L$ and
$$
 y'(x)=L-\log y(x),\qquad
 \int_L^{y(x)}\frac{ds}{L-\log s}=x-1 .
$$
For $1\le x\le m+1$ we have $xL/3\le y(x)\le xL$ by the differential equation. On the large rows the update for $H_{i+1}$ is $f(H_i)+\log(H_i/D_i)$ with $f(s)=s+L-\log s$. The derivative of $f$ lies in $[0,1]$ on $s\ge1$, so errors do not amplify. Since $|y''(x)|=y'(x)/y(x)\le3/x$, one Euler step has error $O(1/i)$. When $m^2L^6\le e^{-100}t$ all the $Z_i$ equal $L^5$ in the large rows. Starting with an error at most $O(L^{10})$ after the initial rows and summing gives
$$
 |\log V_m-y(m+1)|\le
 O\left(L^{10}+\sum_{i>i_0}^m \left[\frac1i+\frac{L^5}{iL}+\frac{i^2L^2}{t}\right]\right)
 =O\left(L^{10}+\frac{m^3L^2}{t}\right).
$$
For each fixed $0<\beta<1/2$ this is $o(m/L^q)$ for every fixed $q$. The continuous equation therefore retains the higher-order terms of the new ceiling.

For a direct check of (5), put $a=L-\log(xL)$, $b=1-\log(a/L)$. The trial solution
$$
 y_*(x)=x\left(a+b-\frac{1+b}{a}+\frac{3+2b+b^2/2}{a^2}\right)
$$
has both $y_*'(x)$ and $L-\log y_*(x)$ equal to
$$
 a+b-1-b/a+(1+b+b^2/2)/a^2+O(L^{-3}).
$$
Since the right side of the differential equation decreases with $y$, the residual integrates to an error $O(L+m/L^3)$ including the initial discrepancy. Evaluating at $m$ instead of $m+1$ also costs $O(L)$. Independently, expanding the original sum $\sum_{i\le m}\log w_i$ yields
$$
 \log P_m=m(A+b_m-1/A+1/A^2)+O(L^3+m/L^3).
$$
Here replacing $w_i$ by $ia_i$ costs $O(L)$ in total, and the first three moments of $\log(m/i)$ averaged over $i\le m$ are $j!+O(L^j/m)$ for $j=1,2,3$ by integral comparison. Subtracting gives the same $(b_m+2)^2/2$ in (5).

## Numerical check and scope

recorded check `actual_divisors_1215b` on 15 December 2026 checked the two continuous expansions. In $x=m e^{-s}$ coordinates, integrate $Y=y(x)/x$ and the analogous baseline $W$ from $s=\beta L$ down to zero with both initial values $L$. Their right sides in increasing $s$ are $Y-A-s+\log(Y/L)$ and $W-A-s+\log((A+s)/L)$, respectively. Fourth-order Runge–Kutta with steps $0.05$ and $0.025$ tested $\beta=0.1,0.2,0.3,0.4$ and $L=1000,4000,16000$. The second term in (1) reduced the absolute error in $L(W-Y)$ in all 24 runs. At $L=16000$ the ratio of the observed correction to the predicted one ranged from $1.000606$ to $1.000905$. This checks the expansion numerically. The graph bound depends on the proof above.

Tracking the available logarithm produces the extra $m/L$ and smaller terms. A fixed positive gain in the relative independence coefficient, or a different obstruction to graphs near these ceilings, would still be needed for the proposed direction C saving.
