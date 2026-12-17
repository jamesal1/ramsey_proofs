# One recurrence for fixed and growing clique sizes

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


15 December 2026. [Lean statements](../../../off-diagonal/Discard/AdaptiveBound.lean) · [Finite comparisons](../../../off-diagonal/Discard/AdaptiveProduct.lean) · Proof flow

## Verified bound

Write $m=k-2$, $L=\log t$ and assume $t\ge\exp(\exp 5000)$ and $m^2L^5\log L\le e^{-100}t$. Start both sequences at $x_0=b_0=L$. Set
$$
 b_{i+1}=b_i+L-\log b_i,\qquad
 x_{i+1}=x_i+L-\log(x_i-\ell(x_i)).
$$
The [loss](../../../off-diagonal/Discard/AdaptiveWindow.lean) is the first applicable entry below.

| Condition on $H$ | $\ell(H)$ | Extra clique size |
|---|---|---|
| $H=L$ | $4$ | Triangle-free base |
| $12\log H\le L$ and $H+\log H\le 2L+2$ | $3\log H+1010$ | None |
| $12\log H\le L$ | $5\log H+1010$ | None |
| Otherwise | $\max(102400 L,640000H^3/t)$ | $32$ if $\ell(H)<100L^3$, otherwise $\lceil L\rceil$ |

The theorem `Discard.ramsey_adaptive` gives the forcing statement and
$$
 R(m+2,t)\le\lceil e^{x_m}\rceil,\qquad
 0\le x_m-b_m\le
 \min\left\{9830400\,\frac{\log((m+1)L)\log(m+1)}L,\ 102400L\right\}
 +1280000\,\frac{m^3 L^2}{t}.
$$
These inequalities compare **upper bounds**. They give no lower bound on $R$.

## Why the same induction works

Take $H=x_i$, $U=e^H$. Above the triangle-free base, the independence theorem assumes $3L/2\le H$, $H^2L^3\log L\le e^{-100}t$, order $n\ge U$, $\alpha\le t$, average degree at most $U$, and edge codegrees at most $UH/t$. If the table specifies an extra size $r$, each $r$-clique must have at most $U(4H/t)^{r-1}$ common neighbors. It gives $\alpha\ge(n/U)(H-\ell(H))$.

In the [row induction](../../../off-diagonal/Discard/AdaptiveRows.lean), every earlier ratio satisfies $e^{x_h-x_{h+1}}=(x_h-\ell(x_h))/t\le H/t$ for $h<i$. Apply the earlier rows in common neighborhoods to get both caps. The extra size only occurs when $H$ is so large that $i\ge\lceil L\rceil$. The bounds $L+iL/2\le x_i\le(i+1)L$ ensure all the degree hypotheses. If $n<U$ the next ceiling holds automatically. Otherwise $\alpha<t$ and the independence theorem give $n<tU/(H-\ell(H))$.

Two comparisons explain the minimum. Write $D=x_i-\ell(x_i)\ge1$ and $E_i=x_i-b_i$. The map $y\mapsto y-\log y$ is increasing on $[1,\infty)$, so $E_i\ge0$. The increment is bounded above by $\log(x_i/D)\le 2\ell(x_i)/x_i$. Summing with $\ell(H)\le1228800\log H+640000H^3/t$ gives the first estimate. For the second, if $D\ge b_i$ then $E_{i+1}\le E_i$. If $D<b_i$, monotonicity gives $E_{i+1}\le\ell(x_i)$. Thus a loss up to $102400L$ can be absorbed in a single allowance. For any larger loss only the cubic term applies and the increment is at most $1280000(mL)^2/t$.

## Consequences and scope

- The verified theorem `Adaptive.product` compares **each unrounded row** with the [discounted product](clique-crossing.md). Early on, $x_i\ge(i+1)L-i\log((i+1)L)$ suffices. Later, $x_i\ge(i+1)L-(i+1)\log((i+1)L)+i$ pays for the discount. The verified `Adaptive.five` also gives
$$
 e^{x_3}\le\frac{t^4}{(L-4)(2L-4\log L-1020)(3L-7\log L-1030)}.
$$
  This recovers the [quantitative correction at five](two-hit.md). The capped estimate improves the finite error in the ideal recurrence by replacing $Y=2(m+102401)L$ with $mL$ in its slope and removing the extra room needed for $Y$.
- For fixed $m$, $x_m-b_m=o(1)$. In fact the first estimate gives $e^{x_m}=(1+o(1))e^{b_m}$ whenever $\log(m+1)=o(\sqrt L)$. In the smaller range $m=o(L/\log L)$ one also has $e^{x_m}\sim t^{m+1}/(m!L^m)$. For any fixed $0<\alpha\le\beta<1/2$ and $r\ge0$, the error is $o(m/L^r)$ on $[t^\alpha,t^\beta]$.
- Expanding the recurrence by hand for fixed $m\ge2$ gives
$$
 e^{x_m}=\frac{t^{m+1}}{m!L^m}
 \left(1+(m+4\mathcal H_m-6)\frac{\log L}{L}+O_m(1/L)\right),
 \qquad \mathcal H_m=\sum_{j=1}^m 1/j .
$$
  Indeed $x_{j-1}=jL-(j-1)\log L+O_j(1)$, and the divisor losses have coefficients $0,3,5,5,\ldots$ on $\log L$. Summing the relative corrections gives $2+\sum_{j=3}^m(j+4)/j$. This yields $2$ at four and $13/3$ at five. This expansion and the preceding asymptotic deductions are consequences on paper of the finite comparison. The bound does not achieve a positive saving below $b_m$ or include the sharper [adaptive degree draft](adaptive-degree.md).

## How much of the potential can be shared?

The Lean proof above uses [two hits](../../../off-diagonal/Discard/HitBound.lean) at small $H$ and [conditional sampling](../../../off-diagonal/Discard/IdealWindow.lean) at large $H$. It retains their separate crossing proofs. The extra [entropy drift lemma](../../../off-diagonal/Discard/AdaptiveEntropy.lean) verifies the common step below. The rest of this section is a mathematical derivation of an alternative small-$H$ argument with absolute constants.

For expected remaining order $N$ and ordered edge count $M$, use $q=FN/n$ and
$$
 J=e^{2x}\left((N/n)^2-M/(nF)\right).
$$
For each mark $e$, let $\pi_e$ be the conditional probability that it will be the first mark to cross, breaking ties deterministically. The sum is at most one. Write $A_{ve}$ for the weight of vertex $v$ in mark $e$, $h_v=\sum_e A_{ve}\pi_e$, and $s(p)=-p\log p$ with $s(0)=0$. The [crossing potential](../../../off-diagonal/Discard/CrossDrift.lean) is
$$
 \mathcal R=\frac1b\sum_{v\ {\rm live}}(h_v+\beta s(h_v))
       +\gamma\sum_e s(\pi_e)-C\sum_e\pi_e .
$$
The large-$H$ proof uses positive $\beta$ to control marks sharing a vertex. It draws $\lceil(H-x)/(100L^2)\rceil$ labels through a vertex, and uses the extra clique size to control large hits. See the rank and cost choices.

### Zero page entropy

Set $\beta=0$. For step size $0<d\le1/2$, write $z_e=\sum_{v\ {\rm live}} A_{ve}/b$. Suppose a normalized hit $Z_e\ge0$ satisfies
$$
 (1-d)z'_e\le z_e-Z_e,\qquad
 \mathbb E Z_e\ge d z_e,\qquad \mathbb E Z_e^2\le u .
$$
All expectations here are conditional on the current history. Then $\mathbb E\mathcal R'\le\mathcal R$ whenever $\gamma>0$ and $C'-C\ge8u/\gamma$. This is `Adaptive.entropy_drift`. For one label put $p=\pi_e$, $p'=\pi'_e$. The only adverse cross term is bounded by
$$
 \frac{(p-p')Z_e}{1-d}
 \le \gamma\big(p'\log(p'/p)-p'+p\big)
       +\frac{8p}{\gamma}Z_e^2 .
$$
For $p'\le p$ use $(p-p')^2\le8p(p'\log(p'/p)-p'+p)$ and Young's inequality. Otherwise the left side is nonpositive. The expected divergence cancels the entropy decrease because $\mathbb E p'=p$. Labels with $p=0$ stay zero almost surely and may be dropped before applying the lemma.

### Supplying the second moment

Suppose $3L/2\le H\le t^{1/12}$. Use the [two-hit deletion rates](two-hit.md#target-and-clock) on a sufficiently fine finite mesh, with $F=U(1+1/H)$. Set $a=0$ in the static case $H+\log H\le2L+2$, and $a=2$ otherwise. Let
$$
 X=H-(a+3)\log H-C_0,\quad x_0=(H-2L-\log H)_+,\quad
 b=B_0e^{-\min(x,x_0)},\qquad B_0=C_1UH/t .
$$
Here $C_1$ is a large absolute constant chosen first. Then $b(x_0)\le C_1tH^a$ for $a=2$ and $b(0)\le e^2 C_1t$ for $a=0$. Stop the whole law if $J\le1/(4H)$, so until then $q\ge Fe^{-x}/(2\sqrt H)$. If $x_0=0$ no monitoring is needed. Otherwise $a=2$ and $x_0<X$.

Mark every original edge common neighborhood with unit weights, and the full set with constant weight $B_0/n\le1$. Track surviving vertices even if the roots disappear. At the first mark exceeding $2b$, record it and remove the whole remaining graph on that outcome. Freeze the risk using the state immediately before this cleanup. End monitoring at $x_0$ or the deterministic stop.

Before cleanup, a vertex has deletion probability $p_v\ge d$. Independently retain each deleted vertex with probability $d/p_v$ for an auxiliary hit set. For $Z_e$ take the conditional expected hit weight given the deletion, divided by $b$. This supplies the first two inequalities since $b'\ge(1-d)b$. Jensen reduces the last one to the auxiliary random set. For a mark supported on $s>0$ remaining vertices let $A$ count hits there. Bias the hit law by $A/(ds)$ and intersect two independent draws. Each edge has inclusion probability at most $(2b+2)/q$ in one biased draw because only selection of a common neighbor or endpoint can delete both. With $\theta=\mathbb E A^2/(ds^2)$, the intersection has expected order at least $s\theta^2$ by Cauchy. Applying the random-order inequality to this intersection as in [the two-hit calculation](two-hit.md#two-random-hits) gives
$$
 \theta\le\sqrt{t/s}+t^{1/4}\sqrt{(2b+2)/q}.
$$
If the constant vertex weight in the mark is $c$, then $cs\le2b$ and $c\le1$. Multiplying by $d(cs/b)^2$ gives a uniform second-moment bound $u=d\Theta(x)$, where
$$
 \Theta(x)=O(\sqrt{t/b})+O_{C_1}(H^{3/4}t^{-1/4}).
$$
Empty marks cost zero. Since $b=C_1tH^2e^{x_0-x}$ during monitoring,
$$
 H\int_0^{x_0}\Theta(x)\,dx
 =O(C_1^{-1/2})+O_{C_1}(H^{11/4}t^{-1/4}).
$$
Take $\gamma=1/(100H)$ and increase $C$ from $1.3$ by $8u/\gamma$ at each step. For sufficiently large $C_1$ and then $t$, $C\le1.5$. Writing $P$ for the probability of a crossing, the final expected risk is at least $P/2$. Initially each mark has weight at most $B_0$, so for $P>0$ the initial risk is at most $P[-0.3+\gamma\log((1+n^2)/P)]$. As $n\le t(U+1)\le e^{2H}$, this forces $P\le e^{-70H}$. Thus the same entropy potential controls all marks with zero page term.

### Finishing the small rows

Before a crossing the order mark bounds the remaining order by $2ne^{-x}$. A cleanup after a step reduces $J$ by at most a constant times the probability removed at that step, since the ordered edge count can only decrease. Thus the total cleanup cost is $O(P)$. The surviving codegree cap is $2b$ and stays valid after monitoring ends.

Write $W=\tfrac12\log(4H)$, $B_*=2e^2 C_1tH^a$, $x_*=\log(F/B_*)-W$. Use no extra triangle discards before $x_*$ and use $K=2(2+X-x)^4$ afterwards. Then $2b\le 2B_0e^{-x}+B_*$. Up to $x_*$ the integral of $6b/q$ is $O(1)$, and after $x_*$ the heavy-edge calculation in [the triangle estimate](two-hit.md#controlling-triangles) applies. With $T$ the expected **ordered** triangle count this gives
$$
 g=\frac{Te^{3x}}{nF^2}=O\left(\frac Ht e^{(x-x_*)_+}\right).
$$
The integrated triangle loss in $J$ before $x_*$ is $O(H^{5/2}/t)$. Afterwards it is $O((H/t)e^W e^{X-x_*})=O(e^{-C_0}/H)$ by integrating the quartic against exponential decay. The degree cost is $O(e^X/F)$. These estimates use the first-order drift from [the quadratic potential](two-hit.md#the-quadratic-potential). On the finite mesh one can place endpoints at the change times. For fixed graph and $t$, the lower bound on $q$ before stopping keeps all rates and the smooth factors in the drift bounded. Single-move updates therefore incur a total error $O_{G,t}(\max d)$, with cleanup charged separately. Choose $C_0$ large and the mesh sufficiently fine. Since $J(0)\ge1/(H+1)$ the stop is impossible. Selections earn $nX/F$, giving the claimed orders of loss at small $H$.
