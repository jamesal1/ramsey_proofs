# An adaptive degree target for the second term

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. This modifies the [two-hit argument](two-hit.md). The finite Lean proof uses a fixed multiplier of expected order. The argument here varies that multiplier and has not been machine checked. See the application.

## Claim and applications

Write $L=\log t$, $H=\log U$ with $3L/2\le H\le cL$ for a fixed $c\ge2$. Suppose the graph has order $n>0$, average degree at most $U$, independence number at most $t$, and at most $UH/t$ common neighbors on each edge. Use $r=2$ in general and allow $r=0$ if the edge codegrees are also at most $t$. For large $t$ the proposed bound is
$$
 \alpha\ \ge\ \frac nU\left(H-(2+r)\log H-O_c(1)\right). \tag{1}
$$

In a $K_{j+2}$-free graph with $\alpha<t$, take $U_j$ to be the real order ceiling in the preceding row, so the degree is at most $U_j$ and the edge codegree is at most $U_{j-1}$. Start with $U_1=t$ and $U_2=t^2/(L-4)$ from the triangle-free base. Set $U_{j+1}=tU_j/D_j$. For fixed $j\ge2$ we have $\log U_j=jL-(j-1)\log L+O_j(1)$ and $tU_{j-1}/U_j=D_{j-1}\le\log U_j$ with $D_1=L-4$. Thus (1) permits
$$
 D_2=2L-3\log L-C_2,\qquad
 D_j=jL-(j+3)\log L-C_j\quad(j\ge3)
$$
for sufficiently large constants depending on the row. The first uses $r=0$ since $U_1=t$. Taking ceilings and expanding for fixed $m\ge2$ gives
$$
 R(m+2,t)\le\frac{t^{m+1}}{m!L^m}
 \left(1+\left(\frac32+\sum_{j=3}^m(1+3/j)\right)\frac{\log L}{L}
 +O_m(1/L)\right).
$$
In particular the corrections at four and five are $3/2$ and $7/2$. This does not imply a strict improvement of the leading coefficients.

## Remaining reward and degree excess

Let $X=H-(2+r)\log H-C$ with $C$ sufficiently large depending only on $c$. Use the [finite-state deletion process](two-hit.md#target-and-clock) in continuous time $x$. Let $N,M,T$ be expected remaining order, twice expected edges and expected triangles. Angle brackets denote expected sums over remaining vertices divided by $N$. With $F(0)=U$ and $s(0)=X$, put
$$
 q=FN/n,\quad P=1/q,\quad y=M/(Nq),\quad z=6T/(Nq^2),
 \qquad v=s+100,\quad \beta=1/(2v),\quad \lambda=1+\beta.
$$
At a vertex of degree $d_i$ on $R_i/2$ triangles, select at rate $1/q$ and delete its closed neighborhood, or discard just that vertex at rate $h_i/q$, where
$$
 \epsilon=v^{-2},\quad K=4/\epsilon^2,\quad
 h_i=(\lambda q-d_i)_+ +K R_i/q .
$$
Write $p_i=(d_i/q-\lambda)_+$, $a=\langle p\rangle$, $b=P+Kz$, $E=2a^2+2\beta a$ and $\eta=v^{-4}$. Evolve
$$
 F'/F=\eta-E,\qquad s'=-1+s(\eta-E).
$$
Then $(s/F)'=-1/F$. Expected selections grow at rate $n/F$, so reaching $s=0$ earns exactly $nX/U$. The rates and the two extra equations give a locally Lipschitz finite system for $N,F>0$ and $s\ge0$, with probability preserved.

Work up to $s=0$ or the first contact with $P=v^{-10}$ or $z=v^{-10}$. Initially $P=e^{-H}$ and $z\le H/t$ by the initial degree and codegree bounds. The vertex and edge derivatives in [the original calculation](two-hit.md#the-quadratic-potential), with the new rates, give
$$
 -N'/N=\lambda+a+b,\quad
 (\log P)'=\lambda+a+b+E-\eta,\quad
 y'\le-2\langle p^2\rangle-2(\lambda-y)a+z+2yb+y(E-\eta).
$$
Indeed $d_i+h_i=\lambda q+qp_i+KR_i/q$ and $(d_i/q)p_i=p_i^2+\lambda p_i$. At $y=1$ the right hand side is at most $z+2b-\eta<0$ by Jensen. Thus $y\le1$ and $0\le a\le1$. This is where the degree variance pays for lowering $F$. All logarithmic rates of $N,F$ are bounded. Since $-s'\ge1-v^{-3}$, the solution continues to a stop by $x\le X+O(1)$.

## Scalar estimates

On any interval $[u,x]$ before stopping,
$$
 \int_u^x v^{-1}\le\log(v(u)/v(x))+O(1),\qquad
 \int_0^x (v^{-2}+b+s\eta)=O(1).
$$
These follow by changing variables to $s$ using $-s'\ge1-v^{-3}$. Also $\int E=O(\log H)$ by integrating $E=-s'/s-1/s+\eta$ while $s\ge1$ and using boundedness afterwards. Hence $\int a=O(\sqrt{H\log H})$. In particular $\log P=-H+x+o(H)$ uniformly on this interval.

For $j=1,3,4$ and fixed $d=1,2,3$ respectively, completing the square gives, when $s\ge10$,
$$
 \beta+ja-(s-d)E
 \le \beta+\frac{(j-2\beta(s-d))^2}{8(s-d)}
 =\frac{1/2+(j-1)^2/8}{v}+O(v^{-2}). \tag{2}
$$
The bound by the last expression extends to $0\le s\le10$ by $a\le1$ and a larger implicit constant, without dividing by $s-d$ there. Subtracting $-s'$ from $\lambda+ja+dE$ introduces just the additional $s\eta$. Thus
$$
 \int_u^x(\lambda+ja+dE)
 \le s(u)-s(x)+\left(\tfrac12+(j-1)^2/8\right)\log(v(u)/v(x))+O(1). \tag{3}
$$
With $j=1$ this proves $P\le O(1)e^{-H+X-s}H^{1/2}$, strictly below $v^{-10}$ for large $H$ since $v^{10}e^{-s}$ is bounded.

For $j=4$ on a prefix ending at $\tau\le(1-\delta)X$ with fixed $\delta>0$ we can drop the log at cost $O_\delta(1)$,
$$
 \int_0^\tau(\lambda+4a+3E)\le X-s(\tau)+O_\delta(1). \tag{4}
$$
If $s(\tau)\ge\delta X/2$ this follows directly from (3). Otherwise $\int_0^\tau sE=X-s(\tau)-\tau+\int_0^\tau s\eta\ge\delta X/2$. Retain $-sE/2$ in the integrand after subtracting $-s'$ and bound $\beta+4a-(s/2-3)E$ by $O(1/v)$ using the same square for $s\ge 12$ and boundedness below that. The retained term absorbs $O(\log H)$.

## Codegrees and triangles

Choose $C_0=10^8$ and $A=C_0 tH^r$. For $r=0$ use the static bound $A$. For $r=2$ use
$$
 B(x)=C_0\max\{(UH/t)e^{-x},tH^2\},\qquad x_0=(H-2L-\log H)_+ .
$$
Up to $x_0$ when positive, $BP\le\exp(-L+o(H))$ by the coarse estimate above. The [two-hit stopping argument](two-hit.md#keeping-the-edge-cap-until-the-final-interval) still gives probability at most $e^{-40H}$ of any violation. Here are the details affected by the new rates.

* Each vertex disappears at rate at least one. For a current set of size $l\ge B/2$ before any crossing, the second moment ratio from [the two-hit inequality](two-hit.md#two-random-hits) is at most
  $$
  \sqrt{2/C_0}\,H^{-1}e^{-(x_0-x)/2}
   +t^{1/4}\sqrt{(B+2)P}.
  $$
  The last term is $\exp(-L/4+o(H))$ since $H\le cL$. Call the right hand side $u(x)$.
* For $p=\lceil100H\rceil$, both $p\sup u<1$ and $p\int u<1/10$ hold for large $H$. For each original edge, follow its original common neighborhood even after endpoint deletion. Freeze all ratios at the first crossing or at $x_0$. As in the two-hit argument the drift of $(l/B)^p$ is bounded above by $(p^2u/2)(l/B)^p+p2^{-p}$. Thus each stopped expectation is at most $(C_0^{-p}+pH2^{-p})e^{p/20}$. The initial greedy bound $n\le t(U+1)\le e^{2H}$ permits a union bound over all original edges. If $x_0=0$ the initial cap suffices directly.

Let $\tau$ be the first time $AP=1$ if reached. Before $\tau$ we have $\int BP=O(1)$, taking $B=A$ in the static case. Indeed the moving part has negligible integral and $(\log P)'\ge1/2$ handles the constant part. On good outcomes the triangle disappearance rate is at least $3\lambda-3BP$ per triangle. The contribution to $z'$ of exceptional outcomes is at most $e^{-20H}$ for large $H$, since $n\le e^{2H}$, $q\ge1$ and $N\ge n e^{-3x}$ by the vertex derivative. Consequently
$$
 z'\le(3a+3b+2E+3BP)z+e^{-20H}.
$$
The nonnegative coefficient and $z(0)\le H/t$ give, up to and including the transition,
$$
 z(x)\le O(1)(H/t)\exp\left(\int_0^x(3a+2E)\right)\le\exp(-L+o(H)).
$$
This excludes contact with $v^{-10}$ here.

After $\tau$, the [two-overlap count](discard-deletion.md#two-bounds-on-triangle-loss) gives total triangle loss rate at least $(2\lambda-2\epsilon)T$ on averaging. With at most one edge of codegree greater than $\epsilon q$, one endpoint covers the largest overlap. The other triangles number at most $\sum_i R_i^2/(2\epsilon^2q^2)$ in each outcome. The extra discard contributes $K\sum_i R_i^2/(2q^2)$ across all triangles, enough to cover the shortfall since $K\ge2\lambda/\epsilon^2$. Hence
$$
 z'\le(\lambda+3a+3b+2E+2\epsilon)z.
$$

The identity $AP(\tau)=1$ supplies precisely the extra factor for the prefix,
$$
 1=(A/U)\exp\left(\int_0^\tau(\lambda+a+b+E-\eta)\right).
$$
It also gives $\tau\le H-\log A+O(1)\le(1-1/(2c))X$ for large $H$. Multiplying the triangle estimate by this identity and using (4) on the prefix and (3) with $j=3$ afterwards gives
$$
 \begin{aligned}
 z(x)&\le O_c(1)\frac{HA}{tU}
 \exp\left(\int_0^\tau(\lambda+4a+3E)+\int_\tau^x(\lambda+3a+2E)\right)\\
 &\le O_c(1)H^{1+r}e^{-H+X-s(x)}\,\frac{v(\tau)}{v(x)}
 \le O_c(1)e^{-C-s(x)}/v(x).
 \end{aligned}
$$
All constants here can be chosen independently of the fixed $C$ for sufficiently large $H$. Choose $C$ so that the last expression is strictly below $v^{-10}$ for all $s\ge0$. Neither contact is possible, so $s=0$ is reached. The selected set is independent, proving (1) in this draft.

## What the calculation leaves open

The late use of (2) costs $\log H+O(1)$ because $1/2+(3-1)^2/8=1$. With $\beta=b_0/v$ for a fixed $b_0\ge0$, the worst coefficient in this scalar step is $b_0+(3-2b_0)_+^2/8$, minimized at $b_0=1/2$. Further savings would need more information, for example a bound on how long the triangle loss rate can stay near two hazards while the excess stays near the optimizer. The other two log units in the moving case come from controlling every common neighborhood up to the floor $tH^2$. Neither observation proves sharpness for graphs.
