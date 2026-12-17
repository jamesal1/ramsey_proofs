# Higher mass moments in the square transition

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Cycle estimate](cycle-drift.md) · [Previous stopping scale](../targets/square-direct.md) · [Frozen rows](continued-fourth-power.md)

**Mathematical draft outside Lean.** At $t\sim k^2$ this improves the
bounded term in the divisor at fixed local constants. The coefficients
of $\log k$ and $\log\log k$ remain $1/4$ and $-1/4$. The improvement
comes from the concentration cost charged to the two posterior laws.

Use natural logarithms. Take two absolute constants $K_d,K_g\ge1$.

* Use $K_d$ in the [dense short-clique estimate](dense-short-cliques.md)
  for independent laws, so the open density is at most
  $K_d(j/T)e^{x+y}$ for $x+y\le 4\log(T/(j^{3/2}\log T))$.
  Here use that estimate with both target parameters equal to $T$.
* Use $K_g$ for the second line of (4) of the
  [cycle proof](cycle-drift.md#growth-and-stopping), including
  exponentially small errors. Use common fixed polynomial envelopes
  for $1/q,C$ in the dimension of the information estimate.

Put $L=\log t$, $M=\lfloor a\sqrt{t/L^3}\rfloor$ with the fixed small
$a$ of the frozen-row proof. Keep its starting height $H_M$ and
divisor $D^\#$. Set $j_0=\lceil M L^{1/4}\rceil$.
For $j_0\le j\le k$ put
$$
 Y'_j=\frac{t}{j^{3/2}\sqrt{\log j}},\qquad
 P_j=\frac12\log Y'_j+
 \frac12\log\frac{8}{K_g K_d\sqrt{22e}}-(\log j)^{-1/8}.       \tag{1}
$$
Then for $t\sim k^2$,
$$
 R(k,t)\le\left\lceil
 e^{H_M}(t/D^\#)^{j_0-M-3}
       \prod_{j=j_0}^k\frac{t}{jP_j}\right\rceil.               \tag{2}
$$

Using just the squared mass with all the other improvements here
gives the same formula with $44$ in place of $22$. The higher
moment alone therefore saves a factor
$\exp((\log 2+o(1))k/\log k)$ between these two unrounded orders.
This comparison optimizes the dimension in both versions of the
same estimate. It makes no claim that either kernel constant is
sharp.

## Proof flow

Keep the edge and cycle stops. Use a squared norm of the vertex
law to retain quadratic scaling under trims. Increasing the order
of this norm reduces the loss when testing tilted laws. Use one
tilt for the proposed law and a smaller tilt for the exceptional
set. Choose the information dimension separately from the clique
size. Finally integrate the actual remaining-target cost down to
a fraction $1/P^2$ of the original target.

## The order and degree inputs

Through $j_0-1$ use the frozen continuation alone, which is valid
at every later row by its sampling proof. For $j\ge j_0$ write
$P=P_j$ and $q=Pj/t$. At an avoiding order $n$ obtained by rounding
up the product through this row, every open degree is below the
preceding unrounded order and hence at most $qn$. Uniformly here
$P\asymp\log j$, $\log t=(2+o(1))\log j$, and
$$
 \log n\ge j(1+\log(t/(jP)))-O(jP^{-1/4}).                    \tag{3}
$$
Indeed the centered part has $H_M\ge M\log(t/b_{M-1})$ and both
$D^\#$ and $b_{M-1}$ are $O(MP)$. Bounding their aggregate log
cost against the reference divisors $iP$ costs $O(M)$ since
$\sum_{i\le M}\log(M/i)=O(M)$, and the frozen steps beyond a
constant multiple of $M$ cost no extra. On active steps
$P_i-P_j\le O(\log(j/i))$ by differentiation, so the excess
log cost of the $P_i$ is $O(j/P)$. The index offset of two
costs $O(L)$, and $M/j\le L^{-1/4}$. Stirling gives (3).

After $v<t$ pivots set
$$
 u=Pv/t,\qquad w=P-u,\qquad
 T=\max(t-v,\lceil t/P^2\rceil),\qquad z=PT/t .
$$
The support has independence number below $T$ and remains
$K_j$-free. Use the [binomial link caps](iterated-divisor.md#link-caps-and-the-row-induction)
with $M_v=(eT/j)^j\exp(j^2/T+\sqrt j)$, giving
$$
 j^{-1}\log(M_v/n)\le \log z+O(P^{-1/4}).
$$
Here $j/T$ is polynomially small, $T\le j^3$ and
$\log(T/(j^{3/2}\log T))\sim 2P$, so the indicated range for
$K_d$ is available despite the later target cutoff.

## A moment that scales quadratically

Use the [weighted deletion process](inverse-drift.md#stopping-and-trimming)
with looped adjacency $A$, kernel $T_0=A/q$ and current vertex law
$\mu$. Put $p=\int T_0\,d\mu\,d\mu$. Choose $r=\lceil P\rceil$
and $\gamma=2(r-1)/r$. Replace the edge potential by
$$
 F_v=p+\lambda_v\|\mu\|_r^2,\qquad
 \lambda_v=n^\gamma
    \exp[-\sqrt j-\gamma(1+.3/P^2)qv],\qquad
 H_*=1+.1/P^2 .
$$
At the uniform initial law $F_0\le1+1/(nq)+e^{-\sqrt j}$.
Trim atoms at looped degree above $(1+.2/P^2)q$ and use
credit $D(H_*-F_v)_+$ as before, $D$ the product of the fractions
retained at trims. For an atom of mass $b$ and looped degree $d$,
$$
 F'_v\le (F_v-2bd/q+b^2/q)/(1-b)^2 .
$$
To handle the positive diagonal term, the invariant $F_v\le H_*$
gives $b\le\sqrt{H_*/\lambda_v}$ before a trim. By (3),
$\log\lambda_v\gg j\log j$ even at $v=t$. Thus $b/q=o(P^{-2})$
and the degree margin implies
$H_*-F'_v\ge(H_*-F_v)/(1-b)^2$. Credit cannot fall.

The cycle selection uses survivor factors $f_x(i)$ normalized to
mean one over the pivot $i$, with column mass
$m_i=\int f_x(i)\,d\mu(x)$. As soon as the diffuse bound $C$ below
is established, $r Cq=o(P^{-2})$. On permitted entries
$|f_x(i)-1|=O(Cq)$ by the
[exact survivor series and normalization](inverse-drift.md#one-pivot-of-the-two-statistics).
Their integrated absolute difference from one is $O(q)$ and their
integrated signed difference is exactly $d_x$, the looped degree,
since forbidden entries are zero. Taylor on permitted entries
therefore gives
$$
 \mathbb E_i f_x(i)^r
   \le 1+(r-1)d_x+O(r^2 C q^2)
   \le \exp((r-1)(1+.3/P^2)q).
$$
The Taylor constant is uniform since $rCq=o(1)$. By concavity
of the $2/r$ power this proves
$$
 \mathbb E_i\|\mu f(i)\|_r^2
 \le \|\mu\|_r^2\exp(\gamma(1+.3/P^2)q).
$$
Restoring $m_i^{-2}$ after taking the norm costs exponentially
little even after multiplication by $\lambda_{v+1}$, since
$f\le2$, $m_i\ge1/2$, $\mathbb E|m_i-1|$ is exponentially
small and $\lambda_{v+1}\|\mu\|_r^2\le H_*$. Thus the new mass
penalty does not increase in conditional mean apart from that error.

## The diffuse test

Use information dimension $J=\lfloor j/22\rfloor$. At any live
state the mass invariant implies
$$
 \left(\sum_x\mu(x)^r\right)^{1/(r-1)}
 \le n^{-1}\exp(ju+O(j/P+\sqrt j)).
$$
For a probability law $\xi\le e^a\mu$ we have
$$
 \sum_x\xi(x)^2
 \le e^a\sum_x\xi(x)\mu(x)
 \le e^{ar/(r-1)}\left(\sum_x\mu(x)^r\right)^{1/(r-1)}.        \tag{4}
$$
The last inequality applies Jensen under $\xi$, then its pointwise
cap. For the [diffuseness condition](edge-information.md#statement)
use $a=10J$ for the tested law and $a=J$ for the normalized set of
violating centers if its mass exceeds $e^{-J}$. The sum of the two
squared-mass deficits is at most
$$
 2u+2\log z+11(J/j)r/(r-1)+O(P^{-1/4})
 \le 2u+2\log z+1/2+O(P^{-1/4}).
$$
Each deficit is nonnegative. The additional diagonal is exponentially
small by (4) and (3). Since $j/T=q/z$, averaging over the purported
violating centers proves the test at
$$
 C_v=K_d\exp(1/2+C_3P^{-1/4})\, z e^{2u}                      \tag{5}
$$
with fixed sufficiently large $C_3$. This is at least two throughout
since $z e^{2u}\ge P$ for large $P$, by splitting at $w=1/P$.
Also $\max C_v q=O(P/\sqrt{j\log j})$ by (1). These bounds verify
the hypotheses used for the survivor factors. In particular the
diffuse test is proved at the current state before making any
claim about the next state.

## Summing the growth

For $S=1+\operatorname{tr}T_0^3+\operatorname{tr}T_0^4$, use
the cycle proof with $\epsilon=\sqrt{\log J/J}$.
At $v=0$, $S=O(P)$ by the diffuse test. Trims cannot increase
$D^4S$. Since $z=\max(w,1/P+O(P/t))$,
$$
 \frac Pt \sum_{v<t} z e^{-2w}
 =\int_0^\infty w e^{-2w}\,dw +O(P^{-2}+P/t)
 =1/4+O(P^{-2}).
$$
Indeed the cutoff changes the integrand on an interval of length
$O(1/P)$ by $O(1/P)$, and the mesh error is bounded by the mesh
times a bounded total variation. Consequently the total log growth
allowance for the stopped expectation of $D^4 S$ is at most
$$
 K_g q^2\epsilon\sum_{v<t}C_v
 \le\frac{\sqrt{22e}\,K_g K_d}{4}
           \frac{P e^{2P}}{Y'_j}(1+O(P^{-1/4}))
 \le 2P-\Omega(P^{7/8}).
$$
The last inequality is (1). Stop at edge failure or at
$S>e^{2P}/P^{14}$. The first line of (4) in the cycle proof costs,
in total expected credit,
$$
 O\left(\frac{P e^{2P}}{Y'_j}
  [P^{-6}+P^7\epsilon+\sqrt P\max C_v q]
  +\frac{P^9(1+e^{2P}/P^{14})}{Y'_j}\right)=o(P^{-2}).
$$
All estimates use $\epsilon=O(\sqrt{\log j/j})$ and a fixed
polynomial envelope as specified above. On a cycle stop with
$D\ge P^{-3}$ we have $D^4S>e^{2P}/P^{26}$, an event of
probability $o(P^{-2})$ by the growth allowance and Markov.
Smaller $D$ gives credit at most $H_*P^{-3}$. Edge failures have
zero credit. The initial credit is at least $(.1-o(1))/P^2$.
Thus some path completes $t$ pivots, a contradiction proving (2).

## Comparison at fixed input constants

For any fixed $J/j\to\theta>0$ the local cost multiplier from the
test and the prediction rate, apart from $1+o(1)$, is
$$
 \theta^{-1/2}\exp(11\theta\,r/(r-1)).
$$
For $r\to\infty$ its limiting minimum is $\sqrt{22e}$ at
$\theta=1/22$. For $r=2$ it is $\sqrt{44e}$ at $\theta=1/44$.
All previous estimates apply with $r=2$, $J=\lfloor j/44\rfloor$,
and $44$ replacing $22$ in (1). Thus (1) gains $(\log2)/4$
per active divisor in $P_j$. Since $j_0=o(k)$ and uniformly
$P_j\sim(\log k)/4$, summing log ratios proves the claimed gain.

For comparison with the [previous explicit continuation](continued-fourth-power.md)
at its fixed $C_0$, choose common local constants in both proofs,
with $C_0$ large enough for that continuation. Its active divisor
parameter is $\frac12\log Y'_j+\log2-C_0/2+o(1)$. Thus the log
of its unrounded order divided by (2) before rounding is
$$
 \left(2\log\frac{2e^{C_0}}{K_g K_d\sqrt{22e}}+o(1)\right)
       \frac{k}{\log k}.
$$
The additional frozen steps cost $O(j_0\log L)=o(k/\log k)$
since $j_0=O(k/L^{5/4})$ and $D^\#\asymp M L$.
This last comparison depends on the older free constant.
The higher-moment comparison at optimized dimension does not use
that constant. Neither comparison improves the leading power of
the cycle estimate.
