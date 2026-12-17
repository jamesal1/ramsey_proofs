# A further saving in the logarithmic divisor

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Information lemma](first-common-column.md) · [Earlier combination](terminal-clique-combination.md) · [Inventory](../../README.md)

**Mathematical draft.** Let $k\to\infty$, put
$$
 Q(k,t)=\binom{t+k-2}{k-1},\qquad
 Y_j=\frac{t}{j^{3/2}\sqrt{\log t}},\quad B_j=\log Y_j,\quad
 P_j=\tfrac12(B_j-\log B_j-C_0)
$$
and suppose $Y_k\to\infty$. For a sufficiently large absolute constant
$C_0$ the proposed bound is
$$
 \boxed{R(k,t)\le\lceil Q(k,t)P_k^{-(k-2)}\rceil.}
$$
Use exponent $k-1$ if $t\le k^3$, or for any fixed polynomial power
above the cutoff. The book and join products retain their multipliers.

The [previous combined estimate](terminal-clique-combination.md)
subtracts $1.5\log B_j$ inside $2P_j$. At the same exponent the
new unrounded order divided by the old one is
$\exp[-(1/2+o(1))k\log B_k/B_k]$. In particular the divisor is

* $(\beta-1.5)(\log k)/2-\tfrac34\log\log k+O_\beta(1)$ at
  $t\sim k^\beta$ for fixed $\beta>1.5$.
* $(\gamma-.5)(\log\log k)/2-\tfrac12\log\log\log k+O_\gamma(1)$
  at $t\sim k^{3/2}(\log k)^\gamma$ for fixed $\gamma>.5$.

## The replacement at each pivot

Use the proof of the [terminal combination](terminal-clique-combination.md#new-input-to-the-two-deletion-arguments)
with the following change. After trimming, all degrees under the
current law are at most $2q$. Thus **both** row and column means
of every feature table in the [exact survivor series](sparse-survivors.md#exact-normalization)
are at most two, by symmetry of the dominating table $A/q$.
The looped adjacency test $A/(2q)$ has dominated marginals and
diffuse product bound $D=C$ by the same graph diffuse condition.
Consequently the [first common column estimate](first-common-column.md#statement)
applies to each pair of component tables. The predictors in the
series are unchanged and the weights still sum geometrically.
It follows that the relative positive drift per step is bounded by
$$
 O\left(q^2 C\sqrt{\log j/j}\right). \tag{1}
$$
The second moment is at most one plus the current degree plus
$O(Cq^2)$, as before. This uses $Cq=o(1)$, $1/q,C\le j^{O(1)}$.

## Two uses of deletion

First the [clique supersaturation step](clique-supersaturation.md)
at rank $r$ and target $T$ uses $B_r(T)=\log(T/(r^{3/2}\sqrt{\log T}))$
and $P=B_r(T)/100$, $C=e^{13P}$. For dimensions $r/\log r\le i\le r$
take $q=iP/T$. The cost of $T$ steps in (1) is
$O(P^2 C/Y_i(T))=O(P^2 e^{-87P})=o(1)$. All polynomial and
order assumptions are exactly those checked in the
[combined calculation](terminal-clique-combination.md#using-the-new-scale-throughout).
In particular that argument supplies the short-rank lower clique
count before the final deletion uses it. The earlier terminal bound
would also suffice here.

For the final deletion at row $j$, take $t\le j^3$, $1\ll P\le P_j$,
$q=Pj/t$, $u_v=Pv/t$, $w_v=P-u_v$. At pivot $v$ the remaining
independence target is at most $T=\max(t-v,\lceil t/P\rceil)$.
Recompute all clique link bounds on this support with $T$.
The [short clique estimate](dense-short-cliques.md) applies with
$H=\lceil B_j\rceil$ and the preceding count. Indeed $T\ge t/B_j$,
$T\le r^4$ and $B_r(T)\ge B_j-\log B_j+1.5\log(j/r)\ge B_j$
at $j/(2H^5)\le r\le j/H$. The [varying target proof](iterated-divisor.md#charging-the-terminal-pivots)
therefore gives diffuse threshold $C_v q$ with
$$
 C_v=C_2(1+w_v)e^{2u_v},\qquad \eta_v=.1e^{-w_v}
$$
for the permitted relative potential slack $\eta_v$. Now
$P e^{2P}/Y_j\le e^{-C_0}/2$, so
$$
 C_v q/\eta_v=O(Pe^{2P}/(Y_j\sqrt{j\log t}))=o(1).
$$
This pays the second moment. Divide (1) by
$\eta_{v+1}-\eta_v\ge(P/t)\eta_v$. The ratio is at most
$$
 O\left(\frac{P e^{2P}}{Y_j}(1+w_v)e^{-w_v}\right)
   =O(e^{-C_0}).
$$
The constants are independent of $C_0$ once $P$ is large.
Taking $C_0$ sufficiently large closes the induction on pivots.

Finally $P_j$ decreases in $j$, $P_j\le .375\log(t/j)$ on active
rows under $t\le j^3$, and $P_k\le .5\log t$. Thus the [frozen
induction and link caps](iterated-divisor.md#link-caps-and-the-row-induction)
and [half-product seed](short-clique-divisor.md#seed-and-induction)
apply. For the [book and join products](iterated-divisor.md#product-book-and-join-versions)
the divisor has logarithmic derivative $O(1/B_j)$, so the active
denominator increases and still wins by $100M_0+2$. The same
multiplier and size calculation verifies the current link bounds.
This establishes the claimed draft consequences.

For $1\le w_v\le2$ there are order $t/P$ pivots and the sum
of the scalar bounds in (1) there is of order $Pe^{2P}/Y_j$.
Thus a redistribution of the slack alone cannot improve the new
subtraction using these estimates. The actual drift may be smaller.
This proof leaves the starting scale $k^{3/2}\sqrt{\log k}$ unchanged.
