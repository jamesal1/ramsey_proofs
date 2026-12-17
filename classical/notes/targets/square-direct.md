# Spending the cycle budget up to its stopping scale

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Cycle drift](../lemmas/cycle-drift.md#growth-and-stopping) · [Cost at each pivot](../lemmas/iterated-divisor.md#charging-the-terminal-pivots) · [Translated product](../lemmas/spine-profile.md#keeping-a-divisor-close-to-the-final-ideal-height)

**Mathematical draft outside Lean.** This is a direct improvement
of the product at fixed constants in the underlying estimates.
It uses the existing cycle, density and centered drafts and requires
no spectral hypothesis. It changes a bounded term in the divisor.
The coefficients of $\log k$ and $\log\log k$ at the square stay
$1/4$ and $-1/4$ respectively. In particular the result is invisible
if one keeps an unspecified $O(1)$ in that divisor.

## Comparison

Let $t=k^{\beta+o(1)}$ for fixed $3/2<\beta\le2$, with
$t=o(k^2(\log t)^3)$. Write $L=\log t$, $m=k-2$ and
$M=\lfloor a\sqrt{t/L^3}\rfloor$ as in the translated product.
Use the same centered starting order $e^{h_M}$ and frozen
divisor $D_*$ there. For $M+3\le j\le k$ set
$$
 \begin{aligned}
 Y_j&=\frac{t}{j^{3/2}\sqrt{\log t}},&
 P_j^0&=\tfrac12(\log Y_j-C_0),\\
 \widehat P_j&=P_j^0+\log 2+\tfrac14\log\frac{\log t}{\log j}
                -20\frac{\log P_j^0}{P_j^0},&
 \widehat Z_m&=e^{h_M}\prod_{j=M+3}^k
            \frac{t}{\max\{D_*,j\widehat P_j\}} .
 \end{aligned}                                                \tag{1}
$$
Use one common $C_0$ as specified below. Then the draft gives
$$
 R(k,t)\le\lceil\widehat Z_m\rceil,\qquad
 \boxed{\displaystyle
 \log\frac{Z_m^*}{\widehat Z_m}
 =\left(\frac{2\log 2+\tfrac12\log\beta}{\beta-3/2}+o(1)\right)
     \frac{k}{\log k}.}                                      \tag{2}
$$
Here $Z_m^*$ denotes the previous unrounded product using
$t(j-1)P_j^0/(t+j-2)$ in place of $j\widehat P_j$.
At $t\sim k^2$ the coefficient in (2) is $5\log 2$.
The comparison is between two explicit choices of the stopping
argument at identical input constants. A decrease in the old free
constant $C_0$ could reproduce a bounded shift at a single power.
No optimality for either choice of constant is asserted.

## Proof flow and calibration

At every active row use the previous order to cap degrees.
Recompute the clique caps with the remaining independence budget,
apply the short-clique density estimate and track the old weighted
edge potential and joint cycle statistic. Sum the time-dependent
costs, using the actual row logarithm in the prediction error.
Stop at a higher cycle threshold. Check separately the resulting
edge credit, the probability of a cycle stop and the contribution
of trims. Continue the frozen rows by the same sampling proof.

For clarity fix $C_2\ge1$ from the
[changing-target density bound](../lemmas/iterated-divisor.md#charging-the-terminal-pivots)
with exponent zero on the deficit factor. This uses the
[dense short-clique estimate](../lemmas/dense-short-cliques.md)
and a common fixed slack in the order hypotheses. Fix $K\ge1$
for the second line of (4) in the [cycle proof](../lemmas/cycle-drift.md#growth-and-stopping),
so the growth factor for $S=1+\operatorname{tr}T^3+\operatorname{tr}T^4$
is at most $1+Kq^2 C_v\epsilon$ with
$\epsilon=\sqrt{\log j/j}$. Absorb exponentially small errors
in $K$. These are local constants chosen before the final
stopping comparison. Use a fixed $C_0$ large enough for the
old proof and such that
$$
 \tfrac34 K C_2 e^{-C_0}\le\tfrac12 .                         \tag{3}
$$
The same $C_2,K$ work for the old and new products by choosing
the shared polynomial envelopes and order slack below. All
calculations are uniform over the rows under consideration.

## Row inputs

On an active row write $P=\widehat P_j$, $P_0=P_j^0$,
$q=Pj/t$, $u_v=Pv/t$, $w_v=P-u_v$. Throughout (1),
$t\le j^3$, $P_0\asymp_\beta\log t$ and $P=P_0+O(1)$.
In particular $q=o(1)$ and $P\le .375\log(t/j)$ eventually.
The function $j\widehat P_j$ increases with $j$, because
$d\widehat P_j/d\log j=O(1)$, and first exceeds $D_*$
at $j=(4+o(1))M$ by the same leading terms as in the translated
product. The earlier frozen steps therefore use exactly its
[fixed divisor proof](../lemmas/spine-profile.md#keeping-a-divisor-close-to-the-final-ideal-height).

Let $U$ be the preceding unrounded order. In a hypothetical
avoiding graph at $n=\lceil U/q\rceil$ every open degree is
strictly less than $U\le qn$. This allows the full divisor
$jP$ directly. The previously used binomial ratio is unnecessary
for this row-wise product. The starting order satisfies
$\log n\ge j(\log(t/j)-\log P-O(1))$. Indeed the divisors in the
centered part are at most $X=(1+o(1))D_*$ in the notation of the
translated product and all intervening divisors are at most
$jP$. Equivalently use $h_M\ge M\log(t/X)$, which follows
from the previous ideal divisors and the positive starting
height. The difference between $j$ and $j-2$ costs $O(L)=o(j)$.
One fixed order slack suffices in both products.

The reduced independence target is
$t_v=\max(t-v,\lceil t/P\rceil)$. The binomial caps within that
support are unchanged. With $A_j=\log(t/(j^{3/2}\log t))$ we
have $P\le A_j$ eventually, so $t_v\ge t/A_j$ as required.
The deficits in the density argument are at most
$u_v+\log(1+w_v)+O(1)=O(A_j)$. Thus at every live pivot we have
$$
 C_v=C_2(1+w_v)e^{2u_v},\qquad
 Y'_j=\frac{t}{j^{3/2}\sqrt{\log j}},\qquad
 \frac{e^{2P}}{Y'_j}=4e^{-C_0}\exp(-40\log P_0/P_0).          \tag{4}
$$
In particular $\max C_v q=O(P/\sqrt{j\log j})=o(1/P)$.
These checks give the same diffuse test, trimming, squared-mass
bound and local prediction estimates as in the cycle proof.

## Two costs of the stopping policy

Keep the [triangle process](../lemmas/inverse-drift.md#stopping-and-trimming),
with $H_*=1+.1/P$, its squared-mass coefficient, credit
$D(H_*-F_v)_+$ and $D$ the product of retained fractions at trims.
Use the cycle statistic $S$ above. A trim cannot increase $D^4S$
or decrease the credit. Stop for the same edge failure as before
or for
$$
 S>S_{\max}=e^{2P}/P^{12}.                                   \tag{5}
$$
Initially $S=O(P)$, so this allows the first step.

First, the first line of (4) in the cycle proof and
$q^2\epsilon=P^2/(t Y'_j)$ give an upper bound on the total
expected decrease of credit of
$$
 O\left(\frac{P e^{2P}}{Y'_j}
  [P^{-6}+P^7\epsilon+\sqrt P\max C_vq]
  +\frac{P^9(1+S_{\max})}{Y'_j}\right)=o(1/P).                \tag{6}
$$
In detail the term containing $S_{\max}$ is $O(P^{-3})$ by
(4), and $P^8\epsilon$ and $P^{3/2}\max C_vq$ are $o(1/P)$
uniformly. This is why the larger stopping threshold fits.

Second, the exact one-sided sum of the nonconstant costs satisfies
$$
 \sum_{v<t} C_v
 = C_2 e^{2P}\sum_{a=1}^t (1+Pa/t)e^{-2Pa/t}
 \le \frac{3 C_2 t e^{2P}}{4P}.
$$
This is the right Riemann sum of a decreasing function with
integral $3/4$ on $[0,\infty)$. Freezing stopped paths gives
$$
 \mathbb E[D^4 S]_{\rm end}
 \le O(P)\exp\!\left[\tfrac34 K C_2 P e^{2P}/Y'_j\right]
 \le O(P)\exp\!\left[2P e^{-40\log P_0/P_0}\right]
 \le \frac{e^{2P}}{P^{35}}.                                \tag{7}
$$
The middle inequality uses (3) and (4). For the last one
$1-e^{-x}\ge x/2$ for small positive $x$ and $P/P_0\to1$,
so the exponent is at most $2P-(40-o(1))\log P$.

On a cycle stop with $D\ge P^{-2}$, $D^4 S>e^{2P}/P^{20}$.
By (7) its probability is at most $P^{-15}$. On $D<P^{-2}$
the credit is at most $H_*P^{-2}$. Edge failures have zero
credit. The initial credit is $(.1-o(1))/P$, so (6) implies that
some positive credit reaches $t$ independent selections. This
contradiction proves the active row, completing the induction.

## Size of the gain

For $j/k$ bounded away from zero both products use the active
terms, since $M=o(k)$. Uniformly on such rows
$$
 P_j^0=(\tfrac12(\beta-3/2)+o(1))\log k,\qquad
 \widehat P_j-P_j^0=\log 2+\tfrac14\log\beta+o(1).
$$
The extra logarithmic gain from the exact degree divisor is
$O(1/j+j/t)$ per active row. Over all rows it is
$O(\log k+k^2/t)=o(k/\log k)$. The difference of the two log
divisors including the maximum with $D_*$ is nonnegative and
bounded above by $O_\beta(1/\log k)+O(1/j+j/t)$ on every row.
Summing first for $j\ge\delta k$ and then letting $\delta$ tend
to zero proves (2).

**Limit of this change.** The local multiplicative cycle cost
still permits cumulative log growth of order $P e^{2P}/Y'_j$.
The stopping level usable in the edge argument has logarithm
at most $2P+O(\log P)$ at this scale. This comparison does not
pay an unbounded extra term in $P$. A new improvement in the
leading or logarithmic coefficient would need a sharper local
estimate or another way to control cycle growth.
