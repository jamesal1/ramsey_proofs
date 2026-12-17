# Keeping the last product divisor until the cycle estimate catches up

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Proof flow · [Product seed](renewed-marks.md) · [Cycle bound](cycle-drift.md)

**Mathematical draft.** Fix the same sufficiently small constant $a$
and $M=\lfloor a\sqrt{t/L^3}\rfloor$, $L=\log t$, as in the
[product proof](renewed-marks.md#the-product-and-the-book-multiplier).
Write $D_i=tV_{i-1}/V_i=w_i e^{s_i-s_{i-1}}$ with the notation
there. For $m>M$ replace the former constant divisor $2ML/5$ by
$$
 D=D_M=tV_{M-1}/V_M=(1/2+o(1))ML .
$$
Thus $R(m+2,t)\le\lceil V_M(t/D)^{m-M}\rceil$. In the range
$t/((m+2)^{3/2}\sqrt L)\to\infty$, with $P_j$ from the cycle bound,
one may take
$$
 Z_m=V_M\prod_{j=M+3}^{m+2}
 \frac{t}{\max\{D,t(j-1)P_j/(t+j-2)\}}. \tag{1}
$$
Use $Z_m=V_m$ for $m\le M$. The earlier book and join multipliers
continue to apply.

## Sampling at the endpoint

Use a common factor $\Theta=1$ for cliques or the earlier
book or join factor throughout the induction.
For the latter the factor is bounded below by $1/3$ eventually.
Take $U_*=V_{M-1}/10$, $H_*=\log U_*$ and $p_*=4H_*/t$. The
product estimates in renewed marks give
$$
 H_*\ge M(L-\log(ML))+.99(M-1)+\log L-\log 10,\qquad
 D_M\le M(L-\log(ML))+.82M.
$$
Also $H_*=(1/2+o(1))ML$. For the upper bound sum
$\log w_i\ge \log i+\log(.4L)$ and use Stirling.
Thus $D_M\le H_*-.16M$ eventually, and $H_*^2L\le c_0 t$
under the original choice $a^2\le c_0$. Earlier divisors are
at most $D_M$ since $w_i$ is increasing on $[1,M]$
(derivative $L-\log(iL)-1-5/i>0$) and the increments of $s_i$
are nondecreasing.

In a row using $D$, put $U$ equal to the preceding unrounded order
including $\Theta$. It exceeds $U_*$ and bounds every degree.
The link of each $r=\lceil L\rceil$ clique has order at most
$Up_*^{r-1}$ by the preceding rows, since the active cycle
denominators increase and have not passed $D$ yet. On a hypothetical
avoiding graph of order $n\ge tU/D$, retain each vertex independently
with probability $(1-\delta)U_*/U$, $\delta=L^{-2}$.
With positive probability the new order is at least
$(1-2\delta)nU_*/U$, the maximum degree at most $U_*$, and every
remaining $r$-clique has at most $U_*p_*^{r-1}$ common neighbors.
Indeed $n\le t(U+1)$ by the random ordering independence bound.
Conditional on retaining each root or tuple of roots, the
neighborhood counts have the ordinary binomial tails. The two
upper-tail union bounds sum to at most
$$
 2tU_* e^{-\Omega(\delta^2 U_*)}
 +(2tU_*)^r e^{-\Omega(\delta^2 U_*p_*^{r-1})}=o(1)
$$
since $\log(U_*p_*^{r-1})=H_*-O(L^2)$. The order tail also tends
to zero. Counting only retained roots keeps this uniform in $U$.

Apply the [graph estimate](renewed-marks.md#the-graph-estimate)
at $H_*$. The sampled order exceeds $U_*$ and the resulting
independence bound is at least
$$
 \frac nU(1-2/L^2)(1-.02/L)H_*
 \ge \frac nU D_M\ge t.
$$
Here the two fractional losses cost less than $.03M$ eventually.
This proves the continuation. Once the cycle denominator is
larger, the [active-row induction](iterated-divisor.md#product-book-and-join-versions)
uses only that all preceding divisors are at most a constant
times $jP_j$ and the resulting lower bound on log order.
In fact all are now at most the current active denominator.
The same hypotheses on $Y$ and the same density caps suffice.

## Size of the improvement

Compare (1) with the previous product $Z_m^{\rm old}$ at the
**same** cutoff, seed and cycle constant. Uniformly on compact
intervals of $x=j/M\ge1$, one has $P_j/L\to1/8$ and the
cycle denominator divided by $ML$ tends to $x/8$. Consequently
for $m/M\to z\in[1,\infty]$ within the range of (1),
$$
 \frac1M\log\frac{Z_m^{\rm old}}{Z_m}
 \ \longrightarrow\
 \int_1^{\min(z,4)}
 \log\frac{1/2}{\max(2/5,x/8)}\,dx .
$$
For $z=\infty$ the integrand in the discrete sum already vanishes
beyond $5M$ by monotonicity. At $z=2$ the gain is
$(5/4+o(1))^M$. For $z\ge4$ it is
$\exp((4/5-\log(5/4)+o(1))M)$. This includes $t\sim k^2$.
There the gain is subexponential in $k$ since $M=o(k)$.
The coefficient of $\log k$ in the effective divisor is unchanged.
The improvement concerns continuation at a specified cutoff.
The seed theorem itself leaves the absolute cutoff constant unspecified.

## A uniform expression for the product

There is a second transition inside (1). Let $m=k-2\ge M$,
$Y_k=t/(k^{3/2}\sqrt L)\to\infty$, $\ell=\log L$ and use the
same $C_0$ throughout, so $P_j=P_k+\tfrac34\log(k/j)$.
Define the effective divisor by $P_{\rm eff}=(Q/Z_m)^{1/m}$
for $Q=\binom{t+k-2}{k-1}$. Put $z=m/M$ and
$$
 F(z)=
 \begin{cases}
 z-1+z\log(4/z)&1\le z\le4,\\
 3&z\ge4 .
 \end{cases}
$$
Uniformly in this range,
$$
 \log P_{\rm eff}=\log P_k+\frac{3}{4P_k}-\frac{9}{16P_k^2}
 +\frac{M}{m}F(z)
 +O\left(P_k^{-3}+\frac{M\ell}{mL}\right). \tag{2}
$$
In particular $F$ has matching first derivatives at four. This
evaluates the existing product at fixed constants. It does not
improve the underlying cycle inequality.

To see this, factor $Q$ starting at $t$ with row ratios
$(t+i)/(i+1)$ for $1\le i\le m$. Relative to $\prod_{j=3}^k P_j$,
the first $M$ factors of $Q/Z_m$ contribute
$$
 \sum_{i=1}^M\log\frac{(1+i/t)D_i}{(i+1)P_{i+2}}
 = M\log4+O(M\ell/L).
$$
Indeed $D_i=w_i+O(i)$ and $w_i=iL-(i+5)\log(iL)$.
Both $D_i/i$ and $P_{i+2}$ are comparable to $L$ on this interval,
and differ from $L/2$ and $L/8$ respectively by
$O(\ell+\log(M/i)+L/i)$. Use
$\sum_{i\le M}\log(M/i)=O(M)$ and $\log M=o(M\ell/L)$.
On $M<i\le5M$ the excess log contribution per row is
$(\log(4M/i))_++O(\ell/L)$ by (1), uniformly even at the switch
since taking positive parts is Lipschitz. Later rows have zero
excess by monotonicity. The integral of $(\log(4/x))_+$ from one
to $z$, plus $\log4$, is $F(z)$, and the Riemann sum costs $O(1)$
before division by $m$.

Finally the averages of $\log^r(k/j)$ over $3\le j\le k$ are
$r!+O((\log k)^r/k)$ for $r=1,2,3$, by monotone integral comparison.
Use $0\le\log(1+x)-x+x^2/2\le x^3/3$ for $x\ge0$
with $x=3\log(k/j)/(4P_k)$. Since $k\ge M$ and $P_k\le L$,
the discretization errors are absorbed in $O(P_k^{-3})$.
This proves (2).

For $t\sim k^2$ we have $M/m\sim aL^{-3/2}$ and $P_k\sim L/8$.
Exponentiating (2) now yields
$$
 P_{\rm eff}=P_k+\tfrac34+3P_k M/m-\frac{9}{32P_k}+o(1/P_k).
$$
Thus the gain over freezing all rows at $P_k$ includes the
constant $3/4$ from averaging the cycle terms and a smaller
positive term of order $L^{-1/2}$ from the seed and continuation.
More generally, for $t\sim k^2(\log k)^\gamma$ at fixed $\gamma<3$,
the term $3M/m$ in log divisor and the term $3/(4P_k)$ cross
in order at $\gamma=1$. For example, if
$t\sim\lambda k^2\log k$ with fixed $\lambda>0$, then
$P_{\rm eff}=P_k+3/4+(3a/8)\sqrt{\lambda/2}+o(1)$.
Here the cutoff constant $a$ and the cycle constant $C_0$ remain
unspecified, so these comparisons are meaningful at the same
choices of both.
