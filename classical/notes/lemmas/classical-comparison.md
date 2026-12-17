# Comparing the two sides for growing clique targets

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Proof flow · [Regime guide](../../README.md)

**Deductions from the workspace drafts, outside Lean.** Put $m=k-2$,
$r=t/k$, $L=\log t$, $\ell=\log L$, $Y=t/(k^{3/2}\sqrt L)$ and
$Q=\binom{t+k-2}{k-1}$. All logs are natural.

## What is determined on both sides?

Suppose $k,r\to\infty$. Put $H=\log r$, $h=\log H$ and
$$
 D=1+(\log Y)_+,\qquad
 W=h+\min\{H/k,\ hk\}.
$$
All comparisons are eventual, so $h>1$. The saving per row
$\mathcal S=m^{-1}\log(Q/R(k,t))$ satisfies
$$
 \boxed{\log D-O(1)\ \le\ \mathcal S\
 \le\ \log H+\log W+O(1).}                                \tag{1}
$$
The left side follows from the [cycle divisor](cycle-drift.md)
when $Y\to\infty$ and from $R\le Q$ on bounded subsequences.
The divisor there is comparable to $D$ as $Y\to\infty$ and
rounding costs $o(1)$ per row since $D\le 1+H$ and $r/H\to\infty$.

For the other side use $Q=t r^m e^{O(k)}$ by the row ratios
$(t+i)/(i+1)$ and Stirling. The [combined incident and nonincident
bound](../targets/growing-flags.md#approaching-the-construction-ceiling)
gives $R\ge t(cr/[H(h+H/k)])^m$ since
$1+\log\min(k,H)\le 1+h$. The exponent is $m$ even when
$H/k$ is large. Thus the old $H/m$ error from using the
nonincident bound alone is unnecessary.

If $hk\le H/k$, then $k\le\sqrt{H/h}\le\sqrt L$,
$L=H+\log k\sim H$ and $\ell\sim h$. The [common quotient](intermediate-refresh.md)
gives $R\ge t(ct/[Lk^2\ell])^m$
and hence $R\ge t(c' r/[Hhk])^m$. Taking the better
construction proves (1) on every sequence.

### Where the logarithmic gap is largest

The width between the displayed bounds in log order is
$m\log(HW/D)+O(k)$. The two contributions are the loss
$m\log W$ on the construction side relative to the base $r/H$,
and $m\log(H/D)$ from the upper estimate relative to that base.
For $k\le H$, $D\sim H$. In this range the construction loss
per row obeys
$$
 \log W=\log h+\left[\min\{\log k,\log(H/(kh))\}\right]_++O(1).
$$
It peaks up to additive constants at $k\asymp\sqrt{H/h}$,
where $W\asymp\sqrt{Hh}$. Indeed for smaller $k$ use $hk$,
and for larger $k$ use $H/k$. This also proves the uniform
consequence for **every** $k,r\to\infty$
$$
 R(k,t)\ge t\left(\frac{c r}{H^{3/2}\sqrt{\log H}}\right)^m .
$$
The peak describes these estimates per row. It is not a lower
bound on the true gap or an obstruction to other constructions.

If $k=H^{a+o(1)}$ for fixed $0\le a<\infty$ with $k\to\infty$,
then $D\sim H$ and (1) gives
$$
 1-o(1)\le \frac{\mathcal S}{\log H}
 \le 1+\max(0,\min(a,1-a))+o(1).
$$
In particular the second term agrees even for $k=H^{o(1)}$
and $k=H^{1+o(1)}$. More generally when $\log W=o(\log H)$
and $\log D\sim\log H$, we have
$$
 \log R=\log Q-(1+o(1))k\log\log(t/k).                     \tag{2}
$$
This includes every fixed power $t\sim k^\beta$, $\beta>3/2$,
and also $t=k^{3/2}\exp((\log k)^{1-o(1)})$, for example
$t=k^{3/2}\exp(\log k/\log\log k)$. The second term is determined
even for some powers approaching $3/2$ from above.

At fixed $\beta>3/2$ the width of (1) in log order is
$k\log\log\log k+O_\beta(k)$. For
$t=k^{3/2}\exp((\log k)^\delta)$, $0<\delta<1$, the coefficient
of $k\log\log k$ in the saving lies between $\delta-o(1)$ and
$1+o(1)$. For $1<\beta\le3/2$ the current upper bound only forces
a constant per row at $t\sim k^\beta$. The [construction obstruction](../targets/growing-flags.md#result)
concerns the specified ordered lists. It gives no universal upper
bound on $R$.

## The cubic logarithmic boundary

This calculation evaluates the upper bound alone. Take ordinary
cliques in the [translated recurrence](spine-profile.md#keeping-a-divisor-close-to-the-final-ideal-height)
and fix the same sufficiently small $a>0$ and cycle constant $C_0$.
Let $M=\lfloor a\sqrt{t/L^3}\rfloor$, $z=m/M$. Use its unrounded
order $Z_m^*$, taking the centered envelope $e^{h_m}$ through $M$.
Uniformly for $z$ in compact subsets of $(0,\infty)$,
$$
 \boxed{\log (Q/Z_m^*)^{1/m}=\log(L/2)+\log G(z)
 +\frac{[1+6(1-4/z)_+]\ell+B(z)}{L}+o(1/L),}              \tag{3}
$$
where
$$
 G(z)=\begin{cases}
 1 & z\le1,\\
 e^{1-1/z}/z & 1\le z\le4,\\
 e^{3/z}/4 & z\ge4 ,
 \end{cases}
 \quad B(z)=\frac1z\int_0^z
 \begin{cases}
 2(1+\log2-\log(a\min(x,1))) & x\le4,\\
 -6\log(ax)-4C_0 & x>4
 \end{cases}\,dx .
$$
In particular $G$ has matching first derivatives at both switches.
For $t\sim\lambda k^2(\log k)^3$ the leading divisor per $\log k$
is $G(\sqrt{8/\lambda}/a)$. Use the actual $z$ in (3) to keep
the smaller terms. The cutoff constant is unspecified.

To verify (3), factor $Q$ as above. On the first $\min(m,M)$
rows we may replace the starting product by $e^{b_{\min(m,M)}}$
at total log cost $O(L+M/L^3)=o(M/L)$ by the centered estimate.
Use $b_0=L$, $b_{i+1}=b_i+L-\log b_i$.
The effective factor in row $i$ is then
$(1+i/t)b_{i-1}/(i+1)$. For $i>M$ replace $b_{i-1}$ by the
frozen divisor $D_*=b_{M-1}+O(M/L^2)$ and take the maximum
of that effective factor and $P_{i+2}$, where
$P_j=(\log(t/(j^{3/2}\sqrt L))-C_0)/2$.
Replacing $(1+i/t)/(i+1)$ by $1/i$ costs
$O(\log M+M^2/t)=o(M/L)$ in the sum of logs.

Write $x=i/M$. For $L^{-2}\le x\le1$ the
[seed expansion](spine-profile.md#comparing-with-the-previous-continuation)
gives
$$
 b_{i-1}/i=L/2+\ell/2+1+\log2-\log(ax)+o(1).
$$
The earlier rows cost $O(M\ell/L^2)$ after subtracting $\log(L/2)$
and integrating the displayed logarithmic correction, since
$b_{i-1}/i\asymp L$ and $\log x$ is integrable at zero.
For bounded $x>1$ the two choices are
$$
 \frac{L/2+\ell/2+1+\log2-\log a+o(1)}x,\qquad
 L/8+7\ell/8-\tfrac34\log(ax)-C_0/2+o(1).
$$
The switch can be taken at four in the average to error
$O(\ell^2/L^2)$. Only a band of width $O(\ell/L)$ can change
winner, with log differences $O(\ell/L)$. Expand each logarithm,
with the same quadratic error, and use Riemann sums. The only
singular term is $\log x$ with average discretization error
$O(\log M/M)$ by Stirling. The leading log correction averages
$0,-\log x,-\log4$ on the three successive pieces, giving
$\log G(z)$. The relative coefficients of $\ell/L$ are $1,1,7$,
and the remaining constants give $B(z)$. This proves (3).
The interpolation sharpens the description of the product.
Improving the leading coefficient at $t\sim k^2$ remains open.
