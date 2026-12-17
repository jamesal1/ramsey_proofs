# 1. The two-sided comparison

[Contents](README.md) · [Construction arguments](constructions.md) · [Derivation with error terms](notes/lemmas/classical-comparison.md)

## Two-sided envelope

Let $m=k-2$, $Q=\binom{t+k-2}{k-1}$, $r=t/k$, $L=\log t$. Suppose both $k$ and $r$ tend to infinity. Put

$$
 H=\log r,\qquad h=\log H,\qquad
 Y=\frac{t}{k^{3/2}\sqrt L},\qquad
 D=1+\max(0,\log Y),\qquad W=h+\min\{H/k,hk\}.
$$

The combined drafts give absolute positive constants $c,C$ such that

$$
 \boxed{t\left(\frac{c r}{H W}\right)^m
       \le R(k,t)\le t\left(\frac{C r}{D}\right)^m.}
$$

Here $H$ is a ratio logarithm. The deletion chapters use the same letter locally for an induction height, a different quantity. The factor $t$ and the exponent $k-2$ matter when $k$ grows slowly.

**Upper side.** The product of the binomial row ratios gives $\log Q=\log t+m\log r+O(k)$ by Stirling's formula. When $Y$ is large the [cycle estimate](sparse.md#the-growing-divisor) gains $(\log Y-O(1))/2$ in each row. Below a fixed large threshold the ordinary binomial bound suffices by enlarging $C$. This also handles oscillating $Y$. The order being rounded tends to infinity, so a ceiling changes the constant by at most an absolute factor.

**Lower side.** The [joint field choice](notes/targets/growing-flags.md#approaching-the-construction-ceiling) gives a denominator at most a constant times $H(h+H/k)$ in the base. If $hk\le H/k$, then $k\le\sqrt{H/h}$, $L\sim H$ and $\log L\sim h$. In this region the [common quotient](notes/lemmas/intermediate-refresh.md) gives a denominator $O(Hhk)$ instead. Take the better construction. The maximum of the smaller of $H/k$ and $hk$ is $\sqrt{Hh}$. Thus a simpler bound, valid even along sequences crossing those regions, is

$$
 R(k,t)\ge t\left(\frac{c' r}{H^{3/2}\sqrt h}\right)^m .
$$

## How much is undetermined?

Write $S=m^{-1}\log(Q/R)$. The comparison gives

$$
 \log D-O(1)\le S\le\log H+\log W+O(1).
$$

The following widths refer to the difference between the displayed estimates. They measure the uncertainty in our bounds and need not be attained by any graph.

| Range | Width per row, up to $O(1)$ | Main input that would have to change |
|---|---|---|
| $k\lesssim\sqrt{H/h}$ | $\log(kh)$ | Dimension cost of the projection |
| $\sqrt{H/h}\lesssim k\lesssim H/h$ | $\log(H/k)$ | Last scan of the incident construction |
| $H/h\lesssim k\le t^{2/3-\epsilon}$, fixed $\epsilon>0$ | $\log h$ | Construction beyond the ordered-list ceiling |
| $Y\to\infty$ with $\log Y=o(H)$ | $\log h+\log(H/\log Y)$ | Transition in the upper divisor |
| $Y=O(1)$ with $r\to\infty$ | $\log H+\log h$ | A diverging upper divisor |

For $k=H^{a+o(1)}$ with $0\le a\le1$, divide by $\log H$. The lower and upper limits for $S/\log H$ lie between $1$ and $1+\min(a,1-a)$ up to $o(1)$. Thus the two slow-growth estimates lose the most at the balance point $k\asymp\sqrt{H/h}$.

For $k=t^{\alpha+o(1)}$, $0<\alpha<2/3$, one has $H\sim(1-\alpha)L$, $\log Y\sim(1-3\alpha/2)L$ and $W\asymp\log L$. Substitution gives the more informative pair

$$
 \log Q-m(\log L+\log\log L+O_\alpha(1))
 \le\log R\le\log Q-m(\log L-O_\alpha(1)).
$$

This proves the second-term comparison in the introduction. At $t=k^{3/2}\exp((\log k)^\delta)$, $0<\delta<1$, the corresponding interval for $S/\log H$ is $[\delta,1]$ up to $o(1)$. Replacing the extra exponential by $\exp(\log k/\log\log k)$ restores agreement on that scale. At $t=k^{3/2}(\log k)^\gamma$, fixed $\gamma>1/2$, the cycle divisor is only $\frac12(\gamma-\frac12)\log\log k+O_\gamma(1)$. These different limits explain why a fixed-power statement alone misses the transition.

## Fixed rows

Normalize by $F=t^{m+1}/(m! L^m)$. At three the [two-bite construction of Hefty, Horn, King and Pfender](https://arxiv.org/abs/2510.19718) and the upper estimate give the comparison $(1/2+o(1))F\le R(3,t)\le(1+o(1))F$. At four, [Shangguan's preprint](https://arxiv.org/abs/2612.25127) reports a positive constant times $t^3/L^2$, while the upper coefficient on this latter scale is $1/2$. A typical random sample of that host has a further [construction-specific restriction](structure.md#triangle-density-at-four).

For each fixed $k\ge5$ our comparison is

$$
 c_k\,\frac{F}{(\log L)^m}\le R(k,t)\le (1+o(1))F .
$$

The lower coefficient $c_k=m!(c/k^2)^m$ comes from a statement uniform through $k\le\sqrt L$. The [stronger fixed-row upper expansion](deletion.md#fixed-row-corrections) changes a lower-order term. A strict improvement of the factorial coefficient in any fixed row would transfer to every later fixed row. Indeed at a step with preceding bound $D\sim C t^m/L^{m-1}$, one has $\log D\sim mL$, so $tD/\log D\sim (C/m)t^{m+1}/L^m$. For a limsup bound first add positive slack to $C$ and then send it to zero.

## Three upper comparisons worth keeping separate

1. The factorial expression $F$ results from replacing each ideal row divisor by $iL$. This substitution works with relative error $o(1)$ for $m=o(L/\log L)$.
2. The ideal recurrence uses $b_0=L$ and $b_{i+1}=b_i+L-\log b_i$. Equivalently $\exp(b_m)=t^{m+1}/\prod_{i=0}^{m-1}b_i$. Keeping the real divisors allows the much finer multiplier questions in [Chapter 3](deletion.md). For $m=t^{\alpha+o(1)}$ with $0<\alpha<1/2$, typical $b_{i-1}/(iL)$ for $i$ a fixed fraction of $m$ tends to $1-\alpha$. Thus the scale change already contributes order $m$ to the logarithm.
3. When $t/k$ stays bounded, the natural exponential comparison is with $Q$. Its rate per $k$ is $(1+r)\log(1+r)-r\log r$ for $t/k\to r$. Use the maximum of valid lower rates and minimum of valid upper rates. Bounds against different reference expressions cannot be multiplied together.
