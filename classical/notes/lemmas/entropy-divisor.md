# A larger logarithmic divisor from clique entropy

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Clique entropy](clique-entropy.md) · [Original growing divisor](growing-divisor.md) · [Inventory](../../README.md)

**Mathematical draft for review.** Use natural logarithms and set
$$
 Q(k,t)=\binom{t+k-2}{k-1},\qquad
 X_k=\frac{t}{k^{3/2}\log t},\qquad A_k=\log X_k .
$$
When $k\to\infty$ and $X_k\to\infty$, the earlier denominator
$5$ can be replaced by **$3.08$** throughout:
$$
 R(k,t)\le\left\lceil Q(k,t)
              \left(\frac{3.08}{A_k}\right)^{k-2}\right\rceil . \tag{1}
$$
For $t\le k^3$ there is a stronger, ratio-dependent version. Write
$$
 L_j=\log(t/j),\quad z_j=A_j/L_j,\quad
 c(z)=1.54+.46z+\sqrt{(1.54+.46z)^2-4z},\quad
 P_j=A_j/c(z_j).
$$
Then
$$
 \boxed{\displaystyle R(k,t)\le
       \left\lceil Q(k,t)\,P_k^{-(k-1)}\right\rceil .} \tag{2}
$$
In this range $0<z_k\le.75$ eventually and $2.5<c(z_k)\le3.08$.
For $t\sim k^\beta$ the divisor is
$(\kappa(\beta)+o(1))\log k$, where
$\kappa(\beta)=(\beta-1.5)/c((\beta-1.5)/(\beta-1))$.

| $\beta$ | Previous coefficient | New coefficient, rounded down |
|---|---:|---:|
| 1.60 | .020 | .03320 |
| 1.88 | .076 | .13208 |
| 2 | .100 | .17640 |
| 3 | .300 | .57060 |

These comparisons are to the previous growing-divisor estimate.
At power 3 the original small-row product itself can do better.
All gains here concern constants per row. The starting power $3/2$
and the leading coefficient for fixed $k$ are unchanged.

## Choice of sampling length

At a row $j>\lfloor t^{1/3}\rfloor$ use $h=j/t$, $L=L_j$,
$A=A_j$, $z=z_j$, $P=P_j$, $c=c(z)$. We will need all rows up
to $k$. Then $0<z\le.75$, $A\to\infty$ uniformly, and
$A\le\tfrac12\log t$. The function $c$ is the larger root of
$$
 (c-2)(1/2-z/c)=.54(1-z).
$$
Indeed the quadratic $c^2-2(1.54+.46z)c+4z$ is negative at $2.5$
and nonnegative at $3.08$ on this interval. Its larger root decreases
with $z$ by implicit differentiation. Both $A_j$ and $z_j$ decrease
as $j$ increases, hence so does $P_j$. In particular $P/L=z/c\le.3$.

Put $\varepsilon=10^{-6}$, $\delta=10^{-5}$ and
$$
 D=(1+\varepsilon)P,\qquad
 b_0=\frac{.5-z/c}{1-z},\qquad b=(1-\delta)b_0 .
$$
Under the [clique entropy hypotheses](clique-entropy.md#setup-and-statement)
we claim that for sets $U,V$ of size at least $M e^{-Dj}$,
$$
 p(U,V)\le h\exp((1-\varepsilon)A). \tag{3}
$$
Suppose instead $\log(p/h)>(1-\varepsilon)A$. Apply the
[sampling step](clique-entropy.md#the-sampling-step) at $a=1/2$,
$l=\lfloor bj\rfloor$. Since $.2\le b_0\le2$, the lower bound
for its atom margin divided by $L$ is
$$
 .5-b(1-z)-\varepsilon b z-(1+\varepsilon)z/c
 \ge .2\delta-\varepsilon(2\cdot.75+.3)>0 .
$$
Thus (3) of that step holds for large $j$. The key point is that
the atom test uses the proposed **violating density** to the power
$l$, permitting more centers than if we used $h^l$.

By (2) of the clique entropy proof we may take $J(.5)=.2695$.
Consequently the log density ratio is at most
$$
 D(2+.539/b)+O(1)
 \le P\frac{1+\varepsilon}{1-\delta}
       \left(c-\frac{.001}{b_0}\right)+O(1)
 <(1-\varepsilon)A
$$
eventually. Here $c=2+.54/b_0$, and the strict margin times $P$
diverges. This proves (3).

## Uniformity in the deletion induction

For (2) freeze $P_*=P_k$ at every row of the
[growing-divisor induction](growing-divisor.md#starting-the-induction).
The seed $j_0=\lfloor t^{1/3}\rfloor$ holds since
$P_*\le(\log t)/5$. At each later row one may more generally take
$P_*\le P_j$ with $P_*\to\infty$, provided the preceding order ratio
is at most $q=P_*j/t$ and $\log(M/n)\le o(jP_j)$ for the link
envelope $M$ and tested order $n$. Here these are immediate by the
same degree comparison and Stirling estimate. The binomial link
bound $M h^i$, $M=(et/j)^j\exp(j^2/t+\sqrt j)$, used previously
through rank $.42j$, holds through all $i\le(1-1/128)j$ by the
same tangent inequality. In particular every prefix used in
the entropy argument has the necessary link caps.

Use the growing diffuse constant $C=\exp((1-\varepsilon)A_j)$.
It is polynomial in $j$ and
$$
 Cq\le \frac{P_j}{\sqrt j\log t}=o(1).
$$
For clarity set $\omega=\varepsilon/10$. At pivot number $v$
use the potential coefficient $n\exp(-10j-(1+4\omega)qv)$.
Maintain potential at most $(1+\omega)q$ and trim at degree
$(1+2\omega)q$. This coefficient stays above one since
$\log n\ge jL-o(jP_j)$ and $P_j/L\le.3$.
The squared mass is at most $\exp((12+(1+4\omega)P_*)j)/n$.
In the [diffuse-law argument](growing-divisor.md#a-diffuse-bound-that-grows-with-the-divisor)
discard atoms above $\exp((40+(1+4\omega)P_*)j)/n$.
The resulting probability caps suffice for (3), since
$$
 D-(1+4\omega)P_*-40-j^{-1}\log(M/n)
 \ge(\varepsilon-4\omega)P_j-40-o(P_j)\to\infty .
$$
The diagonal and discarded atoms cost $o(q)$. The cross-density
bound (3) is $Ch$, so $P_*\to\infty$ supplies all required slack
for the threshold $Cq$.

The [large observation estimate](growing-divisor.md#paying-only-for-large-observations)
and [exact survivor argument](growing-divisor.md#selection-and-closure)
now apply without a new constant depending on $C$. In particular
the second moment is at most $1+(1+3\omega)q$ eventually.
The total drift relative to $q$ is bounded by a fixed multiple of
$$
 \frac{P_*^2 C}{X_j}\le P_j^2 e^{-\varepsilon A_j}=o(1)
$$
uniformly. This closes the induction, proving (2). For $t\ge k^3$
the [small-row bound](uniform-sparse.md#inductive-estimate)
has ratio at most $(k-1)(3/\log t)^{k-2}$ before rounding, which
is at most $(3.08/A_k)^{k-2}$ eventually since $A_k\le\log t$.
This proves (1). The proof has very large implicit thresholds.

## Stronger continuation for cliques, books and joins

In the [piecewise product](growing-divisor.md#keeping-all-the-earlier-divisors-including-for-books)
replace the original $P_j$ by the present $P_j$. Keep the old
$V_{M_0},D_0,J$ and use
$$
 \widehat Z_k=V_{M_0}\prod_{j=J+1}^k
    \frac{t}{\max\{D_0,t(j-1)P_j/(t+j-2)\}} .
$$
The active divisor is increasing because the derivative of
$\log P_j$ with respect to $\log j$ is $O(1/A_j+1/L_j)=o(1)$
uniformly. This follows from the formula for $c$ on $[0,.75]$,
where $c$ and $c'$ are bounded and $c>2.5$. Every such row has
$t<j^3$ eventually since $J$ is of order $\sqrt{t/(\log t)^3}$.
The active divisor is at least the old one, so the last frozen row
still lies within the first $100M_0$ spines if reached.

For the join argument the binomial factor times
$U=R(H,K_t)$ bounds all clique links used here, since their remaining
spines are positive even at rank $\lfloor(1-1/128)j\rfloor$ for
large $j$. With the old multiplier $\Theta$ from sampling, $U/\Theta=O_c(t)$.
Thus $\log(M/n)\le o(jP_j)$ by the previous product size calculation,
now with the extra factor $U$ in $M$ and $\Theta$ in $n$. In detail,
the first $J$ rows cost $O(J\log\log t)$ beyond the $j\log j$
term, and the later rows cost $O(j\log P_j)$ by monotonicity.
The first cost is $o(jP_j)$ by dividing at $j=t^{.55}$ as before.
The link caps require no upper bound on $U$, thanks to the
probability bucketing in the entropy proof. All the previous
product conclusions for cliques, books and joins therefore hold
with $\widehat Z_k$.

The rational check
brackets the table entries and tests the strict scalar margins.
The proof uses the earlier deletion and product drafts and has
not been formalized.
