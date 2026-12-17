# Recomputing clique links with the remaining independence budget

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · [Short clique density](short-clique-density.md) · [Previous divisor](short-clique-divisor.md) · [Inverse counting](explore-inverse.md) · [Growing divisor](growing-divisor.md)

**Paper draft.** This argument combines the [new clique lower bound](clique-supersaturation.md)
and [density estimate](dense-short-cliques.md) with the earlier
information and deletion drafts. All logarithms are natural.

## Conclusions

Put $Q(k,t)=\binom{t+k-2}{k-1}$,
$X_j=t/(j^{3/2}\log t)$, $A_j=\log X_j$. For $k,X_k\to\infty$
and a sufficiently large absolute constant $C_0$, put
$$
 P_j=\frac{A_j-\log A_j-C_0}{2}.
$$
Then
$$
 \boxed{R(k,t)\le\lceil Q(k,t)P_k^{-(k-2)}\rceil .} \tag{1}
$$
For $t\le k^3$ one may use $k-1$ in the exponent, as well as for
each fixed polynomial power above the cutoff. For $t\sim k^\beta$,
$\beta>3/2$, this divisor is
$$
 \frac{\beta-3/2}{2}\log k-\log\log k+O_\beta(1).
$$
The [previous transfer](short-clique-divisor.md) has $2$ in place
of $1$ on the subtracted term. The new unrounded order divided by
its earlier counterpart with the same exponent is
$\exp[-(2+o(1))k\log A_k/A_k]$, by expanding the log ratio of the
two divisors. At power $1.88$ the leading term remains $.19\log k$.

There are two separate savings here. Using just the earlier short
clique density estimate together with the changing independence
budget below already proves (1) with
$$
 P_j=\frac{A_j-2\log A_j-C_0}{2}.
$$
The subtracted term at a fixed power is then $\tfrac32\log\log k$.

**Flow.** As in the inverse argument, condition on the independent
prefix when bounding the surviving family. At every pivot recompute
all clique link caps using the smaller remaining target on the other
color. Apply short clique density to the current support with these
caps and the actual residual law. Pay for the gain in the density
bound by allowing the potential slack to vary more slowly than the
density. Then use the existing exact survivor factors. Throughout
the argument the original row degree bound determines the scale of
the survivor factors.

## A general row with a changing target

Suppose $j\to\infty$, $t\le j^3$, $X_j\to\infty$. Set
$L=\log(t/j)$ and choose $0\le\theta\le1$ fixed. Write
$$
 P_j=\tfrac12[A_j-(1+\theta)\log A_j-C_0],\qquad
 1\ll P\le P_j,\qquad q=Pj/t,
$$
where $P\to\infty$. We have $A_j\le .75L$, $P\le3L/8$ and
$$
 P^{1+\theta} e^{2P}/X_j\le 2^{-1-\theta} e^{-C_0}. \tag{2}
$$

Consider a hypothetical avoiding graph of order $n$, with no
independent $t$-set and open degrees at most $qn$. The main example
has no $j$-clique. After choosing $v$ independent pivots,
$0\le v<t$, put
$$
 u_v=Pv/t,\qquad w_v=P-u_v,\qquad
 t_v=\max\{t-v,\lceil t/P\rceil\},\qquad
 r_v=P t_v/t,\qquad h_v=j/t_v=q/r_v.
$$
Here $\max(1,w_v)\le r_v\le1+w_v+P/t$. The current law is
supported on vertices distinct from and nonadjacent to the entire
prefix. Thus its support contains no independent $t_v$-set, even
if many positive atoms have been trimmed along the path.
We have $t_v/j\to\infty$, $t_v\le j^3$, and, uniformly,
$$
 A_j-\log P\le \log\frac{t_v}{j^{3/2}\log t_v}\le A_j,
$$
by monotonicity of $t_v/\log t_v$ for large $t_v$.

Assume that for these support graphs the common open neighborhoods
of $i$-cliques, including the empty clique, have orders at most
$M_v h_v^i$ for the ranks required by the density input, and that
$$
 \log M_v\ge j\log(t_v/j),\qquad
 \log(M_v/n)\le j(\log r_v+C_1), \tag{3}
$$
with $C_1$ fixed. In particular $\log n\ge j(L-\log P-C_1)$.

The density input needed at this pivot is the following bound for
independent draws from two laws $\rho,\sigma$ on the support. Put
$x=j^{-1}\log(M_v\sum\rho^2)$, $y=j^{-1}\log(M_v\sum\sigma^2)$.
For $0\le x,y\le2P$ assume open cross density at most
$$
 K h_v(1+x+y)^\theta e^{x+y}. \tag{4}
$$
For $\theta=1$ this follows immediately from the
[independent endpoint estimate](short-clique-density.md#probability-laws-and-information)
with parameter $t_v$. For $\theta=0$ apply the
[stronger estimate](dense-short-cliques.md) with $T=t_v$.
Indeed $t_v\ge t/P\ge t/A_j$, $t\le j^3$ and the support has
independence number strictly below $t_v$. We obtain the uniform
set inequality
$$
 \log(p(U,V)/h_v)\le (1+O(1/A_j))(x_U+y_V)+O(1),
 \qquad x_U=j^{-1}\log(M_v/|U|),\quad y_V=j^{-1}\log(M_v/|V|).
 \tag{5}
$$
Indeed the coefficient excess at the two law deficits costs only
$O(P/A_j)=O(1)$. For the passage from sets to laws use the same
level-set mixture as the cited estimate. If $Z$ is the deficit of a
random level set from $\rho$, then
$\mathbb E e^{2(Z-x)_+}\le7$ for $j\ge8$, enough since the
coefficient in (5) is eventually at most two. Use separate independent
levels for $\sigma$. The $O(1/A_j)$ may equivalently use the
corresponding logarithm at $t_v$, by the preceding comparison.

## Charging the terminal pivots

Use looped adjacency $A$ for deletion and the
[squared-mass potential](compensated-drift.md#paying-for-the-concentration-of-weights)
$$
 F_v(\mu)=p_A(\mu)+\lambda_v\sum_x\mu(x)^2,\qquad
 \eta_v=.1 e^{-w_v},\qquad
 \lambda_v=n\exp\left(-10j-q\sum_{a<v}(1+3\eta_a)\right)
$$
through $v=t$, where $w_t=0$. Maintain $F_v\le(1+\eta_v)q$.
The initial uniform law works since $e^{-10j}+1/n=o(q\eta_0)$.
A left Riemann sum gives
$3q\sum_{v<t}\eta_v\le.3j\int_0^P e^{u-P}du\le.3j$.
Thus $\lambda_v>1$ throughout by (3), and the invariant gives
$$
 \sum_x\mu(x)^2\le e^{(12+u_v)j}/n.
$$
Trim a vertex whenever its looped degree exceeds $(1+2\eta_v)q$,
without advancing $v$. At a trimmed atom of weight $z$ and degree
$d$, the new potential is
$(F_v-2zd+(1-\lambda_v)z^2)/(1-z)^2\le F_v$.
The squared-mass bound prevents collapse to a singleton.
After trimming the support still satisfies the same link conditions,
since all caps concern induced subgraphs.

For any two tested laws bounded by $e^{10j}\mu$, their squared
masses are at most $e^{(32+u_v)j}/n$. Hence
$x,y\le u_v+\log r_v+C_1+32\le2P$ eventually. Apply (4).
The cross density is at most
$$
 O(h_v P^\theta e^{2u_v}r_v^2)
 =O(q P^\theta r_v e^{2u_v}).
$$
The diagonal costs at most $e^{(32+u_v)j}/n=o(q)$ by
Cauchy–Schwarz and (3). Thus the
[diffuse-law test](growing-divisor.md#a-diffuse-bound-that-grows-with-the-divisor)
holds at the scale $C_v q$ with
$$
 C_v=C_2 P^\theta(1+w_v)e^{2u_v} \tag{6}
$$
for a sufficiently large absolute constant $C_2$ depending on
$K,C_1$. Indeed if an exceptional set of centers has $\mu$-mass
above $e^{-j}$, its normalized restriction is an admissible second
law. All $C_v$ are polynomial in $j$. In particular, since
$(1+w)e^{-w}\le1$ for $w\ge0$,
$$
 \frac{C_v q}{\eta_v}
 \le 10C_2\frac{P^{1+\theta}e^{2P}}{X_j\sqrt j\log t}=o(1).
$$

The [large observation estimate](growing-divisor.md#paying-only-for-large-observations)
and [survivor calculation](growing-divisor.md#selection-and-closure)
now apply to the trimmed law, with degree bound $2q$. The second
moment of each survivor factor is at most
$1+(1+2\eta_v)q+O(C_vq^2)\le1+(1+3\eta_v)q$, paid by
$\lambda_v/\lambda_{v+1}$. The same selection gives a pivot with
$$
 \frac{F_{v+1}-F_v}{q}
 \le O(q^2 C_v\log j/\sqrt j)
 \le O\left(\frac{P^2 C_v}{tX_j}\right).
$$
The permitted increment is
$\eta_{v+1}-\eta_v\ge(P/t)\eta_v$. Thus the cost divided by the
increment is at most
$$
 O\left(\frac{P C_v}{X_j\eta_v}\right)
 =O\left(\frac{P^{1+\theta} e^{2P}}{X_j}(1+w_v)e^{-w_v}\right)
 =O(e^{-C_0}). \tag{7}
$$
Choose $C_0$ large enough. All constants above are independent of
the chosen $C_0$ once $P$ is large. The potential invariant follows
at every step and the $t$ independent pivots contradict avoidance.

## Link caps and the row induction

For $t\le k^3$ freeze $P=P_k$ from the relevant formula for all
$j>\lfloor t^{1/3}\rfloor$ up to $k$. We have $P\le P_j$ uniformly.
Use $n=\lceil Q(j,t)P^{-(j-1)}\rceil$. The preceding unrounded row
order bounds each open degree strictly, giving degree fraction at most
$P(j-1)/(t+j-2)\le q$. This is the only input needing a preceding
row of the improved induction.

At each $v$ the support avoids $K_j$ and independent $t_v$.
For $0\le i<j$ the binomial bound for $(j-i,t_v)$ therefore
gives the requisite caps with
$$
 M_v=(et_v/j)^j\exp(j^2/t_v+\sqrt j).
$$
Indeed the logarithm is bounded by the tangent to
$z\log(et_v/z)$ at $j$, plus $j^2/t_v$, as in the
[earlier cap calculation](growing-divisor.md#a-diffuse-bound-that-grows-with-the-divisor).
The support contains only common nonneighbors of the prefix, so
adjoining any additional clique used for the cap causes no loss of
the independence restriction. By Stirling,
$\log(M_v/n)\le j\log(Pt_v/t)+o(j)$ uniformly, since
$\log t=o(j)$ and $j/t_v\le q=o(1)$. This proves (3).
No assumption that the full starting graph has independence below
$t_v$ has been used.

The [half-product seed](short-clique-divisor.md#seed-and-induction)
is unchanged because $P_k\le.5\log t$ in both cases. This also
covers $t\ge k^3$ with exponent $k-2$, or $k-1$ for fixed
polynomial powers. This proves both versions of (1).

## Product, book and join versions

Use the [piecewise product from the previous transfer](short-clique-divisor.md#products-books-and-joins)
with the new $P_j$, retaining the same frozen rows and multipliers.
Both density estimates use only the indicated link caps and the
independence restriction. In either case the active divisor
$t(j-1)P_j/(t+j-2)$ has log derivative with respect to $\log j$
equal to $1+O(1/A_j)+O(j/t)$, so increases eventually. It exceeds
the frozen one by $j=100M_0+2$.
The previous size calculation gives
$\log n\ge\log\Theta+j(L-\log P_j-O(1))$ at active rows, where
$\Theta$ denotes the fixed multiplier throughout this induction.
The degree comparison uses $P=P_j$ and is unchanged.

For joins
multiply the current $M_v$ by $U=R(H,K_t)$. At a remaining positive
spine size $b=j-2-i$ the same elementary recursion gives
$U\binom{t_v+b-1}b$, since $R(H,K_{t_v})\le U$. Thus $M_v h_v^i$
with this extra factor suffices. Only ranks with remaining dimension
at least $j/(3(\log j)^8)$ are needed for the short clique estimate.
The extra $\log(U/\Theta)=O_c(\log t)$ upper cost is $o(j)$.
For a book keep its original page count in the analogous cap,
also at polynomial cost. This verifies (3) for the active products.

## Checks and remaining bottleneck

At $v=0$, (6) has order $P^{1+\theta}$ as in the initial-target
calculation. At $t-v\asymp t/P$ its extra linear factor has fallen
from order $P$ to order one. The exponent in $\eta_v$ matters.
Keeping $.1e^{-2w_v}$ would leave an unbounded factor $1+w_v$
in (7). These are algebraic checks of the transfer only.

For $1\le w_v\le2$ there are $\asymp t/P$ steps. The sum there
of the scalar allowances $P^2 C_v/(tX_j)$ is already
$\asymp P^{1+\theta}e^{2P}/X_j$. Even paying the same scalar
estimate with arbitrarily redistributed bounded total slack would
therefore require this quantity to stay bounded. This is a limit on
the particular accounting using (6), without a matching lower bound
on the drift of actual graphs. A further improvement could come from
a smaller density loss, or a way to control the actual edge drift
more accurately on that interval.
