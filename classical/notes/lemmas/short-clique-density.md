# A density estimate from short cliques and common neighbors

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Joint count](inverse-divisor.md) · [Ramsey application](short-clique-divisor.md)

**Mathematical draft.** Shorten the clique and choose just enough
centers to retain their entire entropy deficit. Both coefficients
then fall in the same step. An allowance depending on the remaining
dimension pays for the errors even with a growing number of steps.

## Statement

Let $j\to\infty$, $t/j\to\infty$, $t\le j^4$, $h=j/t$, $L=\log(1/h)$.
Use open adjacency in a graph with independence number at most $t$.
Assume every $s$-clique, including the empty one, has at most
$M_s=M h^s$ common neighbors for $s<j$, with $\log M\ge jL$.
Write $x=j^{-1}\log(M/|V|)$ and $y=j^{-1}\log(M/|U|)$ for nonempty,
possibly overlapping sets. Their edge density satisfies
$$
 \boxed{p(U,V)\le C h(1+x+y)\exp(x+y).} \tag{1}
$$
Here $C$ is absolute. Only ranks leaving at least $j/(3H^4)$
vertices of the target are needed in the following parameterized bound.

Allow also the [colored moment](color-moment.md) setting, with main
clique links as above, last-color clique number at most $t$, auxiliary
decrement sum $f$, and $B=6(t+j)\max(1,f)$. Put $T=f\log B$,
zero in the original case. For any integer $100\le H\le(\log j)^2$,
$$
 \log(p/h)\le (1+21/H)(x+y)+\log H+O(1+H^5T/j). \tag{2}
$$
All constants are uniform. For (1) take $H=\max(100,\lceil x+y\rceil)$
when $x+y<L$, using $p\le1$ otherwise.

## Probability laws and information

Two useful versions of (1) hold for arbitrary probability laws on
the vertices. They use different measures of concentration.

* For **independent** endpoints with laws $\mu,\nu$, the same bound
  (1) holds with a changed absolute constant and
  $x=j^{-1}\log(M\sum\mu^2)$, $y=j^{-1}\log(M\sum\nu^2)$.
* For **forced adjacency**, take any joint law of $(\xi,\zeta)$
  supported on edges, with these marginals. With
  $D=(2\log M-H(\mu)-H(\nu))/j$ one has
  $I(\xi;\zeta)\ge L-D-\log(1+D)-O(1)$.

For the independent version, represent $\mu$ as a mixture of uniform
laws on $V_s=\{v:\mu(v)>s\}$ using mixing measure $|V_s|\,ds$.
Write $S=\sum\mu^2$ and $Z=j^{-1}\log(M/|V_s|)$.
The bounds $|V_s|\le\min(1/s,S/s^2)$ give
$$
 \mathbb E e^{j(Z-x)/4}
 =S^{-1/4}\int_0^\infty |V_s|^{3/4}\,ds\le 6
$$
by splitting at $S$. Thus $\mathbb E e^{2(Z-x)_+}\le7$ for $j\ge8$.
Use independent levels on both sides, apply (1) and absorb each
factor $(1+w)e^w$ for a positive excess $w$ by $e^{2w}$.

For the information version assume $D\le L$, as otherwise the claim
is immediate. Bucket each marginal separately with unit log width
as in the argument for (6) below. The two bucket entropies total
$O(\log j)$, and the expected sum of the uniform set deficits is
at most $D+O(\log j/j)$ by the entropy chain rule. Apply (1) to
each bucket pair, use the divergence bound for forced adjacency
and average using concavity of $\log(1+z)$. This proves the second
claim. Both deductions use only the rectangle estimate at the root.

## Induction across link dimensions

In a link of an $s$-clique write $m=j-s$. Use $x,y$ now for the
deficits relative to $M_s$, divided by $m$. Set
$$
 a=1/H,\qquad \kappa_m=1000+\log(Hj/m)+100H^5 T/j .
$$
At this link work with the enlarged caps
$M'_{i}=M_{s+i}\exp((m-i)\kappa_m)$ for $0\le i<m$.
Their ratio is $h'=h e^{-\kappa_m}$ and $L'=\log(1/h')$.
Put $X=x+\kappa_m$, $Y=y+\kappa_m$, $W'=\log(p/h')$.
We prove bounds
$$
 W'\le d(X+Y),\qquad 1\le d\le2. \tag{3}
$$
A violation implies $\kappa_m\le L$, $X+Y\le 2L$ and $p>h$.
We may arrange $x\le y$ by taking the higher-deficit side for centers.

Start with $d_0=2$ in all links $m\ge j/H^4$. At each update
replace $d$ by
$$
 d_+=1+(1-a/2)(d-1)+10a^2 \tag{4}
$$
and divide the minimum dimension by $1-a$. All $d$ lie in $[1,2]$.
After $N=\lceil 2H\log H\rceil$ steps, $(1-a)^{-N}\le H^4$
by $-\log(1-a)\le a/(1-a)$, and $d_N\le1+21/H$.
Thus the root gives (2), since $(\log H)/H$ is bounded.

## A surplus in the lower count

For an update use $r=\lfloor am\rfloor$ clique vertices in $V$
and $l=\lfloor bm\rfloor$ centers in $U$ where
$$
 b=(1-a)/d .
$$
At the initial step only, use $a=b=1/2$ in the rank formulas,
keeping the same $\kappa_m$. Count ordered configurations $Z$ as
in the [joint count](inverse-divisor.md#the-joint-count). Each center
is adjacent to the full clique and centers may repeat. We claim
that for a violation of the proposed output (3),
$$
 \log Z\ge r\log|V|+l\log|U|
 -\left(\binom r2+rl\right)L'+rlW'+200 r^2. \tag{5}
$$

Indeed $\log(p/h)\ge x+y+\kappa_m$. The log atom margin prior
to subtracting the combinatorial cost is at least
$$
 m[(1-a-b)L+b\log(p/h)-x]\ge mb\kappa_m ,
$$
using $a+b\le1$, $L\ge\log(p/h)$ and $(1-a)(x+y)\ge x$.
The atom coefficient in the [colored count](color-moment.md#sampling-and-entropy)
has log at most $T+rL+r\log(100j/r)$, by the binomial bound.
Here $r\ge m/(2H)$, $b\ge .49$ and $m\ge j/H^4$. Consequently
$T+r\log(100j/r)+\log2\le mb\kappa_m$ for the short ranks
($r/m\le .01$). At the initial half rank use instead
$r\log(100j/r)\le (m/2)\log(300j/m)$, also sufficient.
Thus the retained mass in the lower bound is at least $p^l/2$
after the atom subtraction.

The remaining log gain relative to the count using $h'$ is at least
$$
 \sum_{i=1}^{r-1} i\log\frac{i}{6(t+r)h'}-rT-r\log 2 .
$$
Since $r/(6(t+r)h')\ge \exp(1000+100H^5T/j)/24$,
$\sum_{i<r}i\log(r/i)\le r^2$ and $T/r\le2H^5T/j$, this exceeds
$200r^2$ for large $j$. This proves (5) uniformly. At the initial
step the upper count from the enlarged caps alone yields
$W'\le mX/l+mY/r-200r/l$, contradicting $W'>2(X+Y)$
since $L=O(\log j)$.

## Entropy at the smaller scale

Consider an update and suppose (3) holds with $d$ at the input
dimensions. For $i<r$ it applies inside every further $i$-clique
link. If we retain the parent scale $\kappa_m$ there, the additive
error in (3) is at most
$(2d-1)(\kappa_{m-i}-\kappa_m)\le 6a$.
For any random adjacent pair in that link with marginal entropy
deficits $g,y_*$ from $\log M'_i$, this gives
$$
 I(\xi;\zeta)\ge L'-d(g+y_*)/(m-i)-10a. \tag{6}
$$
For detail, use [separate marginal buckets](inverse-divisor.md#two-entropy-deficits)
of width $a$ on $\log(M'_i\nu(v))$. Conditional on its own bucket
each marginal is at most $e^a$ times uniform, costing $2a$.
Divergence from the product of these bucket laws is at least minus
the log probability of adjacency. The entropy of either bucket
index is $O(\log j)$, since we may assume both deficits at most
$(m-i)L'$ or (6) is trivial. Indeed the negative tail of the log
mass is bounded by $e^{-z}$ at $-z$ by the size cap, so the expected
absolute index is $O(1+mL'/a)$ and comparison with a two-sided
geometric law suffices. The two bucket entropy costs divided by
$m-i$ are $o(a)$ even at the smallest dimension. This proves (6)
without a bound on $\log M$.

Draw uniformly from the $Z$ configurations. Denote by $g_i,y_i$
the deficits from $\log M'_i$ in conditional entropy of the next
clique vertex and of the first center given the first $i$ clique
vertices, averaged over that prefix. As in the [joint entropy identity](inverse-divisor.md#two-entropy-deficits),
exchangeability and (6) imply
$$
 \begin{aligned}
 g_0&\ge mX,\quad y_0\ge mY,\\
 g_{i+1}&\ge(1-2d/(m-i))g_i-10a &&(i<r-1),\\
 y_{i+1}&\ge(1-d/(m-i))y_i-dg_i/(m-i)-10a &&(i<r).
 \end{aligned}
$$
Conditional on the clique, the centers are independent and uniform
on its common neighbors in $U$. Thus comparing the entropy chain
rule to (5) gives
$$
 rl W'\le rmX+lmY-\sum_{i<r}g_i-l y_r-200r^2. \tag{7}
$$
Unroll the center recurrence. In $\sum g_i+l y_r$ the coefficient
of $g_i$ becomes
$$
 1-\frac{ld}{m-i}\prod_{i<v<r}(1-d/(m-v))\in[0,1],
$$
since $ld\le (1-a)m$. This is why we shorten the center sample.
We can substitute the lower recurrence for every $g_i$.
Dropping both $10a$ errors now costs at most $10ar(l+r)<30r^2$.

With $F=(1-a)^d$, $I=\int_0^a(1-z)^{2d}\,dz$, the resulting lower
bound for the sum and terminal term, before the error, is
$$
 m^2[IX+bF(Y-(1-F)X)]+O(mL).
$$
Indeed the equality sequences with initial values $mX,mY$ and
zero error have $g_i=mX\prod_{v<i}(1-2d/(m-v))$ and
$y_i-g_i=m(Y-X)\prod_{v<i}(1-d/(m-v))$, extending the model
sequence $g_i$ through $r$. Each product with exponent $w$
differs from $(1-i/m)^w$ by $O(1/m)$ by taking logs.
Summation, endpoint evaluation and both floors cost $O(mL)=o(r^2)$.
Thus (7) gives, absorbing all errors in the surplus,
$$
 W'\le u X+vY,\qquad
 u=\frac{d(a-I)}{a(1-a)}+\frac{F(1-F)}a,\quad
 v=\frac{1-F}a . \tag{8}
$$

## Both coefficients decrease toward one

For $1\le d\le2$ the second derivative of $(1-z)^d$ on $[0,a]$
lies between $d(d-1)$ and $2$ (use
$d(d-1)(1-z)^{d-2}\le2$, by monotonicity in $d$).
Hence $d a-a^2\le1-F\le d a-d(d-1)a^2/2$.
Also $a-I\le da^2$ by the tangent at zero. Therefore
$$
 v\le d-(d-1)a/2,\qquad
 u-v\le\frac{d^2a}{1-a}-\frac{(d a-a^2)^2}{a}\le9a^2.
$$
This proves (4), completing the induction. At $d=1$ we get
$v=1$, $u=1+2a^2/(3(1-a))$. Thus this particular symmetric
update alone does not continue below one per side.

Arithmetic and finite checks
are separate from this proof. The earlier joint count and weighted
clique lower bound remain dependencies.
