# Propagating a two-vertex bound through the spine

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Proof flow · [Many roots](many-root-books.md) · [One rate change](one-rate-switch.md)

**Mathematical draft outside Lean.** Write $L=\log t$, $\ell=\log L$,
$v_i=\log(i+1)/L$, $c(v)=(v+(1-v)\log(1-v))/2$,
$U_i=L^9i^9/t^4$. A fixed graph $J$ for the induction can vary with
$t$. Write $s=R(J,K_t)$, and $R_i=R(K_i\vee J,K_t)$.
For books $s$ is exactly the number of pages. For ordinary cliques
take $J=K_2$, so $s=t$ and $R_i=R(i+2,t)$.

Suppose $R_2\le\lceil e^{x_2}\rceil$ and
$$
 b_2-O(1)\le x_2\le 2L^3,\qquad st\le K e^{x_2}x_2^2/t,       \tag{1}
$$
where $K$ is fixed and $b_0=L$, $b_{i+1}=b_i+L-\log b_i$.
For $i\ge2$ define
$$
 x_{i+1}=x_i+L-\log x_i .
$$
There are constants $a,C>0$ such that for $2\le m\le M=
\lfloor a\sqrt{t/L^3}\rfloor$,
$$
 \boxed{\log R_m\le x_m+Lc(v_m)+C(v_m\ell+U_m).}              \tag{2}
$$
A continuation past $M$ is given below. It improves the order
also for ordinary cliques. All results using the high rows depend
on the centered and cycle drafts where indicated.

### Examples of starting orders

* Use [many roots, (1)](many-root-books.md) for
  $s\ge t$, $\log(st)\le L^3$, taking the logarithm of its
  upper bound including the $1+o(1)$ error.
* For $s=\lfloor ct/\sqrt L\rfloor$ and fixed $c>0$ use
  $x_2=b_2+\log F(c^2)+o(1)$ from the
  [integer test](rounded-pages.md). Since $e^{b_2}\sim t^3/(2L^2)$,
  both conditions in (1) hold. A negative initial shift of
  bounded size is allowed.
* For cliques use $x_2=b_2+O(\ell/L)$ from the
  [small-row estimate](small-row-profile.md).

The change in the iterate from a different starting height obeys
the exact formula
$$
 x_m-b_m=(x_2-b_2)\prod_{i=2}^{m-1}(1-1/\xi_i)
$$
for intermediate heights $\xi_i$ between $x_i$ and $b_i$.
For $x_2=b_2+O(L)$ the product is $(1-v_m)(1+o(1))$ uniformly
through $M$. Indeed $|x_i-b_i|\le O(L)$, $b_i\gg(i+1)L$ and
$b_i=(i+1)(L-\log(i+1)+O(\ell))$ by summing the recursion.
Replacing $1/\xi_i$ with $1/b_i$ costs $O(1/L)$ in the sum,
the squared terms cost $O(1/L^2)$, and integral comparison gives
$\sum 1/b_i=-\log(1-v_m)+O(\ell/L)$.
Thus at $s=t^d$ with fixed $d>1$ and $m=t^{v+o(1)}$, $0<v<4/9$,
the contribution of the starting height above $b_m$ is
$((d-1)(1-v)+o(1))L$. Merely multiplying the clique envelope
by $s\sqrt L/t$ would charge $(d-1+o(1))L$.
At $\log(m+1)=o(\sqrt L)$ a fixed multiplier such as $3/4$
survives up to $1+o(1)$.

## Checking the translated rows

For clarity use explicit heights, with $m_0=\lfloor
t^{4/9}/(L\ell^{70})\rfloor$, and sufficiently large fixed constants,
$$
 h_i=x_i+Lc(v_i)+C_1\ell v_i+
 \tfrac12\ell^{600}U_{\min(i,m_0)}
 +\ell^{200}U_{\min(i,m_0)}^{1/3}
 +C_2[\log^+(i/m_0)+U_i+\ell^{2/3}U_i^{1/3}].                 \tag{3}
$$
The two capped terms are $O(\ell^{-10})$ and exponentially small
for $i\le t^{1/8}$. All additions are nondecreasing with increments
$o(1)$ uniformly, by $U_i/i\le a^8/L^3$ and the cutoff in the two
large powers of $\ell$. The last bracket is $O(v_i\ell+U_i)$
by the [row sum](one-rate-switch.md#summing-the-local-price).
Increasing $C$ covers rounding.

In a step from $i$ to $i+1$ let $D=t e^{h_i-h_{i+1}}$.
Then $2\le D\le x_i\le h_i$. The [row price](small-row-profile.md#the-local-price)
gives $h_i-D\ge\frac12\log h_i+(C_1/10-O(1))\ell$
when $x_i=O((i+1)L)$, since $x_i\ge b_i-O(1)$ and
$x_i(1-e^{-z})$ increases with $x_i$ for $z\ge0$.
When $x_i$ is larger and $h_i\le L^{J_0}$ for a fixed $J_0$,
use directly $h_i-D\ge C_1\ell/10$ from the increment of $v_i$.
In that whole initial range take $C_1$ large enough to pay
$O_{K,J_0}(\ell)$, including the constant in (4) of many roots
with the small-height choice. Its proof works unchanged up to
$Y\le L^{J_0}$ since $\log Y=O_{J_0}(\ell)$, using two hits
throughout. The degree cap is $e^{h_i}$. For $i=2$ the edge cap
is $st$ by the star bound, so use $\lambda=1$ by (1).
For $i\ge3$ the previous divisor gives edge cap
$e^{h_{i-1}}\le e^{h_i} h_i/t$, so use $\lambda=0$.

Take $J_0>6$ large enough for the fixed-rank theorem in the
[small rows](small-row-profile.md#graph-induction) at exponent
$1/8$. Above $L^{J_0}$ we have $i\gg L^{J_0-1}$,
$h_i\le(1+o(1))(i+1)L$ and $h_i\asymp iL$.
Every required rank $r+1$ with $2(r+1)L\le h_i$ leaves at
least two spine vertices, since $i-r\ge2$.
Its link has order at most
$e^{h_{i-r}}\le e^{h_i}(h_i/t)^r$ by the preceding divisors.
The fixed-rank theorem therefore applies up to $i+1\le t^{1/8}$.
Use [centered blocks](centered-blocks.md#local-and-row-conclusions)
from there through $m_0$. The first two extra powers of $U_i$ in
(3) pay their charges exactly as there. Use
[one change of rate](one-rate-switch.md) on the remaining rows.
For those rows the last bracket contributes at least
$\Omega(C_2 L(1+U_i+\ell^{2/3}U_i^{1/3}))$ to $h_i-D$ by taking
differences, paying the local loss since $h_i\asymp iL$.
Taking $a$ small supplies the required lower bound on $t/h_i^2$.
This proves (2) with the indicated heights.

## Keeping a divisor close to the final ideal height

Let $X=x_{M-1}$ and fix $C_3$ sufficiently large. Use
$$
 D_*=X-C_3 M/L^2,\qquad
 P_j=\tfrac12(\log(t/(j^{3/2}\sqrt L))-C_0),\qquad
 D_j^{\rm cyc}=t(j-1)P_j/(t+j-2).
$$
After $M$, the unrounded order is
$$
 \boxed{Z_m^*= e^{h_M}\prod_{i=M+1}^m
              \frac{t}{\max(D_*,D_{i+2}^{\rm cyc})}.}         \tag{4}
$$
Then $R_m\le\lceil Z_m^*\rceil$ when
$t/((m+2)^{3/2}\sqrt L)\to\infty$. Without any condition
on $m>M$ we may omit the cycle terms and use just $D_*$.

To verify a step with $D_*$, let $U$ be the preceding order.
All previous divisors from spine three onwards are at most $X$.
The new graph of order $\lceil tU/D_*\rceil$ would have each
$(r+1)$-clique link of size below $U(X/t)^r$ whenever
$2(r+1)L\le H_*=X+1$. These ranks all leave at least two
spine vertices. Use a uniform subset of size
$$
 n_*=\left\lceil\frac{te^{H_*}}{D_*+1}\right\rceil.
$$
It fits since $U\ge e^{h_M}>e^{H_*}$. Conditional on retaining
the roots, the mean sampled link size is at most
$$
 \frac{n_*}{tU/D_*}U(X/t)^r
 \le (1-1/(3X))e^{H_*}(H_*/t)^r .
$$
The cap on the right without its slack is at least $e^{H_*/2}$.
Hypergeometric upper tails summed over at most $n_*^{r+1}$
retained tuples at each rank are $o(1)$, since each tail is
$\exp(-\Omega(e^{H_*/2}/X^2))$. Thus a sample meets every local
cap simultaneously. At $H_*$ the [shared-clock local bound](shared-clock.md#the-local-goal)
requires
$$
 H_*-(D_*+1)\ll L\ell+H_* L/(t/H_*^2)^4=O(M/L^2).
$$
This contradicts the choice of $C_3$. This step uses the local
graph conclusion independently of the meaning of the original
forbidden subgraph.

For the other steps the [cycle estimate](cycle-drift.md#growth-and-stopping)
applies with the [changing target and join caps](iterated-divisor.md#product-book-and-join-versions).
In detail $D_j^{\rm cyc}$ increases on this range and first
exceeds $D_*$ at $j=(4+o(1))M$. For the order lower bound,
every preceding divisor is at most $2 D_j^{\rm cyc}$, including
the first part since $X/D_*\to1$. Hence the order is at least
$\exp(j(\log(t/j)-\log P_j-O(1)))$ for $j=i+2$.
At the reduced last target $T$ one uses
$s\binom{T+b-1}b$ for a remaining spine of size $b$.
Condition (1) implies $\log s=O(L^3)=o(j)$ here. This verifies
the extra log cost in the diffuse estimates, while the preceding
row caps the degree by the required fraction $jP_j/t$.
Thus the induction continues once the cycle divisor wins.

## Comparing with the previous continuation

For ordinary cliques fix the same sufficiently small $a$ and same
cycle constant $C_0$ in [the earlier product](endpoint-divisor.md).
Let $Z_m$ denote that unrounded order. If $m/M\to z\in[1,\infty]$
with $m\ge M$ in the cycle range, then
$$
 \boxed{\log(Z_m/Z_m^*)=
  (2(3/5+\log 2)\min\{z,4\}+o(1))\,M/L.}                   \tag{5}
$$
The comparison holds also for the two products frozen without
cycle terms when $z$ is finite, with $z$ in place of the minimum.
This is an improvement at fixed choices of constants, still
subexponential in $m$.

To verify it, put $w_i=iL-(i+5)\log(iL)$,
$s_i=4(i-100L^2)_+/(5L)$ and $d_i=w_i e^{s_i-s_{i-1}}$,
the previous divisors. Uniformly for $M/L^2\le i\le M$,
$$
 \begin{aligned}
 b_{i-1}/i&=L-\log(iL)+1+\log2+o(1),\\
 d_i/i&=L-\log(iL)+2/5+o(1).
 \end{aligned}
$$
Indeed sum $\log b_{j-1}=\log(jL)+\log(1-v_{j-1})+O(\ell/L)$
for $1\le j<i$. Stirling gives the $1$ and the second logarithm
averages to $-\log2+o(1)$, by restricting first to $j\ge i/L$.
The second line uses $w_i/(iL)\to1/2$. Each omitted early log
ratio is bounded, so summation gives
$\log V_M-b_M=(2(3/5+\log2)+o(1))M/L$.
The difference $h_M-b_M$ is $O(L+M/L^3)=o(M/L)$ and
$\log(D_*/d_M)=(2(3/5+\log2)+o(1))/L$.
Both switches occur at $(4+o(1))M$. The $o(M)$ rows between
the switches each contribute at most $\log(D_*/d_M)$.
This proves (5). At $t\sim k^2$ it saves a further factor
$\exp((8(3/5+\log 2)+o(1))M/L)$ in the upper order.
It does not change the leading $.25\log k$ cycle divisor there.
