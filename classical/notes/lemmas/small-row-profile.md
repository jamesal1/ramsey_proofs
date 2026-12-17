# The small-row endpoint of the ideal recurrence

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Proof flow · [Earlier profile](centered-factor.md)

**Mathematical deduction from finite Lean estimates, outside Lean.**
Use natural logs, $L=\log t$, $\ell=\log L$, $m=k-2$,
$b_0=L$, $b_{i+1}=b_i+L-\log b_i$, $v_i=\log(i+1)/L$,
$c(v)=(v+(1-v)\log(1-v))/2$. For each fixed $\beta<4/9$ there
is a constant $C$ such that eventually, uniformly for $0\le m\le t^\beta$,
$$
 R(m+2,t)\le\left\lceil\exp\{b_m+Lc(v_m)+C\ell v_m\}\right\rceil. \tag{1}
$$
The old allowance $C\ell$ becomes $C\ell v_m$, so it vanishes in
the transition below. These are upper multipliers, with no matching
lower bound asserted.

* If $\log(m+1)=o(\sqrt L)$ then $R(m+2,t)\le(1+o(1))e^{b_m}$.
  If $\log(m+1)/\sqrt L\to x<\infty$ the multiplier is at most
  $\exp(x^2/4+o(1))$, since $c(v)=v^2/4+O(v^3)$.
* Relative to the factorial expression, uniformly when
  $m\ell/L$ is bounded, the same ceiling gives
  $$
   R(m+2,t)\le \frac{t^{m+1}}{m!L^m}
            \exp\left(\frac{m\log L+\log(m!)}L+o(1)\right).
  $$
  Thus $m\ell/L\to\lambda<\infty$ gives multiplier
  $e^{2\lambda+o(1)}$. This describes the transition at the end
  of the former $1+o(1)$ factorial window.

## The local price

Set $H_i=b_i+Lc(v_i)+C\ell v_i$ and
$D=t\exp(H_i-H_{i+1})$. For $i\ge1$ in the induction put
$s_i=-\tfrac12\log(1-v_i)$, so
$$
 D\le b_i\exp(-z_i),\quad
 z_i=\frac{s_i+C\ell/L}{i+2},\qquad
 c(v_i)+(1-v_i)s_i=v_i/2.
$$
This follows by convexity and the increment of $\log(i+1)$.
The exponent actually subtracted from $\log b_i$ is uniformly
$o(1)$, since $s(v_{i+1})=O(\log(i+2)/L)$, so $D\ge2$.
Also every preceding divisor is at most the corresponding $b_j$.
We have $b_i\ge(i+1)(L-\log(i+1)-\ell)$ by the trivial upper
estimate $b_j\le(j+1)L$. Hence $b_i\ge(i+1)L/2$ eventually and
$$
 b_i(1-e^{-z_i})\ge (1-v_i)Ls_i-O(\ell)+C\ell/10 .
$$
Indeed use $1-e^{-x}\ge x-x^2/2$ on $s_i/(i+2)$.
The denominator shift costs $O(Ls_i/(i+2))=O(1)$, the square
costs $O(Ls_i^2/(i+2))=O(1)$, and the discarded $\ell s_i$
is $O(\ell)$. The additional exponent $C\ell/(L(i+2))$
gives at least $C\ell/10$ separately for large $t$.
Thus $H_i-D\ge\tfrac12\log H_i+(C/10-O(1))\ell$.
The same argument applies if an increasing nonnegative term $E_i$
with $E_i=o(iL)$ and $\Delta E_i=o(1)$ is added to the heights.
It then gains $E_i+\Omega(iL\Delta E_i)$ in this last inequality.

## Graph induction

Take the fixed rank in sharp_rank
whose exponent $B$ satisfies $\beta<B/(1+2B)$, with constants $J,P$.
For $H_i\ge L^J$ its other hypothesis
$(1+2B)\log H_i+P\ell\le BL$ holds eventually since
$H_i\le2(i+1)L$. Increase $C$ to pay $(30J+30)\ell+1$ in addition
to $\tfrac12\log H_i$. On an avoiding graph of the proposed next
order, every $(r+1)$-clique link when $2(r+1)L\le H_i$ has size
at most $e^{H_{i-r}}\le e^{H_i}(H_i/t)^r$ by the earlier rows.
Indeed $r\le i$ and adjoining the roots lowers the forbidden
clique size by $r+1$. Integer avoiding orders lie strictly below
the real ceilings before rounding. Thus the local implication applies.

At $i=0$, $D\le L\exp(-C\ell\log2/L)\le L-4$, and
[three](../../../off-diagonal/Discard/HitThree.lean) applies with
degree bound $t$ and zero edge codegrees. The initial row is $R(2,t)=t$.
For $i\ge1$ and $H_i<L^J$ use
[independence](../../../off-diagonal/Discard/HitBound.lean) at
$U=e^{H_i}$. Here $3L\le2H_i$, $12\log H_i\le L$ eventually,
and the rank-two link cap $e^{H_{i-1}}\le UH_i/t$ follows from
the preceding divisor even at $i=1$. Choose $C$ large enough to
pay $5\log H_i+1010$ in this range as well. This proves (1).

Finally for $1\le i\le m=O(L/\ell)$,
$b_{i-1}=iL-\sum_{j<i,\ j\ge1}\log b_{j-1}$, and
$\log b_{j-1}=\log(jL)+O(\ell/L)$.
Expanding the logarithm and summing gives
$$
 \sum_{i=1}^m\log(iL/b_{i-1})
 =\frac1L\sum_{i=1}^m\left(\log(iL)+O(1+\ell/i)\right)
   +O(m\ell^2/L^2)
 =\frac{m\ell+\log(m!)}L+o(1).
$$
Here $\sum_{j<i}\log(i/j)=O(i)$ supplies the uniform inner error.
The left side is exactly the log ratio of $e^{b_m}$ to the
factorial expression. Stirling gives the stated limit and rounding
costs $o(1)$ in log order.
