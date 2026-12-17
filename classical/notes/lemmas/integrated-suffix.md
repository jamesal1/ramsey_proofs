# Integrating the suffix ranks at larger fixed ratios

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Frontier](../../README.md) · Mathematical draft.

Fix a prime power $q>2$, use base-$q$ logs except $\ln$, and put
$\lambda=-\log(1-1/q)$, $u=1/\lambda$. For $t/k\to r$ fixed,
take any applicable row below. Then
$$
 \boxed{\displaystyle\liminf k^{-1}\log R(k,t)\ge1-u/(2r)+C/r^2.}
$$

| Minimum $r$ | Maximum $u/r$ | $C$ | $A$ | $c$ | $M$ | $v$ | $e$ | $l_0$ |
|---|---|---|---|---|---|---|---|---|
| 4 | .68 | .012 | .029 | .060 | .180 | .093 | .041 | .025 |
| 5 | .55 | .023 | .050 | .105 | .225 | .140 | .041 | .049 |
| 10 | .55 | .041 | .050 | .105 | .230 | .206 | .040 | .0828 |
| 100 | .55 | .105 | .050 | .105 | .220 | .390 | .010 | .189 |

For $r\ge10$, $u/r\le.55$, this beats the parameter family in
[the fractional rank bound](field-envelope.md). Its gain is below
$\rho H/(5ur)$, with $\rho(1+(1-\rho)H)<u/(2r)$, $\rho<.275$
and $H<1/(2-\rho)$ since $uc_q<1$. Thus $r^2$ times that gain
is below $1/(10(3-2\rho))<.041$.

## The two ends

Put $E=C/r$ and take positive $s<1-u/(2r)+E/r$. Use the
[nonincident list and pattern count](fixed-ratio-overlap.md#1-the-cost-of-a-prescribed-pattern)
at $N=\lfloor q^{sk}\rfloor$. Write $y=z_i/k$ for log loss of forms,
$g_i$ for preceding regular count, $G$ for total regular count.
For prescribed positions we need cost $r-u/2+E$ in units of $k^2$,
allowing $o(1)$ errors. The original pattern cost is at least
$r-u/2+\lambda(G/k-u)^2/2-o(1)$.

Since $1-s>.49u/r$, the early prefix count excludes $\lceil crk\rceil$
stalls at $y\le A$ with high probability. Indeed the prefix ending
at that many stalls uses at most $(cr+uA+o(1))k$ positions.
Its cost $cr$ beats $s(cr+uA)$ by $.49c>A$.

Put $b=.49u/r$. With high probability for each $j\le Mrk$,
every $j$ stream forms at distinct positions have rank at least
$b j/(1+j/k)$. For $a=\lfloor b j/(1+j/k)\rfloor$, containment in
some $a$-space has cost before scaling at least
$(j-a)(k-1-a)-O_q(j)$ by counting subspace bases and dividing
by the number of bases per space. This is at least
$(1-b)jk-O_q(j)$, paying for the positions with fixed positive
slack per $jk$. Sum over $j$.

If at least $\lfloor Mrk\rfloor$ stalls have $y\ge1-v/r$, all
final $\lfloor Mrk\rfloor$ positions lie in this range by monotonicity.
Count the prefix as usual. Suffix forms must belong to the available
set at its start, costing at least $(1-v/r)k-O_q(1)$ each.
Given these forms, impose rank tests only on the nested suffixes.
By [terminal ranks](ternary-improvement.md#two-refinements-to-the-pattern-bound)
the extra cost of the suffix points is at least
$\lambda\sum_j(b j/(1+j/k)-1)$ over the proper suffixes.
The original pattern charged at most $k$ per suffix slot. Thus the
net saving in units of $k^2$ is at least
$$
 \frac{.49}r\int_0^{Mr}\frac{x}{1+x}\,dx-Mv-o(1)
 =.49\left(M-\frac{\ln(1+Mr)}r\right)-Mv-o(1).
$$
This increases with $r$ apart from the error. At the four starting
ratios it exceeds $.004,.0047,.006,.006$ respectively, all above
$E$ there. Use $\ln 1.72<.543$, $\ln 2.125<.754$, $\ln 3.3<1.194$
and $\ln 23<3.136$. No remaining draws are conditioned on the
global rank test.

## Interior stalls

Set $\eta=e/r$. Since $G/k\le u+o(1)$, at least
$(r-u-cr-Mr-o(1))k$ interior stalls remain. Multiplying this
coefficient by $\eta$ gives more than $E$ in each row. Thus it
suffices to exclude a stall set of size $\ge q^{z_i-\eta k}$
anywhere at $A\le y\le 1-v/r$. Otherwise each interior stall
pays $\eta k-O_q(1)$ extra using just the history.

Let $\nu=-\log((q^2-3q+3)/q^2)$, so $2.70<\nu u<3$ and
$\nu\le1$ by [the middle estimate](ternary-middle.md).
Write $\gamma=\sqrt{2Eu}$. We can discard $G/k<u-\gamma$
by the original cost. Then $g_i/k\ge uy-\gamma-o(1)$ by remaining
regular decay and $\nu\gamma\le\sqrt{6E}$. For $y\le.4$ improve to
$$
 g_i/k\ge uy-\frac E{1-y-\gamma/u}-o(1)
$$
by [excess decay](ternary-improvement.md#two-refinements-to-the-pattern-bound).
Indeed $y-\lambda g_i/k$ costs at least this excess on every
remaining regular step, of which there are at least
$(u(1-y)-\gamma-o(1))k$.

The [quadruple estimate](ternary-improvement.md#an-energy-witness-for-any-fixed-field)
saves $l(\nu g_i/k-2y-\eta)-o(1)$ for any $2l<1-y-\eta$.
Use the following choices. The first two lines are for the
first parameter row only. All margins are fixed for fixed $r$.

| Interval | $l$ | Lower bound for the bracket up to $o(1)$ |
|---|---|---|
| $[.029,.04]$ | $.47$ | $.70(.029)-.003/.91-.01025$ |
| $[.04,.4]$ | $.29$ | $.70(.04)-.003/.55-.01025$ |
| $[.05,.4]$ for the other rows | $.29$ | $.70(.05)-.0046/.54-.0082$ |
| $[.4,.8]$ | $.094$ | $.70(.4)-.167-.01025$ |
| $[.8,.95]$ | $.019$ | $.70(.8)-.167-.01025$ |
| $[.95,1-v/r]$ | $l_0/r$ | $.665-\sqrt{6E}-e/r$ |

Here $\gamma/u<.06$ and in the first row $\gamma/u<.05$.
The first two products exceed $.003$, the next three exceed $.0046$.
On the final line $2l_0+e<v$ and $l_0$ times the bracket exceeds
$C$ by substitution at the smallest $r$ in each row. Hence all
savings exceed $E$. Union over masks, marked steps, available sizes
and positions as in the pattern count proves absence with high
probability. Triangularity excludes $K_k$, proving the claim.
