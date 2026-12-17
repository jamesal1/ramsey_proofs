# Variable stall costs through the first ternary switch

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. [Target](../targets/growing-flags.md#beyond-the-full-first-moment).
Fix a prime power $q>2$. Logs have base $q$.
Write $\lambda=-\log(1-1/q)$,
$u=1/\lambda$, $t/k\to r=u+\delta$, $0<\delta\le .15$.

In the iid [nonincident construction](fixed-ratio-overlap.md#statement)
the exponential threshold for an independent $t$-set is
$$
 s_*(r)=1-\frac{u}{2r}+\frac{\lambda\delta^2}{6r}.
$$
Indeed [adjacent repetitions](adjacent-witnesses.md) give existence
above this exponent. We prove absence with high probability for
$N=\lfloor q^{sk}\rfloor$, $s<s_*(r)$. For $q=3$ this includes the old
binary-ternary field switch. The absence side gives a Ramsey lower
bound since the clique number is below $k$.

## Exceptions before exposing the ends

Use the [pattern estimate](fixed-ratio-overlap.md#1-the-cost-of-a-prescribed-pattern)
on all $t$ positions. Let $G$ count regular steps, $g_i$ those before
$i$, and $y=z_i/k$ where $z_i$ measures the log loss of forms before
$i$. Write $B_i$ for the points causing a stall. Costs below are negative
log probabilities for prescribed positions, in units of $k^2$ and
up to $o(1)$. We have $u>2.7095$, $\lambda<.3691$,
$s<.528$ and
$$
 sr<r-u/2+\lambda\delta^2/6\le r-u/2+.00375\lambda .
$$
Thus a saving greater than $.00375\lambda$ over $r-u/2$ suffices to
exclude a family by a union bound. Masks, choices of a marked step
and its integer domain size cost $q^{o(k^2)}$ possibilities.

The pattern cost is at least $r-u/2+\lambda(G/k-u)^2/2$.
Discard $G/k<u-.087$ since $(.087)^2/2>.00375$.
We always have $g_i/k\le uy+o(1)$, and on the remaining paths
$g_i/k\ge uy-.087-o(1)$ by applying the regular decay bound
to the remaining regular steps.
For $y\le .5$ improve this using
[excess decay](ternary-improvement.md#two-refinements-to-the-pattern-bound).
The nondecreasing excess $z_i-\lambda_k g_i$, with
$\lambda_k=-\log(1-1/q+1/k)$, costs at least its value on each
remaining regular step above the pattern estimate. There are at
least $(u/2-.087-o(1))k$ such steps. Discard excess above $.0031\lambda k$
since $.0031(u/2-.087)>.00375$. Thus $g_i/k\ge uy-.0031-o(1)$ there.

For the [additive quadruple argument](ternary-improvement.md#an-energy-witness-for-any-fixed-field)
put $\nu=-\log((q^2-3q+3)/q^2)$. Then $2.70<\nu u<3$, so
$\nu\le1$ using $\nu=1$ for $q=3$ and $u>4$ otherwise.
Indeed the upper bound follows by comparison to $(1-1/q)^3$.
For the lower bound, $\nu u-2=-\ln(1-z+z^2)/\ln(1+z)$
where $z=1/(q-1)$. For $q=3$ it equals $u-2$. For $q\ge4$
it exceeds $1-z+z(1-z)^2/2$, which is $20/27$ at $q=4$
and exceeds $3/4$ at $q\ge5$.

At every step allow a stall cost of $(1+\eta)k$ in unscaled
units, up to $O(\log k)$, using the following table for $y\le 1-.065\lambda$.
Use the first applicable row.

| $y$ at most | $\eta$ | $l$ | Extra saving if the stall set is large |
|---|---|---|---|
| $.05$ | $.70y-.018\lambda$ | $.45$ | $.45(.018\lambda-.0093\lambda)$ |
| $.5$ | $.0501\lambda$ | $.20$ | $.20(.70\cdot.05-.0031-.0501\lambda)$ |
| $.95$ | $.0501\lambda$ | $.015$ | $.015(.70\cdot.5-.087-.0501\lambda)$ |
| $1-.065\lambda$ | $.0501\lambda$ | $.007\lambda$ | $.007\lambda(.70\cdot.95-.087-.0501\lambda)$ |

Indeed if $\eta\le0$ the original stall estimate suffices. For
$\eta>0$, exclude any step with $|B_i|\ge q^{z_i-\eta k}$ by
the additive quadruple estimate.
Each row satisfies $2l<1-y-\eta$ with fixed slack. The saving
$l(\nu g_i/k-2y-\eta)$ is at least the last column
up to $o(1)$, hence greater than $.00375\lambda$. The first
row uses $.0031\nu\le .0093\lambda$. The table now follows
by multiplying the small-set point probability by $O(q^{-z_i})$
for form success. Check the small-set condition from the past
at each indicated step. No conditioning on absence of global
exceptions is needed.

## Counting with both ends revealed

Take $D=\lfloor .168k\rfloor$ and expose the first $D$ points and
the last $D$ forms. Write $h_1,h_2$ for the two ranks and
$b_j=(D-h_j)/k$ for the **normalized** deficits. Let $L$ be the
number of regular middle steps. We have $L/k\ge u-.087-.336>u-.43$.
Use the [end estimate](ternary-ends.md) with these
parameters. Its accounting is that of
[the two ends](post-saturation.md#counting-both-ends-with-the-middle),
with the $L$ regular middle steps paying both avoidance losses.
Write $S$ for the number of middle stalls divided by $k$. If each
of these stalls is first charged just $k$ in unscaled units, the
resulting cost is at least
$$
 b_1+b_2+S+
 \frac{\lambda}{2}\left[(r-b_1-b_2-S)^2+b_1^2+b_2^2\right]. \tag{1}
$$
Indeed for a regular middle step after $g$ regular middle steps the
point must avoid the final list and the form must be available after
all preceding points. Together they cost at least
$\lambda(h_1+h_2+g)+T_1+T_2-O(1)$ in unscaled units with $T_j$
the extra log losses of the two ends. This yields the cross terms
in the square and pays the end estimate's error terms.

Put $p=\delta/3\le.05$, $A=b_1-p$, $B=b_2-p$. Refine the
middle stalls by their labels $y$. All costs in the next list
are surpluses above $k$, divided by $\lambda k$, up to $o(1)$.

* For $y\le.05$, we have $y\ge\lambda h_1/k-o(1)$ by avoidance
  of the initial basis. The first row gives at least
  $.70(.168-b_1)-.018\ge p-.70A$.
* For $.05<y\le1-.065\lambda$ the table gives at least
  $.0501>p$.
* For $y>1-.065\lambda$, drop the stall requirement. The form still
  costs at least $(1-.065\lambda)k-O(1)$ and the point must avoid the
  final basis at cost at least $\lambda h_2-O(1)$. These costs
  add since the form bound is uniform given the point. Thus
  the surplus is at least $.168-b_2-.065\ge p-B$.

## Joint optimization

Let $E,Z$ be the numbers of first- and last-range middle stalls
divided by $k$. Add $\lambda(pS-.70AE-BZ)$ to (1), subtract
$rs_*(r)$ and divide by $\lambda/2$. The result is
$$
 (A+B+S)^2+A^2+B^2-2Ax-2Bz,
 \qquad x=.70E,\quad z=Z.
$$
This is nonnegative throughout $x,z\ge0$, $x+z\le S$. It is
affine in $x,z$. At the origin it is a sum of squares, at
$(S,0)$ it is $(A+B)^2+A^2+(B+S)^2$, and the last vertex is
symmetric. Thus the cost is at least $rs_*(r)-o(1)$, sufficient
after a union bound over $N^t$ position choices. In particular
the terminal stall charge can fall below its stationary value
when the terminal list has low rank. The quadratic terms in
(1) pay for the entire shortfall.
