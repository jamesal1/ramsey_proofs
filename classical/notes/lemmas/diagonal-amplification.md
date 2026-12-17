# Shifting the weight to avoid the small-tilt loss

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Mathematical draft for review · [Tensor estimate](diagonal-persistence.md) · [Half-density calculation](cyclic-diagonal.md)

**Result.** Conditional on the earlier graph arguments and numerical
certificates, the proposed eventual upper bound is
$R(k,k)\le 3.41634782^k$. The log exponent improves by more than
$1.28\cdot10^{-6}$ over the previous half-density calculation.

## Proof flow

The [first quantitative use of the tensor inequality](diagonal-persistence.md#explicit-exclusion-for-the-last-row)
saved the same amount on the row blue cost at every weight. Its
hardest step was the last one, where the tilted overlap was multiplied
by only about $1/56$ inside an exponential. A fourth-moment estimate
from such a test is expensive.

Use the final half-density row at starting slope $1.056$ in the
[newer calculation](cyclic-diagonal.md#changing-the-off-diagonal-input).
Keep the starting global plane and all earlier donor estimates fixed.

1. **Shift the weights.** Increase each positive weight by the same
   $\eta>0$, leaving the red and column costs unchanged and paying
   $\lambda\eta$ more on the row blue target. This improves the diagonal
   rate when $\lambda$ is below the old rate. The increment inequalities
   between positive weights are unchanged.
2. **Split at the cost of extra weight.** For a fixed local tilt the
   late steps can afford the changed coefficients by the old scalar
   method alone. Use the tangent derivative and the donor's average
   mass bound to justify the split. Check the initial step separately
   since it has no donor.
3. **Only pay the moment cost at early steps.** Keep the two entropy
   remainders together, pass to a common overlap scale and use the
   exact product identity for the Gram kernel. Its fourth and fifth
   moments rule out the remaining local failures.

## Price of changing the weight

Use the [local comparison](diagonal-persistence.md#the-two-tests-with-the-entropy-remainder-retained),
including the score normalization, subpair maximum, atom bound and
choice of density gap. Here $p=1/2$. Write $l=-\log(1-s)$,
$m=-\log s$, $b=s/(1-s)$. The old costs are bounded below by
$$
 A=-\log p+w l+bz,\qquad C=D_p(r)+w m-rz.
$$
Use $W=w+\eta$ and the new lower costs $A,C+\lambda\eta$.
Assume for contradiction that both child scores at all pivots are
bounded above by the parent score times the exponentials of the
negative new lower costs. Work along a sequence of such failures
with $N\to\infty$, taking limits as in the earlier proof.

For clarity, $Y=G_{iv}/(m_v z)$ is the directed overlap with the
score computed at weight $W$, and $m_v$ is the pivot's red column
mass, distinct from $m$. Under two independent optimizing row draws,
$Y$ has mean zero. Let $R,B$ be the red and blue pair events and
$q=\Pr(B)$. The limiting diagonal mass is zero. Put $a=1$ on blue
and $a=-b$ on red, $d=Y-a$. Set
$$
 L=\frac{W}{rz},\qquad t_R=\frac{d}{rL},\quad
 t_B=\frac{d}{L},\qquad \phi(t)=e^t-1-t .
$$
The two variational inequalities give
$$
 \mathbb E\mathbf1_R e^{t_R}\le(1-s)\exp(\eta l/W),
 \qquad
 \mathbb E\mathbf1_B e^{t_B}\le s\exp(\eta(m-\lambda)/W).
$$
Indeed at weight $W$ the unshifted formulas for the red and blue
costs would be $A+\eta l$ and $C+\eta m$. Thus the slacks in the two
tests are respectively $\eta l$ and $\eta(m-\lambda)$. The individual
variational inequalities allow signed slacks, by the same
$u(1+\log(v/u))\le v$ comparison for any $v>0$.

Subtract the constants and linear terms as before. Convexity gives
$\phi(rt_R)\le r\phi(t_R)$, so
$$
 \begin{aligned}
 F:=\mathbb E\phi(d/L)
 &\le r(1-s)(\exp(\eta l/W)-1)+s(\exp(\eta(m-\lambda)/W)-1)\\
 &\quad +(q-s)\left(\frac{rz}{W(1-s)}-(1-r)\right).
 \end{aligned} \tag{1}
$$
The last term is nonpositive at every donor step, since $q\ge s$
and $rz\le w(1-s)(1-r)$. At the initial step equality holds in
the latter relation, so the term is $(s-q)(1-r)\eta/W$.

The marginal price is
$$
 H(s,r)=-\log s+r\frac{1-s}{s}(-\log(1-s)).
$$
It decreases in $s$ and increases in $r$ since the derivative of
$(1-s)l/s$ in $s$ is $(s-l)/s^2<0$. The two exponential terms
together are bounded above by
$$
 (\eta/W)s(H(s,r)-\lambda)+(\eta/W)^2 \tag{2}
$$
when $l,|m-\lambda|\le1$ and $\eta/W<.01$, by Taylor's theorem.
Thus if $H$ is sufficiently below $\lambda$ no moment estimate is
needed. This is where the small tilts cease to matter.

## The moment test on the remaining interval

Write $D=\mathbb E|d|$. For every real $x$,
$\phi(x)\ge x^2/(2+|x|)$. For $x<0$ this follows from
$e^{-u}\ge(2-u)/(2+u)$ for $u=-x\ge0$, by differentiation or
the series for $\operatorname{arctanh}$. Hence
$$
 D\le L(F+\sqrt{2F}),\qquad |q-s|\le D/(1+b). \tag{3}
$$
For the first inequality apply Cauchy–Schwarz to
$\mathbb E|d/L|$, and for the second use $\mathbb E Y=0$.

Use the [Gram normalization and tensor inequalities](diagonal-persistence.md#the-gram-matrix-in-the-same-normalization)
at weight $W$. The Gram construction uses only score optimality,
the margin and the atom estimates, so changing the costs does not
affect it. In the joint limit with reversed overlap $Y'$, the Gram
entry $S$ lies between $Y,Y'$ and satisfies $S^2=YY'$. The two
orientations have the same law with the same color. Also
$\mathbb E S^4\ge3(\mathbb E S^2)^2$ and $\mathbb E S^5\ge0$.
For $b\le1$, this gives
$$
 \mathbb E S^2\ge\mathbb E a^2-2D\ge b-3D.
$$
Indeed $YY'\ge a^2-|a|(|Y-a|+|Y'-a|)$ by the product identity
and the triangle inequality, and $\mathbb E a^2=b$ at $q=s$.

Take $P(x)=x^4+.1x^5$. For $|a|\le1$ and $0<L\le L_*$
with $L_*\ge1$, put
$$
 K=\left\lceil\max\{112L_*(2L_*+11),36L_*^4,12L_*^5\}\right\rceil.
$$
Then
$$
 P(a+x)\le P(a)+4.5|x|+K\phi(x/L). \tag{4}
$$
For $x\ge0$ compare the terms of degrees two through five, bounded
above by $7x^2+5x^3+1.5x^4+.1x^5$, with the exponential series.
For $x=-u$, $0\le u\le11$, those terms together are at most
$u^2(7+5u+1.5u^2-.1u^3)\le112u^2$, since $1.5u^2-.1u^3\le50$.
Use $\phi(-u/L)\ge u^2/[L(2L+u)]$. For $u>11$ the polynomial
$P(a-u)$ is negative.

Apply (4) with $x=S-a$. On either side of zero the error increases
with distance from zero, so the sum of the errors for $Y-a$ and
$Y'-a$ bounds it. If $b>3D$, then
$$
 3(b-3D)^2\le\mathbb E P(S)
 \le b(1-b+b^2)+.1+10.1D+2KF .
$$
Indeed $\mathbb E a^4=b(1-b+b^2)$ at $q=s$, the fifth term is
at most $.1$, and the change in $\mathbb E P(a)$ from changing
the blue probability is at most $1.1D$. Therefore a certificate
of exclusion is
$$
 b(4b-1-b^2)-.1-(10.1+18b)D-2KF>0. \tag{5}
$$

## Parameter certificate

Set $\eta=.00002$ and $\lambda=1.12$. Use the driver
[cyclic_diagonal.cpp](../../experiments/exchanges/ratio_hybrid/cyclic_diagonal.cpp)
with its default controls. The final row has 9,999 positive weights
including the initial one, out of 10,000 density rows. The table
below encloses the first 4,000 tangents in consecutive groups of 500.
All entries except the group index are in units of $.001$.
Use $s_-,s_+$ and similarly for the other interval endpoints.

| Group | $s_-$ | $s_+$ | $w_-$ | $w_+$ | $r_-$ | $r_+$ | $z_-$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 0 |344|353|366|368|358|378|375|
| 1 |352|360|367|370|341|359|355|
| 2 |359|368|369|374|324|342|336|
| 3 |367|376|373|379|308|325|319|
| 4 |375|384|378|385|293|309|302|
| 5 |383|391|384|393|278|294|286|
| 6 |390|399|392|402|264|279|271|
| 7 |398|407|401|412|251|265|256|

All later tangents have $.406\le s\le.5$, $.411\le w\le.695$,
$0<r\le.252$ and $z>0$. Thus $H(s,r)\le H(.406,.252)<1.094$.
Equation (2) is strictly negative there since
$\eta/W<.00005<.406(1.12-1.094)$. This contradicts $F\ge0$.

For the early groups use the next table. The $H_*$ column bounds
$H(s_-,r_+)$ from above. Use
$L_*\ge(w_++\eta)/(r_-z_-)$ and compute $K$ from $L_*$. Put
$$
 E=\eta/w_-,\quad f=E s_+\max(H_*-\lambda,0)+E^2 .
$$
For donor steps $F\le f$ by (1) and (2). For the initial step only,
first use $F\le f_0=f+s_+ E$, since $q\ge0$. Then (3) gives the
sharper
$$
 F\le f+E L_*(f_0+\sqrt{2 f_0}).
$$
Here $L_*(f_0+\sqrt{2 f_0})<.01918$. The bound $F_*$ below includes
this extra term in group 0. Take $D_*\ge L_*(F_*+\sqrt{2F_*})$.
For the last column substitute $F_*,D_*$ in (5), using
$b_-=s_-/(1-s_-)$ in the first term and $b_+=s_+/(1-s_+)$
in the negative term. The first term increases on $[.52,1]$.
Throughout, $b_->.52>3D_*$.

| Group | $H_*$ | $L_*$ | $K$ | $10^6 F_*$ | $D_*$ | Lower margin |
|---|---:|---:|---:|---:|---:|---:|
| 0 |1.372|2.75|5082|5.92|.00948|.082|
| 1 |1.331|3.06|5868|4.15|.00883|.149|
| 2 |1.297|3.44|6889|3.54|.00917|.181|
| 3 |1.259|3.86|10283|2.81|.00917|.220|
| 4 |1.223|4.36|18907|2.10|.00895|.253|
| 5 |1.189|4.95|35663|1.41|.00832|.300|
| 6 |1.158|5.62|67277|.78|.00703|.374|
| 7 |1.125|6.42|130875|.11|.00302|.601|

Each positive margin contradicts (5)'s necessary reverse inequality.
This covers every step, including the only one without a donor.

## Propagation to the diagonal

Apply the [pair implication](dense-contraction.md#the-graph-implication)
using the score power and density threshold from the
[local stability draft](explore-diagonal.md#local-statement).
Keep any upward rounding of $A,C$ in the integer chain. At the
initial positive weight there is no donor and the starting plane on
the columns is unchanged. For an increment, the weight difference
is unchanged, and both sides of the previous coefficient comparison
gain $\lambda\eta$ times the row blue target. Thus the atom and
sampling argument is still valid. In a minimal violation the two
child estimates are at least as strong as the failure inequalities
assumed above, which is impossible. No plane outside the final
half-density row has to be changed.

Let $w_f=.69437240338313$ and $D_{\rm old}=1.22857336683692$.
The [old calculation](cyclic-diagonal.md#changing-the-off-diagonal-input)
bounds the sum of the three undivided coefficients by
$(1+w_f)D_{\rm old}$. The denser color has a balanced split of
cross density at least one half. At equal targets the resulting
draft rate for **all graphs** is
$$
 \boxed{\displaystyle
 \limsup_{k\to\infty}\frac{\log R(k,k)}k
 \le D_{\rm old}-\frac{(D_{\rm old}-\lambda)\eta}{1+w_f+\eta}
 <1.22857208683692.}
$$
The subtraction exceeds $.00000128$. The previous strict upper base
$3.41635219$ times $1-x+x^2/2$ at $x=.00000128$ is less than
$3.41634782$, giving that eventual upper base conditionally on the
earlier proofs.

## Checks and limits

jobs `diagamp1216a` and `diagamp1216b` replayed the
default driver with GCC and assertions enabled. They returned the
same old output coefficients $.75902835450063,.46954501233629$
and weight $w_f$. To reproduce the two interval checks, use the
[tangent instrumentation](diagonal-persistence.md#propagation-and-replay)
in the driver's included `chain(Control,...)` with condition
`n==10000 && end==S/2 && i==n`. Print the initial tangent once,
then the accepted tangents only. In zero-based order, the first
replay checked extrema on $[0,4000)$, $[4000,7000)$, $[7000,8500)$,
$[8500,9500)$ and the remainder. The second checked each early
group of 500. Only the initial $z$ was rounded down separately.
All other values here are directed integer inputs to the proof.

job `diagamp1216c` computed the second table from
the first with rational arithmetic. For $0<x<1$ use $y=(1-x)/(1+x)$
and the following upper bound for $-\log x$,
$$
 2\sum_{j=0}^{19}\frac{y^{2j+1}}{2j+1}
 +\frac{2y^{41}}{41(1-y^2)}.
$$
Round $H_*$ up to $.001$ and $L_*$ up to $.01$. For a square root
of $x$ use $(1+\lfloor\sqrt{\lceil 10^{20}x\rceil}\rfloor)/10^{10}$.
Round $F_*$ up to $10^{-8}$ before computing $D_*$, rounded up to
$10^{-5}$. The checks concern parameter ranges and arithmetic only.
The parent graph arguments and the new comparison need independent
review. The controls have not been optimized for this modification,
and the calculation does not attain $3.415$.
