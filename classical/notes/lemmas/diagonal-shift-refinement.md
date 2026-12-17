# Centering the tensor test at the target variance

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft for review · [Weight shift](diagonal-amplification.md) · [Half-density input](cyclic-diagonal.md)

**Result.** Conditional on the earlier graph implications and numerical
inputs, the proposed log rate for all graphs satisfies
$$
 \limsup_{k\to\infty}\frac{\log R(k,k)}k<1.22855230683692.
$$
This gives $R(k,k)\le 3.41628025^k$ eventually. The old shifted
calculation gave $3.41634782$. Both use the unshifted rate
$1.22857336683692$ as input. These improvements cannot be added.

## Proof flow

1. Keep the starting plane at slope $1.056$ and all the donor planes.
   In the final half-density row shift all positive weights by
   $\eta=.00032$, paying $\lambda\eta$ on the row blue target with
   $\lambda=1.117$. Test the marginal price on each tangent.
   The late steps close by the scalar bound alone.
2. For the early steps combine the two child entropy tests with the
   [weighted tensor inequality](diagonal-persistence.md#weighted-tensor-bound).
   Subtract the tangent to three times the squared variance at the
   proposed second moment $b$. This makes the probability correction
   favorable on donor steps.
3. Use the geometric mean identity for the two orientations of the
   overlap. A convex upper bound handles deviations away from zero
   and a product inequality handles the inward deviations. Each pair
   is charged the average of the two errors. The earlier calculation
   needed their sum. Bound the large deviations by explicit Taylor
   estimates and check the resulting eight ranges with rational margins.

## Inputs to the local comparison

Use the [shifted local comparison](diagonal-amplification.md#price-of-changing-the-weight),
including the maximizing subpair, atom condition and score power.
For the pre-shift weight $w$ and parameters $s,r,z$, put
$$
 W=w+\eta,\quad b=s/(1-s),\quad L=W/(rz),\quad
 H=-\log s+r(1-s)(-\log(1-s))/s.
$$
Suppose both child scores are too small for every pivot. Take the same
subsequential limit as in that comparison. Two independent row draws
have blue probability $q$. Put $a=1$ on blue, $a=-b$ on red. Write
$Y,Y'$ for the two orientations of the normalized overlap and $S$
for the limiting Gram entry. We use
$$
 \mathbb E Y=0,\quad S^2=YY',\quad
 \min(Y,Y')\le S\le\max(Y,Y'),\quad
 \mathbb E S^4\ge3(\mathbb E S^2)^2,\quad \mathbb E S^5\ge0.
$$
These are the [Gram and tensor conclusions](diagonal-persistence.md#the-gram-matrix-in-the-same-normalization)
at weight $W$. They use the maximizing parent vectors as trial
vectors in the children and allow the actual child optimizers to change.

For $d=Y-a$, $D=\mathbb E|d|$, $\phi(x)=e^x-1-x$ and
$F=\mathbb E\phi(d/L)$, the entropy bounds give
$$
 \begin{aligned}
 F&\le (\eta/W)s(H-\lambda)+(\eta/W)^2+
 (q-s)\left(\frac{rz}{W(1-s)}-(1-r)\right),\\
 D&\le L(F+\sqrt{2F}),\qquad |q-s|\le D/(1+b).
 \end{aligned} \tag{1}
$$
To check the signs, the old lower cost on red at weight $W$ exceeds
the actual lower cost by $\eta(-\log(1-s))$. On blue the difference
is $\eta(-\log s-\lambda)$, which is negative here. The red
exponential is weighted by $r$, the blue one by one. Subtracting the
linear terms uses $\mathbb E d=(s-q)/(1-s)$, giving the last term
in (1). The Taylor bound applies since both log factors are at most
one in absolute value and $\eta/W<.001$. The donor gives $q\ge s$
and $rz\le w(1-s)(1-r)$, hence this term is nonpositive. At the
initial weight there is no donor, and $rz=w(1-s)(1-r)$ gives the
term $(s-q)(1-r)\eta/W$.

## One polynomial for the moments and the variance

Assume $.52\le b\le.69$, $L\le L_*$ and $L_*\ge1$. Put
$$
 P(x)=x^4+.1x^5-6bx^2,\qquad
 C=\max\{12b-2.2,\ 12b^2-2b^3+.2b^4\},
$$
and take
$$
 K\ge\max\{30 L_*(2 L_*+12),
       8L_*^2+12L_*^3+9L_*^4+2.5L_*^5\}.
$$
Then
$$
 -3b^2\le\mathbb E P(S)\le \mathbb E P(a)+CD+KF. \tag{2}
$$
The lower bound follows from $3V^2-6bV\ge-3b^2$ at
$V=\mathbb E S^2$ and the two moment inequalities.

For the upper bound first prove for either $a$ and every real $x$
$$
 P(a+x)-P(a)\le C|x|+K\phi(x/L). \tag{3}
$$
Indeed $|P'(a)|\le C$. On blue this uses $12b-4.5\le12b-2.2$.
On red the derivative is $12b^2-4b^3+.5b^4$.
For $x\ge0$ the higher terms are bounded by
$4x^2+5x^3+1.5x^4+.1x^5$. For $t\ge0$, the series gives
$$
 \phi(t)\ge\max\{t^2/2,\ 5t^3/12,\ t^4/6,\ t^5/25\}.
$$
For each degree $j=3,4,5$ keep degrees $2$ through $2j-2$ and
pair terms equidistant from $j$ by AM–GM. The resulting coefficient is
$1/j!+2\sum_{i=2}^{j-1}1/\sqrt{i!(2j-i)!}$, sufficient in each case.
Apply these separate bounds at $t=x/L$ and add the costs.

For $x=-u$, $0\le u\le12$, the terms beyond linear are at most
$30u^2$. After factoring $u^2$ the blue upper bound is
$4-5u+1.5u^2-.1u^3$. Up to five drop the last term, and above five
use $1.5u^2-.1u^3\le50$. The red upper bound is
$4+2.4u+.75u^2-.1u^3$. Through eight the last two terms together
are at most $6.25$, and from eight on they are at most $-3.2$.
Thus $\phi(-u/L)\ge u^2/[L(2L+u)]$ suffices. For $u>12$ we have
$a-u<-11$, so $P(a-u)<P(a)$.

To pass from (3) to (2), suppose first that $S$ and $a$ have the
same sign and $|S|<|a|$. With $h=6b-a^2-.1a^3>0$,
$$
 P(S)-P(a)\le h(a^2-S^2)
 \le h|a|(|Y-a|+|Y'-a|).
$$
The first inequality follows from $S^2+.1S^3\le a^2+.1a^3$,
and the second from $S^2=YY'$ and the triangle inequality.
Here $2h|a|\le C$ by the two expressions defining $C$.
The same comparison holds at $S=0$.

In every other case $S$ lies between $a$ and $(Y+Y')/2$.
Indeed the orientations have the same sign and their arithmetic
mean has magnitude at least the geometric mean's. The right side of
(3) is convex with minimum zero at zero. Apply (3) to $x=S-a$
and then bound its error by the average of the errors at $Y-a,Y'-a$.
The two orientations have identical joint laws with the color, proving (2).

At $q=s$ we have
$\mathbb E P(a)\le b(1-b+b^2)+.1s-6b^2$.
The coefficient of $q-s$ in this expectation is
$$
 P(1)-P(-b)=1.1-b^4+.1b^5-6b(1-b^2)<0 .
$$
Indeed $6b(1-b^2)>2$ throughout the interval, by concavity and
the endpoints. Thus on donor steps the replacement $q\mapsto s$
gives an upper bound. At the initial step $b\le.55$,
$|P(1)-P(-b)|<1+b$ by $6b(1-b^2)\le4/\sqrt3$.
Use (1) to pay an extra $D$ there. In summary a sufficient exclusion is
$$
 b(4b-1-b^2)-.1s-(C+\mathbf1_{\rm initial})D-KF>0. \tag{4}
$$

## Rational certificate

Use the eight [intervals of 500 tangents](diagonal-amplification.md#parameter-certificate)
and the remaining 5,999 tangents from the default half-density row.
These are the same unshifted parameters $(s,w,r,z)$ in both
calculations. In particular the post-update support is used for $z$
at every donor step. For the late tangents $s\ge.406$, $w\ge.411$
and $H<1.094$, so
$\eta/W<.00078<.406(1.117-1.094)$. Equation (1) contradicts $F\ge0$.

On the eight early intervals, let subscripts $-,+$ denote the lower
and upper bounds in the linked table. In particular $b_-=s_-/(1-s_-)$
and $b_+=s_+/(1-s_+)$. Use $H_*$ equal to $H(s_-,r_+)$ rounded
up to $.001$, and $L_*$ equal to $(w_++\eta)/(r_-z_-)$ rounded up
to $.01$. The marginal price decreases in $s$ and increases in $r$.
Set
$$
 E=\eta/w_-,\qquad f=E s_+\max(H_*-\lambda,0)+E^2.
$$
For a donor take $F\le f$. For the initial step in group zero
start at $g_0=f+s_+ E$ using $q\ge0$. Twice apply
$$
 g_{j+1}=f+\frac{(1-r_-)E}{1+b_-}L_*
                (g_j+\sqrt{2g_j}).
$$
This uses (1) first to estimate $s-q$ and then to bound $F$.
Use $g_2$ for the whole of group zero since $g_2\ge f$. Round
the resulting upper bound on $F$ up to $10^{-8}$ to give $F_*$.
Round $L_*(F_*+\sqrt{2F_*})$ up to $10^{-5}$ for $D_*$.

| Group | $H_*$ | $L_*$ | $K$ | $10^6 F_*$ | $D_*$ | Lower margin in (4) |
|---|---:|---:|---:|---:|---:|---:|
| 0 |1.372|2.75|1444|94.47|.03807|.056|
| 1 |1.331|3.06|1879|67.94|.03588|.149|
| 2 |1.297|3.44|3048|58.20|.03732|.126|
| 3 |1.259|3.87|5005|46.55|.03753|.110|
| 4 |1.223|4.36|8338|35.18|.03673|.098|
| 5 |1.189|4.95|14485|24.16|.03453|.102|
| 6 |1.158|5.63|25579|14.03|.02991|.163|
| 7 |1.125|6.42|46060|3.24|.01637|.509|

Take $K$ rounded up to the next integer or unchanged if integral.
The margin uses $b_-$ in the leading term, $s_+$ in the subtraction
and $b_+$ in $C$, adding one to $C$ for group zero. Both the
leading term and $C$ increase on $[.52,.69]$ by differentiation.
Each lower margin is strictly positive.

**Diagnostic.** job `dshift17b` exited zero and computed
the table with Python fractions, using the [earlier rational upper
estimates](diagonal-amplification.md#checks-and-limits) for logs and
square roots. The smallest computed margin was greater than $.05607$.
The formulas above reproduce each entry using only the first range
table from the earlier note. Job `dshift17a` tested a smaller shift
and a different Taylor bound and is unnecessary. Both are short scalar
diagnostics. This proof relies on the prior interval extraction
(`diagamp1216a`, `diagamp1216b`) and its graph inputs. No new
claim about the correctness of the earlier programs follows from
the rational calculation.

## Propagating the shift

Use the [previous induction](diagonal-amplification.md#propagation-to-the-diagonal)
with these new constants. The weight-zero global plane on the
columns is unchanged. At the first positive weight the red cost
still covers that plane and the row blue coefficient stays positive.
At every subsequent increment the two weights change by the same
$\eta$, so the donor multiplier is unchanged. Each side of the
coefficient comparison gains exactly $\lambda\eta$ times the row
blue target. Thus the atom argument and the donor sampling apply
at the new weights. A minimal violation would bound both child
scores by the failure thresholds used for (1), including when
the integer costs had been rounded up. The uniform density margin
and sublinear allowances are those of the earlier score argument.
Only the last density row is changed.

In the [default calculation](cyclic-diagonal.md#changing-the-off-diagonal-input)
$D_0=.75902835450063+.46954501233629=1.22857336683692$
and $w_f=.69437240338313$. The old upward rounding bounds the
undivided cost at equal targets by $(1+w_f)D_0$ per unit of
target. Applying the denser-color balanced split to the new pair
bound gives
$$
 \limsup_{k\to\infty}\frac{\log R(k,k)}k
 \le D_0-\frac{(D_0-1.117)\cdot .00032}{1+w_f+.00032}
 < D_0-.00002106 .
$$
Using $e^{-x}\le1-x+x^2/2$ at $x=.00002106$ gives
$3.41635219e^{-x}<3.41628025$. This proves the claimed conditional
base with strict room for the sublinear term.

The proof is a draft. No optimization of the earlier donor rows is
assumed and no formal verification of the graph argument has been
performed. The tightest interval in this certificate includes the
initial weight, where the absence of a donor allows the blue mass
to fall below $s$. A next improvement could retain the signed
first moments on the two colors to reduce that correction.
