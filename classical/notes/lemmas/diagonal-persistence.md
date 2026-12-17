# A tensor obstruction to equality in the dense Ramsey step

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Mathematical draft for review · [Local stability](explore-diagonal.md) · Fixed ratios

**Result.** The spectral configuration from the earlier draft cannot
persist even at one step. A positive semidefinite overlap with small
operator norm and nonvanishing second moment must have large higher
moments. The two local choices impose incompatible tail bounds.

Applied to the final half-density row of the [combined calculation](cross-density.md),
this gives a proposed saving of $10^{-11}$ in its row-side blue cost
**before division by the final weight plus one**. Conditional on the
earlier graph implications and certificates, the resulting rate is
$$
 \limsup_{k\to\infty} k^{-1}\log R(k,k)
 \le 1.22859262853349 .
$$
The improvement is small. The earlier ceiling was $1.22859262853849$,
and the rounded base $3.4164181$ is unchanged. All logarithms are natural.

## Proof flow

1. Keep the [weight increment](dense-contraction.md#the-graph-implication),
   including its atom estimate and the average blue density from the
   donor. Use either the initial unrestricted tangent or the endpoint
   tangent. Work at a maximizing subpair. If neither child works at
   any pivot, use the parent vectors with extra row multipliers to test
   the two child scores. This does not identify either child's optimizer
   with a restriction of the parent optimizer.
2. Keep the exponential remainder of both entropy inequalities. This
   tests the upper tails on blue and red pairs separately. Use the
   score's Hessian and column bounds to turn the tested overlap into
   a Gram matrix with small operator norm.
3. Use a weighted tensor moment bound on that matrix. At a fixed
   interior tangent, arbitrarily small slack would force a bounded
   two-valued law, impossible by the higher moments. For the final
   diagonal parameters the fourth moment suffices when combined with
   the sign of the fifth moment.
4. Keep all donor planes and the starting global plane unchanged.
   Save the same amount at the initial positive weight and every
   later increment of the last row. This avoids any need to compare
   the optimizing laws at successive pivots.

## Weighted tensor bound

Let $S$ be a real positive semidefinite kernel on a finite probability
space with law $\alpha$. All kernel norms and products use these
weights. Suppose along a sequence that $\|S\|_{\rm op}=o(1)$ and
$V=\mathbb E_{i,v} S_{iv}^2=O(1)$ with $i,v$ independent. For every
fixed integer $j\ge1$,
$$
 \mathbb E S^{2j}\ge (2j-1)!!\,V^j-o(1),
 \qquad \mathbb E S^{2j+1}\ge0. \tag{1}
$$
Here the expectations use entrywise powers.

Indeed write $S_{iv}=\langle u_i,u_v\rangle$,
$C_*=\mathbb E_i u_i u_i^*$. Its nonzero spectrum equals that of
the weighted kernel, so $\operatorname{tr} C_*^2=V$. Put
$M_d=\mathbb E_i u_i^{\otimes d}$. Then $\mathbb E S^d=\|M_d\|^2$.
For each pairing of $2j$ slots put a copy of $C_*$ across each pair,
and let $W$ be the sum of these tensors over the $P=(2j-1)!!$ pairings.
Then
$$
 \langle W,M_{2j}\rangle=P\mathbb E\langle u_i,C_*u_i\rangle^j
 \ge P V^j,\qquad \|W\|^2=P V^j+o(1).
$$
For the norm identity, superimposed pairings give one trace
$\operatorname{tr}C_*^d$ for each cycle of length $d$, with a shared
pair counted as a cycle of length two. Different pairings have at
least one cycle of length four or more. Its trace is at most
$V\|C_*\|_{\rm op}^{d-2}$. Now use $\|M_{2j}-W\|^2\ge0$.
No exact rank, isotropy or common row norm is required.

## The two tests with the entropy remainder retained

Use the [local statement and conventions](explore-diagonal.md#local-statement)
including its parameters $p,r,s\in(0,1)$, $w,z>0$, its two alternatives
on the tangent, and its hypothesis (1) that both scores are small at
every pivot with slack $\delta$. Write
$$
 b=s/(1-s),\qquad A=-\log p-w\log(1-s)+bz,\qquad
 C=D_p(r)-w\log s-rz .
$$
Larger costs imply the same hypothesis. Use $T,G$ and $m=m_v$ from
[the row comparison](explore-diagonal.md#row-information-from-the-two-choices).
In particular $G=T h^*$, both means of $T$ vanish,
$m_v=\mathbb E_\nu h_v\ge p-o(1)$ uniformly and
$\max_i\alpha_i\le e^{-cN}$. For a row $i$ and pivot $v$, put
$$
 Y_{iv}=G_{iv}/(m_v z),\qquad
 a_{iv}=\begin{cases}1&i\in P_v,\\-b&i\in U_v.\end{cases}
$$
Assign $-b$ also on the diagonal. Write $R,B$ for the events of a
red or blue row pair respectively, excluding equality. Define
$$
 t_R=(z/w)(Y+b),\quad t_B=(rz/w)(Y-1),\qquad
 \phi(t)=e^t-1-t .
$$

We use limits in law under $\alpha\otimes\alpha$ along subsequences,
including the color, $Y_{iv}$ and $Y_{vi}$. The event test in
[the Gram comparison](explore-diagonal.md#converting-the-overlap-into-a-gram-matrix)
gives bounded moments of $G$ of **every fixed order**. In detail a
one-sided quantile at mass $h_0$ is bounded in absolute tail size by
$O((1+\log(1/h_0))h_0^{-w/\tau})$. For each fixed moment $d$,
$dw/\tau<1/2$ eventually, so the $d$th power of this bound has
bounded integral. Thus polynomial moments pass to limits. The diagonal
contributes zero in the limit and $\mathbb E Y=0$.

We claim that in any such limit,
$$
 r\mathbb E\mathbf1_R\phi(t_R)+\mathbb E\mathbf1_B\phi(t_B)
 \le r(1-s)+s. \tag{2}
$$
Parameters can also converge to fixed interior values, in which case
use their limits in this formula.

For red, take the row vector restricted to $U_v$ and multiplied by
any $j$ bounded above and away from zero, then normalized. Keep the
usual column restriction to $V_v$. With
$L_j=\mathbb E_i\mathbf1_R j$ for this pivot, the first inequality of
[the row comparison](explore-diagonal.md#row-information-from-the-two-choices)
after undoing the conditional normalization gives
$$
 \mathbb E_i\mathbf1_R jzY\le
 L_j(-A+\delta-\log m_v-w\log L_j)
 +w\mathbb E_i\mathbf1_R j\log j+o(1).
$$
This is the same first-order expansion for any fixed bounds on $j$.
The error is uniform even on small sets since $x^{1/2}\log^2 x$
is bounded on $(0,1]$. Empty sets contribute zero. Add the shift
$bz$ and divide by $w$. Using $L(1+\log(a/L))\le a$ gives
$$
 \mathbb E_i\mathbf1_R(jt_R-j\log j+j)
 \le (1-s)e^{\delta/w}(p/m_v)^{1/w}+o(1).
$$
For blue the column multiplier $1-r+r h_v/m_v$ gives the same
formula with $B,t_B$ and right side
$s\exp((\delta+D_{m_v}(r)-D_p(r))/w)+o(1)$.
The extra density factors are at most $1+o(1)$ since $D_m(r)$
decreases with $m$.

Take $j=\exp(\max(-M,\min(M,t)))$ for the appropriate $t$,
average and pass to the limit for fixed $M$. Then let $M\to\infty$.
The integrand increases to $e^t$ by pointwise maximization, starting
at $1+t$ for $M=0$. This justifies the exponential estimate without
assuming exponential uniform integrability. Multiply the red estimate
by $r$ and add the blue one. Subtracting the constants and linear
terms contributes, beyond the right side of (2),
$$
 (\Pr(B)-s)\left(\frac{rz}{w(1-s)}-(1-r)\right).
$$
This is zero for the unrestricted tangent and nonpositive for the
endpoint tangent by the donor's **average** bound. This proves (2).

## The Gram matrix in the same normalization

With $A_i,b_y,m_i^b$ as in
[the Gram comparison](explore-diagonal.md#converting-the-overlap-into-a-gram-matrix),
write $e_v=\tau(m_v-m_v^b)$. That comparison gives
$\|e\|_{L^2(\alpha)}=o(1)$ and the exact identity
$$
 G_{iv}+e_v=\tau A_i\mathbb E_\nu b_y
                  (h_i-m_i^b)(h_v-m_v^b).
$$
Also $\|G\|_{\rm op}=o(1)$, independently of the slack. Indeed
[the small operator approximation](explore-diagonal.md#where-the-positive-spectrum-must-lie)
writes $G=T H^*+o_{\rm HS}(1)$ with $\|T\|_{\rm op}=O(1)$ and
$\|H\|_{\rm op}=O(1/\tau)$.

Keep the rows with $|e_i|\le1$, of mass $1-o(1)$, and zero both
indices outside this set. On the retained square put
$Q_{iv}=(G_{iv}+e_v)/(m_v z)$. This kernel has operator norm
$o(1)$ and $Q-Y=o(1)$ in probability. The displayed Gram identity
shows that $Q$ is a positive row scaling and a positive column
scaling of a Gram kernel. Conjugating by the diagonal with entries
$\sqrt{A_i m_i z}$, taking the inverse on the left, gives a symmetric
positive semidefinite kernel $S$ with
$$
 S_{iv}^2=Q_{iv}Q_{vi},\qquad
 \min(Q_{iv},Q_{vi})\le S_{iv}\le\max(Q_{iv},Q_{vi}).
$$
Use zero entries on the discarded indices. Since eigenvalues are
unchanged under similarity, $\|S\|_{\rm op}=o(1)$. The trimming
ensures all fixed moments remain bounded. Pass to a further joint
limit including $S$ and write $Y'=Y_{vi}$. Then $S$ lies between
$Y,Y'$ almost surely and obeys (1) without the error term.

In particular if $\delta\to0$, (2) forces $Y=Y'=S=a$ in the
limit. Its mean zero gives $\Pr(B)=s$ and $\mathbb E S^2=b>0$.
But $\mathbb E S^{2j}\le\max(1,b)^{2j}$ contradicts (1) for large
fixed $j$. This proves a uniform positive gain on any compact set of
interior parameters satisfying the tangent alternatives, by passing
to a convergent subsequence. In particular any fixed positive $z$
is allowed, including the optimizing tilt. The argument does not
require a quantitative lower bound on $c$ beyond negligible pivot
atoms, nor does it use a prescribed size of the spectral window.

## Explicit exclusion for the last row

Assume
$$
 .345<s\le .5,\qquad .36<w<.70,\qquad r,z>.113.
$$
We show (2) and (1) are incompatible at $\delta=10^{-11}$.
Here $.52<b\le1$. Write $d_0=Y-a$. On each color $t=d_0/L$,
where $L=w/z<7$ on red and $L=w/(rz)<55$ on blue.
Equation (2) implies
$$
 \mathbb E\mathbf1_R\phi(t_R)\le3\cdot10^{-10},\qquad
 \mathbb E\mathbf1_B\phi(t_B)\le3\cdot10^{-11}.
$$
For every real $x$, $\phi(x)\ge x^2/[2(1+|x|)]$. For negative
arguments integrate $1-e^{-u}\ge u/(1+u)$, and for positive
arguments use the series. Thus by Cauchy–Schwarz
$M=\mathbb E|t|$ satisfies $M^2\le 6.6\cdot10^{-10}(1+M)$,
so $M<2.6\cdot10^{-5}$ and $\mathbb E|d_0|<.0015$.
Consequently
$$
 |\Pr(B)-s|<.0015,\quad
 \mathbb E|S-a|<.003,\quad
 \mathbb E S^2\ge\mathbb E a^2-2\mathbb E|S-a|>b-.008 .
$$
Here $\mathbb E a^2=b$ at probability $s$, and the second estimate
uses the two orientations.

To charge large negative tails use the polynomial
$P(x)=x^4+.01x^5$. Its fifth moment term has nonnegative expectation
on $S$ by (1). For $|a|\le1$, $0<L\le L_0$, and $d$ real,
$$
 P(a+d)\le P(a)+4.1|d|+K\phi(d/L),\qquad
 (L_0,K)=(7,4\cdot10^7)\ \text{or}\ (55,7\cdot10^8). \tag{3}
$$
For $d\ge0$ the terms beyond linear are at most
$7d^2+5d^3+1.05d^4+.01d^5$. Compare each coefficient with the
corresponding term of $K\phi(d/L_0)$. For $-101\le d<0$ these
higher terms in absolute value sum to at most $22000d^2$, covered
by $K\ge44000 L_0(L_0+101)$. For $d<-101$ the left side is
nonpositive.

Apply (3) directly to $d=S-a$. Its error terms are bounded by the
corresponding ones for either $Y-a$ or $Y'-a$, since $S$ is between
$Y,Y'$ and $\phi$ increases away from zero on each half-line.
Hence the error terms from (3) summed over both orientations suffice.
In particular
$$
 \begin{aligned}
 3(b-.008)^2 &< \mathbb E P(S)\\
 &\le \mathbb E P(a)+8.2(.0015)
    +2(4\cdot10^7\cdot3\cdot10^{-10}
         +7\cdot10^8\cdot3\cdot10^{-11})\\
 &< b(1-b+b^2)+.1 .
 \end{aligned}
$$
The last line uses $\mathbb E a^4=b(1-b+b^2)$ at probability $s$,
with error at most $.0015$ and fifth term at most $.01$.
This is impossible since $3b^2-b(1-b+b^2)=b(4b-1-b^2)>.42$
for $.52<b\le1$ and the loss in the square is below $.048$.

## Propagation and replay

Use only the last density row of the
[6,800-row driver](../../experiments/exchanges/ratio_hybrid/cross_regimes.cpp).
Keep every earlier bound as an input, conditional on the existing
draft. In the [integer chain](../../experiments/dense_ratio/envelope.cpp)
the initial weight uses $s,r_0,w$ and
$z=w(1-s)(1-r_0)/r_0$. At an accepted increment use
$s=x$, weight $W$, tilt $r$ and **post-update** lower support $h$
as $z$. The directed checks give the two costs at least $A,C$
as defined above, and $rz\le W(1-s)(1-r)$. The sampling argument
for this donor gives average blue mass at least $s-o(1)$.

job `diagwelch1216b` replayed the driver with GCC
and assertions enabled, instrumenting only the last row's parameters.
The first submission split a multiline command and was replaced with
a single-line submission. For reproduction, in `chain(Control,...)`
when `n==6800 && i==n` emit the following before the loop and directly
before each accepted assignment respectively, with the existing integer
scale $10^{14}$.

```cpp
// Initial z rounded down for this diagnostic.
cout << s << " " << w << " " << r0 << " "
     << down(Z(down(Z(w)*(S-s)))*(S-r0),r0) << endl;
// After both comparisons have passed, before A=a; C=c; w=W.
cout << x << " " << W << " " << r << " " << h << endl;
```

The 6,800 emitted tuples had the following extrema in integer units.

| Parameter | Minimum | Maximum |
|---|---:|---:|
| $s$ | 34556430000000 | 49997728886764 |
| $w$ | 36971421075993 | 69424888583576 |
| $r$ | 11317584158551 | 37814410285362 |
| $z$ (initial value rounded down) | 11367107965391 | 39789231536656 |

At each weight decrease the stored coefficient of the row blue
target by $10^{-11}$. At the initial weight the weight-zero bound
has coefficient zero there and the new coefficient is still positive.
At every increment the same subtraction from both sides leaves
$T\ge T_0+\Delta H$ unchanged, since $H$ is an old donor. In a
minimal violation of the new score bound the two child upper bounds
are at most $\Phi e^{-A}$ and $\Phi e^{-C+10^{-11}}$ respectively,
allowing for the favorable induction slack. This is excluded by the
explicit argument. The previous proof of the atom bound and donor
sampling is unchanged. Use the score power and density gap of
[the stability draft](explore-diagonal.md#local-statement) throughout.
Only finitely many applications are needed, so all errors are uniform
up to $o(N)$ in the sense of the old induction.

The replay returned last weight $.69424888583576$ and the old
upward-rounded plane $(.76021478853545,.46837784000304)$.
In real arithmetic subtract $10^{-11}/(1+.69424888583576)$
from the second coefficient **after** that upper rounding. At equal
targets the half-density partition therefore improves the old sum by
more than $5\cdot10^{-12}$, proving the stated conditional rate. This subtraction
does not count pre-existing rounding slack. The diagnostic checks the
fixed inputs only. The graph proof and earlier certificates need
independent review. The argument has not reached a base below $3.415$.
