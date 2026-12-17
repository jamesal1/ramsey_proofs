# A logarithmic divisor with limiting denominator two

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


The [terminal information update](terminal-edge-ramsey.md) extends this result to $t/(k^{3/2}\sqrt{\log t})\to\infty$, including the products and multicolor conclusion.

16 December 2026 · Proof flow · [Density lemma](short-clique-density.md) · [Earlier denominator 2.69](asymmetric-divisor.md) · [Inventory](../../README.md)

**Mathematical draft for review.** All logs are natural. Put
$$
 Q(j,t)=\binom{t+j-2}{j-1},\quad
 X_j=\frac{t}{j^{3/2}\log t},\quad A_j=\log X_j,\qquad
 P_j=\frac{A_j-3\log A_j-C_0}{2}
$$
with a sufficiently large absolute constant $C_0$. As $k,X_k\to\infty$,
$$
 \boxed{\displaystyle R(k,t)\le
 \left\lceil Q(k,t)P_k^{-(k-2)}\right\rceil .} \tag{1}
$$
For $t\le k^3$ one may use exponent **$k-1$**.
The same holds for each fixed polynomial power above this cutoff.
At $t\sim k^\beta$, $\beta>1.5$, the divisor is
$$
 \frac{\beta-1.5}{2}\log k-2\log\log k+O_\beta(1).
$$
For example, at power $1.88$ its leading coefficient is $.19$.
At this power the [previous root](asymmetric-divisor.md#root-test-and-transfer)
lies between $2.64$ and $2.65$, by substitution at $z=19/44$.
Hence the ratio of the new and previous order envelopes is at most
$(2/2.64+o(1))^{k-1}$. This comparison is asymptotic.
The proof still uses the square-root estimate in deletion.

## A row with a varying error budget

Fix a row $j$ with $t\le j^3$, $X_j\to\infty$, $h=j/t$ and
$L=\log(t/j)$. Use any $P\to\infty$ at most $P_j$, and $q=Ph$.
Then $P\le3L/8$, since $A_j\le .75L$. Assume the hypothetical
avoiding graph of order $n$ has the following properties.

* Open neighborhood sizes are at most $qn$.
* The [density lemma](short-clique-density.md) applies with
  $M_s=M h^s$, $\log M\ge jL$, through the ranks required there.
  The independence number is less than $t$.
* $\log(M/n)\le j(\log P+C_1)$ for an absolute $C_1$.

We obtain a contradiction for $C_0$ sufficiently large in terms
of $C_1$ and the absolute constants in the earlier drafts.

After $v$ pivots, $0\le v\le t$, let $u_v=Pv/t$ and put
$$
 \eta_v=\tfrac1{10}e^{2(u_v-P)},\qquad
 \lambda_v=n\exp\left(-10j-q\sum_{w<v}(1+3\eta_w)\right).
$$
Use the [squared-mass potential](compensated-drift.md#paying-for-the-concentration-of-weights)
$F_v=p_A(\mu)+\lambda_v\sum_x\mu(x)^2$ for looped adjacency $A$,
where $p_A$ is its mean under two independent samples from $\mu$.
Maintain $F_v\le(1+\eta_v)q$. The uniform law starts below this
because $1/n+e^{-10j}=o(q\eta_0)$. The left Riemann sum gives
$3q\sum_{w<t}\eta_w\le .15j$. Thus $\lambda_v>1$ throughout by
$\log n\ge j(L-\log P-C_1)$, and
$$
 \sum_x\mu(x)^2\le e^{(12+u_v)j}/n.
$$
Trim weighted degrees above $(1+2\eta_v)q$ without advancing $v$,
using the same potential inequality. This leaves degree at most $2q$.

### Diffuse estimates at this pivot

In the [diffuse-law test](growing-divisor.md#a-diffuse-bound-that-grows-with-the-divisor)
each of the two tested laws is bounded by $e^{10j}\mu$. Each
therefore has squared mass at most $e^{(32+u_v)j}/n$.
In the [independent endpoint version](short-clique-density.md#probability-laws-and-information)
both deficits are bounded by
$$
 D_v=u_v+\log P+C_1+32 .
$$
The open cross density is at most
$$
 O\big(h(1+2D_v)e^{2D_v}\big)=O(q P^2 e^{2u_v}).
$$
The diagonal costs $o(q)$ by the same squared-mass bound and
Cauchy-Schwarz. Thus for a sufficiently
large fixed $C_2$, the diffuse condition (3) in the cited test
holds with $C_v=C_2P^2e^{2u_v}$. This bound is polynomial in $j$,
and uniformly in $v$,
$$
 C_v q/\eta_v=10C_2 P^3 e^{2P} j/t
 \le 10C_2 P^3 e^{2P}/(X_j\sqrt j\log t)=o(1).
$$
Here and below $P^3 e^{2P}/X_j\le e^{-C_0}/8$.

### Paying the drift when it occurs

Apply the [large observation estimate](growing-divisor.md#paying-only-for-large-observations)
and [exact survivor calculation](growing-divisor.md#selection-and-closure)
at this pivot with $C_v$. They are one-step estimates, uniform for
these polynomial bounds. The second moment is at most
$1+(1+2\eta_v)q+O(C_vq^2)\le1+(1+3\eta_v)q$, paid for by
$\lambda_v/\lambda_{v+1}$. Some surviving pivot therefore satisfies
$$
 \frac{F_{v+1}-F_v}{q}
 \le O(q^2 C_v\log j/\sqrt j)
 \le O\left(\frac{P^4e^{2u_v}}{tX_j}\right).
$$
The increment of the allowed relative slack is at least
$$
 \eta_{v+1}-\eta_v\ge (2P/t)\eta_v.
$$
The ratio of the drift bound to this increment is
$O(P^3e^{2P}/X_j)=O(e^{-C_0})$, less than one by choice of $C_0$.
This proves the invariant and forces $t$ independent pivots.
The dependence on $v$ saves two powers of $P$ compared with paying
the final drift at every step with relative slack $1/P$.

## Seed and induction

For $t\ge k^3$ the [half product](../../../off-diagonal/Discard/HalfBound.lean)
applies since $k^2(\log t)^5\log\log t=o(t)$. Each factor
$\log t-(1+5/i)\log(i\log t)$ for $1\le i\le k-2$ is at least
$.55\log t$ eventually. For $i<30$ the loss is $O(\log\log t)$,
otherwise at most $(7/6)((\log t)/3+\log\log t)$.
The unrounded ratio to $Q$ is at most
$(k-1)(.55\log t)^{-(k-2)}$. Since $P_k\le .5\log t$, this
suffices for (1), even with the extra power when $\log t=O(\log k)$.

For $t\le k^3$ start at $j_0=\lfloor t^{1/3}\rfloor$ with this
same product. Freeze $P=P_k$ through all rows $j_0\le j\le k$.
We have $P\le P_j$ by monotonicity. Test
$n=\lceil Q(j,t)P^{-(j-1)}\rceil$ at every later row.
The preceding unrounded order bounds each open neighborhood strictly,
giving degree fraction at most $P(j-1)/(t+j-2)\le q$. The
[binomial tangent](growing-divisor.md#a-diffuse-bound-that-grows-with-the-divisor)
with $M=(et/j)^j\exp(j^2/t+\sqrt j)$ works at all $s<j$.
Stirling gives $\log(M/n)\le j\log P+o(j)$ uniformly.
This proves the row assumptions and (1).

## Products, books and joins

In the [piecewise product](growing-divisor.md#keeping-all-the-earlier-divisors-including-for-books)
retain $V_{M_0},D_0,J$ and use the new $P_j$ in
$$
 Z_k=V_{M_0}\prod_{j=J+1}^k
   \frac{t}{\max\{D_0,t(j-1)P_j/(t+j-2)\}} .
$$
The clique, book and arbitrary join
bounds there hold with this $Z_k$ and the same multipliers.
Indeed the active denominator increases since
$d\log P_j/d\log j=O(1/A_j)$, and exceeds $D_0$ by $j=100M_0+2$
if reached. The frozen rows keep the same proof. Each active row
has $t<j^3$ eventually and uses $P=P_j$. All initial factors
$w_i\le M_0\log t=2.5D_0$ and all later denominators through
this row are bounded by $2.5jP$. The initial exponential correction
costs $O(j)$ in log order. Consequently even with the join multiplier
$\Theta$ the tested order has
$\log n\ge\log\Theta+j(L-\log P-O(1))$, using $\log t=o(j)$.
For a join multiply $M$ by $U=R(H,K_t)$ as in the cited proof.
Since $U/\Theta=O_c(t)$, this costs $o(j)$ in the comparison.
The deepest required rank leaves at least $j/(3(\log j)^8)$
dimensions, so every spine used has positive remaining length.
The book case has at most the same polynomial cost. Hence the row
argument applies with an absolute $C_1$ in all cases, for each fixed
sampling parameter $c$ and sufficiently large $t$.

## Several auxiliary colors

Under the hypotheses of the auxiliary decrement bound,
write $A=A_k$, $u_i=s_i-2$, $f=\sum u_i=o(kA/\log t)$ and use the
same $j_0$ as there. Then
$$
 R(k,s_1,\ldots,s_m,t)\le
 \left\lceil Q(k,t)t^f\binom f{u_1,\ldots,u_m}
 \left(\frac{2+o(1)}{A}\right)^{k-j_0}\right\rceil .
$$
Here the error need not be as small as in (1). To prove the claim
fix any small $\epsilon>0$, freeze $P=A/(2+\epsilon)$, and use
the auxiliary weight $(Kt)^f f!/\prod u_i!$ with
$K=\min(A^4,\exp\sqrt{k/(1+f)})$. This tends to infinity and
$f\log K=o(k)$. The elementary seed and link bounds there work
unchanged once $K\ge2$. Use weight $\sqrt K Pj$ on the auxiliary
union in the weighted deletion step.
Its initial contribution relative to $q$ and its total normalization
cost relative to $q$ are both $O(1/\sqrt K)$, and the log test
density stays $O(\log j)$.

Take fixed $\omega=\epsilon/100$ as relative potential slack with
decay exponent $(1+4\omega)q$ per pivot and trim at $(1+2\omega)q$.
The diffuse test now has deficits at most
$(1+4\omega)P+\log P+O(1)$. Use (2) of the density lemma with
$H$ fixed sufficiently large depending on $\epsilon$. Uniformly
over active rows $j>j_0$, $t\le j^4$, $T/j=O(f\log t/j_0)=o(A)$.
Thus the log density ratio is at most
$2(1+21/H)(1+4\omega)P+o(A)<(1-\omega)A$.
The potential coefficient stays above one since
$P\le .375\log(t/j)$, and $C=\exp((1-\omega)A)$ gives $Cq=o(1)$.
The other relative drift is $O(P^2e^{-\omega A})=o(1)$, proving
the induction. Absorb $K^f=\exp(o(k))$ into the divisor and let
$\epsilon$ decrease to zero along the sequence.

These are paper deductions conditional on the linked drafts. The
finite checks
test parts of the entropy argument and scalar margins only.
