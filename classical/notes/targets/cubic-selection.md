# Selecting with predictions and codegrees

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Four priorities · [Cubic estimate](triangle-endpoint.md) · [Weighted clock](../lemmas/weighted-clock.md) · [Static example](../lemmas/cubic-state.md)

**Mathematical draft outside Lean.** The strongest result is
[equation (8)](#further-improvement-by-using-codegrees-on-the-low-branch),
which reaches every fixed power below $7/15$. We first establish
the common estimates with a simpler rule using only one predictor.

Use $L=\log t$, $\ell=\log L$,
$m=k-2$, $b_0=L$, $b_{j+1}=b_j+L-\log b_j$, $v_j=\log(j+1)/L$
and $c(v)=(v+(1-v)\log(1-v))/2$. With the weighted clock and the
previous signed hierarchy as inputs, for all sufficiently large $t$
and all $0\le m\le t^{.47}/L$ the proposed bound is
$$
 \boxed{\log R(m+2,t)\le b_m+Lc(v_m)
       +O\left(v_m\ell+L^{38/3}m^{67/6}/t^{31/6}\right).}     \tag{1}
$$
In particular the polynomial comparison reaches $m\sim t^{6/13}$
and every fixed power below $31/67$. It holds through
$m=O(t^{31/67}L^{-70/67})$. The multiplier
$t^{c(v_m)}L^{O(1)}$ holds through
$m=O(t^{31/67}\ell^{6/67}L^{-76/67})$.
For larger rows in the previous range keep the cubic estimate.

## Proof flow

Use the [one-switch experiment](../lemmas/one-rate-switch.md)
with vertex masses from the [weighted clock](../lemmas/weighted-clock.md).
At all switched graphs use ordinary centered selections. At a clean
top state write $e$ for the current test error and put
$$
 \eta(u)=L\sqrt{e/u}.
$$
Make an ordinary centered selection if $X_3-1\le\eta(u)$.
Otherwise compensate on the survivors using the prediction below.
Here $X_3$ is the normalized open triangle count.

On the ordinary branch the triangle bill already has the improved
cutoff. On the compensated branch the information bound pays the
edge bill directly, and **all** compensated higher-rank errors can
be charged to the positive triangle term $D_3^+$, since that term
is now large. The cubic estimate still pays the ordinary rank-three
variance. This is why the gain changes the top potential coefficient
while keeping the rank weights.

## Weighted conventions and inherited tests

Use $t^{.44}\le H\le t^{.47}$, $A=t/H^2$, the same input order
and clique caps as in the [shared clock](../lemmas/shared-clock.md#the-local-goal).
Let the current masses be $b_x\in[1/2,2]$ on the surviving support,
$N=\sum b_x$, $\mu(x)=b_x/N$. Integrate vertices with law $\mu$.
Count ordered cliques with product masses, so $X_j$ is their count
$C_j$ divided by $q^{\binom j2}N^j$. Write $T(x,z)$ for open
adjacency divided by $q$, $w(x,z)=\langle T_x,T_z\rangle$,
$d_x=\int T_x$, and $\langle U\rangle=\iint T(x,z)U(x,z)$.
At a clean graph all closed neighborhood masses are at most $qN$.

We use weighted tests (6)–(8) of the shared clock in the sense
of the weighted clock note. All restrictions and links keep the
current masses. The two-sided estimate gives $1-d_x\le C e$ except
on mass $O(t^{-5})$. For precision the equal-size sampling argument
in the [prediction draft](../lemmas/predicted-triangles.md#a-static-triangle-estimate)
may use independent inclusion in each test set with probabilities
proportional to the desired fractional restriction. In the open
edge sum distinct indicators multiply independently. The mass
concentrates to error $Nt^{-20}$ with exponentially small tail.
This transfers the upper and lower internal tests to fractional
restrictions of mass at least $2Nt^{-6}$, including the union of
two disjoint ones. Thus one may take a low-center set of mass
$Nt^{-5}+O(1)$ and a constant fraction of its complement in the
prescribed set of mass at least $Nt^{-2}$. The lost relative mass
is $O(t^{-3})$. This also yields $|w-1|\le Ce$ outside pair mass
$O(t^{-5})$. The sharper upper tail $w>2$ has pair mass at most
$O(t^{-40})$ from the weighted upper test on neighborhoods.

All steps of the [cubic estimate](triangle-endpoint.md#static-estimate)
now use $\mu$ as both row and column law. In particular a channel
of cost at most $u/100$ gives good posterior atoms at most
$2e^{.02u}/N\le e^{-.6u}$. The channel in that proof predicts
the clipped posterior $B_z$ on receiving label $z$ from row $x$.
Set $P^0_x=\mathbb E[B_z\mid x]$, and let $\mathcal P$ center a
function in the pivot variable. Its centered residual satisfies
$$
 \left\langle
  \big(\langle \mathcal P(T_x-P^0_x),
                   \mathcal P(T_{x'}-P^0_{x'})\rangle\big)_+
 \right\rangle\ll\eta(u).                                  \tag{2}
$$
Indeed this is the centered estimate *before* restoring row means
in (4) of the cubic proof. Average the private labels independently
and use Jensen. In particular no $e(1-X_2)$ term is needed here.

Choose an absolute $C$ large enough, and replace $P^0_x$ by the
constant one if its mean is below $1-Ce$. Call the result $P_x$.
The replaced mass is $O(t^{-5}/e)=O(t^{-4})$ because
$1-\int P^0_x$ is the conditional expectation of $1-d$ through
posterior resampling plus clipping loss of average $O(t^{-19})$.
The positive part of $1-d-Ce/2$ has average $O(t^{-5})$.
A bounded change to a predictor affects the inner product by
$O(1)$, since each centered residual has bounded first absolute
moment. Thus (2) holds also for $P$. Set
$U_x=\mathcal P P_x$, $r_x=\mathcal P(T_x-P_x)$, and
$K(x,x')=\langle r_x,r_{x'}\rangle$. We have
$$
 |U_x|\le2,\quad U_x\le (C+1)e,\quad
 \int|U_x|\ll e,\qquad |K(x,x')|\ll 1+w(x,x').
$$

## Compensating on the survivors

Let $J_x(i)$ be the indicator that pivot $i$ belongs to the
closed neighborhood of $x$, and $a_x=\int J_x\le q$. The proposed
surviving mass is $b_x g_x(i)$ where
$$
 g_x=(1-J_x)(1+qU_x+c_x),\qquad
 c_x=\frac{a_x-q+q\int J_x U_x}{1-a_x}.
$$
Then $\mathbb E g_x=1-q$, $|c_x|\ll q$, and on ordinary vertices
with $a_x\ge q(1-Ce)$ we have $|c_x|\ll qe+q^2$.
Virtually set $g_x=1-q$ on the lower-degree exceptions and
actually discard them. Their total relative mass is $O(t^{-5})$.
Use the lower stochastic rounding and upper cutoff of the weighted
clock note. Before upper cleanup the lower rounding preserves
every expected product on distinct vertices, by conditional
independence, and Jensen applies to powers of the total mass.

On ordinary vertices
$$
 g_x-(1-q)=-q r_x+E_x,\qquad
 |E_x(i)|\ll q^2+qJ_x(i)+\mathbf1_{i=x}+1/N .
$$
Indeed $c_x-(a_x-q)=O(q^2)$, and passing from the closed
to open pivot changes the centered indicator by at most
$\mathbf1_{i=x}+2/N$. Therefore for distinct ordinary vertices
$$
 \mathbb E[g_x g_z]\le (1-q)^2+
       q^2 K(x,z)_++O(q^3(1+w(x,z))+1/N).                   \tag{3}
$$
For the error terms use $q|r_z|\ll q+J_z$ and
$\mathbb E J_xJ_z\le q^2 w(x,z)+4/N$.
The same upper bound holds if one vertex is a virtual exception.

### Rank drift on the compensated branch

For any ordered $j$-clique the expected product of the $g$ factors
is at most
$$
 (1-q)^j+q^2\sum_{x<z} K(x,z)_+
 +2^{O(j)}\left[q^3\left(1+\sum_{x<z}w(x,z)\right)+1/N\right].    \tag{4}
$$
To verify this, expand about $1-q$. The linear terms average to
zero and the pairs satisfy (3). Omit virtual constants from
the higher differences. Write each remaining difference as
$-J_x+O(q)$. The pure terms of degree at least three in the
indicators have nonpositive sum by the order-two Bonferroni
bound with indicator factors divided by $1-q$. More explicitly,
for $h$ indicators equal to one and $z=1/(1-q)$,
$(1-z)^h\le 1-hz+\binom h2 z^2$ for $h\ge3$ and $1\le z\le 3/2$,
since the right side is increasing from a value at least one
and $|1-z|\le1$. For $h<3$ there is equality. Mixed terms with
two indicators use their joint bound times $O(q)$, those with
one use its mean at most $q$ times $O(q^2)$, and the rest have
at least three small factors. This proves (4).

Use $D_j=y^j(X_j-1)$, $y=N/n_r$, the weights $w_j$ of the shared
clock, and $S=1+P_0$ where $P_0=\sum_{j\ge3}w_jD_j^+$ denotes
the top positive sum. Here $y\le4$. The normalized completion
count on an edge has the form $Z_j=w^{j-2}X_{j-2}(W_{xz})$
with $W_{xz}$ its common neighborhood. From (10) of the shared
clock and $w\le2$ on ordinary pairs,
$$
 y^j Z_j\le 2^{O(j^2)}y^j+y^2t^{-10}.
$$
For $j=3$ this follows directly from $Z_3=w$. On the exceptional
pairs the absolute bound $y^j Z_j\le t^{o(1)}$ follows by
successive exposures with (6). Their ordinary product-law
mass is $O(t^{-40})$ and $T, w\le t$. Thus integrating the
$K_+$ term against normalized cliques and summing with the
weights costs, after dividing by $q^2$,
$$
 \ll \exp(O(d^2))w_3 y^3\eta(u)+o(1)
 \le \exp(O(d^2)) S .
$$
The inequality uses the compensated branch condition and
$y\le4$. The errors in (4) cost $o(1)$ since $q w_3\le t^{-.02}$.
By Jensen the expected order power relative to the current
order is at least $(1-q-O(t^{-5}))^j$ after forced deletion and
upper clipping. The upper deletion has relative mass at most
$t^{-100}$, even on a move causing the weight alarm. It is
included in this bound. Multiplication by the new reference
factor $e^{jq}$ leaves a baseline error $O(j^2q^2)|D_j|$ and
a negligible absolute term. Hence by (12) of the shared clock
$$
 \sum_{j\ge3}w_j(\mathbb E D'_j-D_j)
       \le q^2\exp(O(d^2)) S.                               \tag{5}
$$
Here $d$ denotes hierarchy depth. All clique counts decrease
on cleanup, so their upper bounds still hold.

### Credit and ordinary moves

Use the weighted edge credit
$$
 \mathcal C=\frac{qN^2-C_2-4N}{q n_r^2(1-32j q^2)}
$$
where $j$ here counts selections in the current run. Its
denominator discount stays above $1/2$ since $tq^2\le1/A$.
Removing a vertex of mass $b$ with closed neighborhood mass at
least $qN$ changes the numerator by at least
$q b^2-2b^2+4b\ge0$. For the signed count trim take a subset of
its open neighborhood of mass in $[qN-b,qN-b+2]$. In the
[trim argument](../lemmas/shared-clock.md#drift-with-the-same-weights-at-every-time)
the prefactor becomes $b/n_r$. The error from the different
reference factor is $O(1/(qN))$ before weights and powers of $y$,
negligible by (6). Consequently (11) still pays the trim via
the decrease $b/n_r$ of $y$.

For ordinary selections delete the closed neighborhood and use
independent flags on the survivors with probabilities
$(q-a_x)/(1-a_x)$, with the same forced vertices. For two
ordinary distinct vertices the expected product of survival
indicators is at most
$$
 1-2q+q^2 w(x,z)+4/N+
       2q[(q-a_x)+(q-a_z)] .
$$
Indeed the two flag probabilities together with hits on the
other vertex contribute at most $2q$ times the sum of flag
deficits, by conditioning on the pivot and bounding one
deletion probability by its marginal mean. More explicitly
the flag at $x$ paired with any deletion at $z$ contributes
at most $q(q-a_x)/(1-a_x)$, and vice versa. For a virtual
exception add $q^2$ for each exceptional endpoint. Actual
discard only lowers the clique count. These are precisely
the ordinary pair estimates used in (16), up to the factor two
in the negligible atom error. The fractional pair inequality
applies with product masses by summing the Bonferroni bound
over the ordered cliques.

Write $p=X_2$. On integrating over oriented edges, the extra
ordinary correction is at most $4q^2(1-p)+O(q^2t^{-5}+1/N)$.
For the compensated move the pair correction to $(1-q)^2$
instead costs $O(q^2\eta(u)+q^3)$ by (2) and (3). Jensen
for squared order as above gives, in units $q n_r^2$ before
the time discount but after the reference update, a credit
at least
$$
 e^{2q} y^2\left((1-q)^2(1-p)-5q^2(1-p)
                 -O(q^2 B+q^3)\right),
$$
where $B=(X_3-1)_+$ on ordinary moves and $B=\eta(u)$ on
compensated moves. Indeed $X_3-p\le (X_3-1)_++(1-p)$.
The absolute vertex correction $O(1/(qN))$ and forced mass
$O(t^{-5})$ are negligible here. Thus at a positive credit
selection the discount absorbs the terms proportional to $1-p$,
leaving cost $O(q^2 y^2(B+q))$. At the top in both cases
$$
 y^2B\le (D_3^+)^{2/3}\eta(u)^{1/3}.                        \tag{6}
$$

## Scale and stopping argument

The deterministic transfers (9)–(15) of the shared clock use
product masses throughout. In (10) use the weighted test inside
the specified subset, where the ratio of the inherited cap to
the ideal link size is unchanged. In (13) integrate links with
$y\,d\mu$, keeping factor $y d_x$. This gives exactly the same
identity by counting a weighted ordered clique at its first vertex.
The two-link integration gives the weighted edge measure, and
$V=\langle(w-1)^2\rangle$ still satisfies (15) by the same
four-clique identity. All transfers use the same risk test under
deterministic restrictions and the same rate conversion. Thus
(12) is available before proving the running level. At a clean
ordinary selection the weighted version of the
[cubic variance bound](triangle-endpoint.md#drift-and-stopping-checks)
and the pair estimates above give exactly the earlier signed
drift, including the payment of the $D_3^-$ term by (12).
This applies also on the ordinary branch at the top. On the
compensated branch use (5) directly.

Set
$$
 \begin{aligned}
 \eta_*&=L^{3/2}/\sqrt{AH},\qquad E_*=L^3/A^3+\eta_*,\\
 T_c&=\min(t^{.48},A^3/E_*),\qquad
 T_p=\min(t^{.51},A^3/\eta_*),\\
 M(u)&=\min(T_c,u/F),\quad W_i(u)=2^{-b_i^*}M(u),
 \qquad F=(d+30)L .
 \end{aligned}
$$
Use $b_i^*=B_0(5/4)^i$ and stop at $b_d^*\ge 8\log_2 A$ as
in the cubic proof. We have $T_p\ge T_c$, $qT_p\le t^{-.02}$
and $W_d\le A^{-2}$. Only the top run changes the multiplier of
the signed debt $1+y+P_i-Q_i$. Use
$$
 g_i(u)=K_1 T^{-1/3}W_{i+1}(H)^{-2/3}(u/H)^{1/12},
 \qquad T=\begin{cases}T_p&i=0,\\T_c&i\ge1.\end{cases}
$$
The bound on $g_i W_i$ persists since the multiplier only
decreases. The [one-switch proof](../lemmas/one-rate-switch.md#drift-and-stopping)
still supplies a release of at least $qg_i(1+P_i)/(24u)$.
All signed rank costs are multiplied by the same $g_i(u-q)$,
so their ratios to the release satisfy the earlier bounds even
at the top. The additional cost in (5) uses
$\exp(O(d^2))/A=o(1)$.

At the top $\eta(u)\ll \eta_*(H/u)^{3/4}$ since
$e\ll L/A+L^{3/2}/\sqrt u$ and $A^2 L=o(H)$.
Hence (6) costs a fraction at most
$$
 \frac{C}{K_1}(u/H)^{1-1/4-1/12}(M(H)/M(u))^{2/3}
 \le C/K_1
$$
of the release, using $T_p\eta_*\le A^3$. The extra $q^3$
cost is negligible since $g_0\ge K_1 T_p^{-1}(u/H)^{1/12}$
and $qT_p=o(1)$. Choose $K_1$ and then $B_0$ sufficiently large.

Keep the top floor $H^{-1/2}L^{-4}$ and reserve
$f=\tfrac12\log H+300\ell+10$, using the terminal sampling
in the weighted clock note. The extra constant pays for the
loss of a constant factor in order. At the switch $hM(u)\le3$
as before. The switched floor and stopping rule are unchanged.
At a weight alarm the pre-cleanup mass factors are bounded
by $1+O(q)$ relative to their inputs, even after lower rounding,
so the same crude exit bound applies. The initial positive sum
is $O(M(H)f/H)=O(1)$. Thus the top stopping estimate, exactly
as in the [prediction proof](../lemmas/predicted-triangles.md#the-leading-reserve-and-the-last-state),
gives, writing $D$ for the input divisor,
$$
 H-D\le\tfrac12\log H+
 O\left(\ell+X_p^{1/3}\max(X_c,F)^{2/3}\right),\qquad
 X_p=H/T_p,\quad X_c=H/T_c.                               \tag{7}
$$

## Rows and the new power

Write $B=H^{15/2}L^{3/2}/t^{7/2}$, $C=H^{13}L^3/t^6$.
Then $X_p=\max(Ht^{-.51},B)$ and $X_c=\max(Ht^{-.48},B+C)$.
For $H\le t^{.461}$ both quantities are polynomially small.
For $H\ge t^{.461}$ the caps may be omitted, since
$H^{13/2}\ge t^{2.9965}$ and $H^{12}\ge t^{5.532}$.
Here $B\le C$ by $H^{11/2}\ge t^{2.5355}$.
Through $H=t^{.464}$ we have $B\le t^{-.02}L^{3/2}$, so
$B^{1/3}F^{2/3}=o(1)$. Thereafter $C$ dominates $F$. Consequently
the mixed term in (7) is at most
$$
 O(1+B^{1/3}C^{2/3})
    =O(1+ H^{67/6}L^{5/2}/t^{31/6}).
$$
Use heights $H_j=b_j+Lc(v_j)+C_1 v_j\ell+C_2 U_j$,
$U_j=L^{38/3}j^{67/6}/t^{31/6}$. Start with the
[small-row bound](../lemmas/small-row-profile.md) through
$\lfloor t^{.441}\rfloor$. On subsequent rows through $t^{.47}/L$,
$U_j/j=o(1)$ by $.47\cdot61<31$, so increments are $o(1)$.
Here $H_j\asymp jL$ and $H_j\le t^{.47}$ eventually. For the
last inequality use $b_i\ge(i+1)L/2$ on this range by the trivial
upper bound on $b_i$ in its recurrence, then sum $\log b_i$
on the last half of the indices to save a fixed fraction of $jL$.
The mixed term is $O(1+L U_j)$. Since $j\Delta U_j\ge(67/6)U_j$,
the [row difference](../lemmas/small-row-profile.md#the-local-price)
strictly pays (7) for sufficiently large constants $C_1,C_2$.
Increasing allowances keep the original input clique caps. This
proves (1) subject to the indicated drafts.

The same rule at all levels would still require the cubic
variance payment at ordinary steps, hence the restriction on
$W_1$. A larger increase would require a stronger rank-three
drift estimate even when $X_3-1$ is small. At $m\sim t^{31/67}$
the remaining additive error in (1) is $O(L^{38/3})$.

## Further improvement by using codegrees on the low branch

The following argument supersedes (1). On the lower-triangle branch
a second adjustment of the survivor weights pays for the part of
the edge codegree variance visible to the predictor. Apply the
two adjustments at **every** level. With the same assumptions as
(1), and the same range $0\le m\le t^{.47}/L$, this gives
$$
 \boxed{\log R(m+2,t)\le b_m+Lc(v_m)
             +O\left(v_m\ell+L^{18}m^{15}/t^7\right).}       \tag{8}
$$
In particular this includes $m\sim t^{31/67}$ and reaches all
fixed powers below $7/15$. Polynomial accuracy holds through
$m=O(t^{7/15}L^{-17/15})$ and the profile with a polylogarithmic
factor through $m=O(t^{7/15}\ell^{1/15}L^{-18/15})$.
The argument uses (2)–(6) above and replaces the choice of scales
and the row calculation.

### Comparing the two codegree variances

Let $J=\iint (w-1)^2$ in product measure, $V=\langle(w-1)^2\rangle$
in the edge measure, and $\delta=1-X_2$. We claim
$$
 V\ll J+\delta+e^4+\eta(u)+ (1-X_3)_+.                      \tag{9}
$$
We prove this at every clean state using the posterior predictor
of (2), whether or not it will actually be used to update weights.

Write $G(x,z)=\langle U_x,U_z\rangle$ for its centered prediction
product, $K(x,z)=\langle r_x,r_z\rangle$ as before, and
$B(x,z)=\langle r_x,U_z\rangle+\langle U_x,r_z\rangle$. Then
$$
 w-1=K+B+G+d_xd_z-1,\qquad \langle |B|\rangle\ll\eta(u)+\delta .
$$
Indeed, use the [partner-label report](triangle-endpoint.md#reporting-a-partner-label)
on both signs. Before centering it bounds the absolute mixed
product integrated in edge measure by $O(\sqrt{eL/u}+t^{-19})$.
Jensen gives the same estimate after averaging the labels. The
change on fallback rows costs $O(t^{-4})$ by marginal domination
and bounded first moments. Centering costs at most twice the
integrated absolute residual row mean on each side. The means
of both the raw and predicted rows lie in $[0,1]$ with average
deficits at most $\delta+O(t^{-19})$, even after fallback.

The predictable product bound in (5) of the
[cubic proof](triangle-endpoint.md#the-predictable-product) implies
$\langle G\rangle\le O(e^3+\delta+t^{-4})$.
Indeed the uncentered product integrates to at most
$X_2(1-e^2)+e^2+O(e^3+e\delta+t^{-5})$ before fallback.
The subtracted product of the means has integral at least
$X_2-2\delta-O(t^{-19})$ after fallback.
Since $\langle d_xd_z\rangle\le1$, (2) therefore gives
$$
 \langle |K|\rangle
 =2\langle K_+\rangle-\langle K\rangle
 \ll\eta(u)+e^3+\delta+(1-X_3)_+ .                          \tag{10}
$$

For the square of $G$, first use product measure. Before clipping
and fallback the predictor is $Q T$ with $Q$ the law of resampling
a row from its label. Its centered Gram matrix is
$Q(w-d\otimes d)Q^*$, with integral operators in $\mu$.
By Jensen on both variables its integrated square is at most
$\iint(w-d\otimes d)^2\ll J+\delta$.
Clipping costs $O(t^{-38})$ in integrated squared row norm. The
raw predicted rows have integrated squared norm at most five,
so the change in the Gram matrix has integrated square
$O(t^{-38})$ by Cauchy-Schwarz and independence in product measure.
Fallback costs $O(t^{-4})$ after clipping. Thus
$\iint G^2\ll J+\delta+t^{-4}$.

To pass to edges use $D_x(i)=1+e-P_x(i)$ and $a_x=\int D_x\ll e$
in this paragraph. Then $\langle D_x,D_z\rangle=G(x,z)+a_xa_z$.
For fixed columns $i,j$ the nonnegative function
$f(x)=D_x(i)D_x(j)$ is bounded by four. The weighted upper
test gives $\iint T(x,z)f(x)f(z)\ll(\int f)^2+t^{-9}$.
Use the trivial bound $T\le t$ if $\int f<t^{-5}$ and otherwise
the law proportional to $f$ with atom at most $8t^5/N$.
Integrating in $i,j$ shows
$$
 \langle G^2\rangle\ll e^4+\iint G^2+t^{-9}
                     \ll e^4+J+\delta+t^{-4}.               \tag{11}
$$
On ordinary pairs $|w-1|\le Ce$. Multiply the decomposition
of $w-1$ by itself, using $|(w-1)G|\le (w-1)^2/2+G^2/2$
and $Ce$ against the other three terms. The exceptional part of
$V$ is $O(t^{-2})$. By (10), (11) and $\langle1-d_xd_z\rangle
\le2\delta$ this proves (9).

### The low-triangle adjustment

Take $X_3-1\le\eta(u)$. Put $B_x(i)=w(x,i)-1$ on
$|w(x,i)-1|\le C e$ and zero otherwise, using the absolute
constant from the two-sided test. For a sufficiently small
fixed $c>0$ put $P_x=1+c B_x$ so $1-e\le P_x\le1+e$.
Use $U_x=c\,\mathcal P B_x$ and the same compensated survivor
formula as before, including the forced vertices and rounding.
In this section $K_c(x,z)=\langle r_x,r_z\rangle$ uses
$r_x=T_x-d_x-U_x$ for this **new** predictor. Its key property is
$$
 \langle K_c\rangle
 \le X_3-1-cJ+O(\delta+t^{-3}).                              \tag{12}
$$
Indeed the mixed product satisfies the exact identity
$$
 \iint T(x,z)\langle T_x-d_x,U_z\rangle\,dx\,dz
   =\iint w(z,i)U_z(i)\,dz\,di .
$$
Here $dx,dz,di$ denote integration against the current law.
Without truncation the last integral equals
$c[J-\|Td-1\|_2^2]$. Since $Td-1=T(d-1)+(d-1)$ and $T$ is
a contraction by the degree cap, the subtracted norm square
is at most $4\delta$. The truncation changes the integral by
$O(t^{-3})$ using exceptional mass $O(t^{-5})$, $w\le t$ and
$\int w(z,i)\,di\le1$. The quadratic contribution has absolute
value at most $\int\|U_x\|_2^2\le c^2 J$ by marginal domination.
Finally $\langle w-d_xd_z\rangle\le X_3-1+3\delta$. These
bounds give (12) for $c\le1$.

We also have
$$
 \langle K_c^2\rangle\ll V+J+\delta+t^{-3}.                 \tag{13}
$$
Indeed the square of the mixed term involving $T_x$ is bounded
by $\int T_x(i)U_z(i)^2\,di$ by Cauchy-Schwarz. Its edge integral
is at most $\iint w(z,i)U_z(i)^2\,dz\,di\ll J+t^{-3}$
by the upper tail on $w$ and the boundedness of $U$. The
remaining mixed term is identical and the quadratic product
costs $O(J)$ using bounded row norms. Use the defining estimates
for $V$ and $\delta$ on $w-d_xd_z$.

### Using the signed pair correction

For the low branch (3) and (4) hold with $K_c$ in place of $K_+$
on ordinary pairs, by the very same expansion without the last
positive-part relaxation. For a virtual forced endpoint replace
$K_c$ by zero. The change integrated against edges is
$O(t^{-4})$ since $|K_c|\ll1+w\le1+t$ and forced mass is
$O(t^{-5})$. In the rank integrals ordinary pairs have $w\le2$
and bounded $K_c$, and exceptional pairs are negligible by the
same absolute counts used in (4). Hence by (12) the edge cost
is at most
$$
 C' q^2 y^2[(X_3-1)_++q]-c' q^2y^2 J                         \tag{14}
$$
with $c'>0$. Enlarge the constant 32 in the time discount by
an absolute factor if needed to absorb the $O(\delta)$ term.
The discount remains above $1/2$ for large $t$. The negative
term in (14) is critical.

For rank $j\ge3$, with $i$ now the running hierarchy level,
consider $w_j y^j\langle Z_j K_c\rangle$. Its constant part
$w_jy^j\langle K_c\rangle$ is bounded above using (12), paying
$w_3D_3^+$ and $w_3 y^2\delta$ by $S=1+P_i$ and (12) of the
shared clock. Throughout, passing to larger $j$ in the terms
$w_jy^j$ only decreases them up to factors $2^{O(i+j)}$
or better, by the weight ratios and $y\le4Y_i$. The part with
$Z_j-w^{j-2}$ for $j\ge4$ is bounded by (14) of the shared
clock on $w\le2$, since $|K_c|\ll1$ there. The remaining part
$w^{j-2}-1$ costs at most $2^{O(j)}(V+J+\delta+t^{-3})$
inside the brackets on ordinary pairs by (13), since
$|w^{j-2}-1|\le j2^j|w-1|$. On exceptional pairs one can
work directly with $y^j Z_j K_c$ and $y^j K_c$, using
$y^j Z_j\le t^{o(1)}$, $|K_c|\ll t$, $T\le t$ and exceptional
mass $O(t^{-40})$. For $j\ge4$ use (15) of the shared clock
for the $V$ cost. For $j=3$ the absolute constant is fixed.
Summing gives
$$
 \sum_{j\ge3} w_j(\mathbb E D'_j-D_j)
 \le q^2\left[\exp(O(d^2)) S+C' w_3 y^3(V+J)\right].          \tag{15}
$$
In the sum of the $J$ terms the coefficient remains absolute
since $\sum_{j\ge3} j^3 2^j w_j y^{j-3}\ll w_3$ by the
successive weight ratios. The terms from the expectation of
order powers and higher corrections in (4) are as in (5),
allowing $y\le4Y_i=t^{o(1)}$.

Let $V_0=\min(V,C''(e^4+\eta(u)))$ with $C''$ large. By (9),
$$
 w_3 y^3 (V-V_0)\ll w_3 y^3J+2^{O(i+1)} S,
$$
using (12) of the shared clock for both deficits. In the drift
of the signed debt, $g_i(u-q)$ multiplies all of (15), with
the additional common weight ratio at most one. Because
$g_i W_i\le\delta_i/(100Y_i)$ in the notation of the shared
clock, and in fact it is as small a multiple of $1/Y_i$ as
desired by increasing $B_0$, the entire $w_3 y^3 J$ cost
is paid by the negative term of (14). Here $w_3\le W_i$
and $y\le4Y_i$. Only the $V_0$ term remains. It satisfies
$V_0\le V$ for the rank-four transfer.

On the high branch $X_3-1>\eta(u)$ the original posterior
correction gives (5) at any level, with $S=1+P_i$.
Indeed $y^j$ times the pair completion on ordinary edges is
at most $2^{O(j^2)} y^j+y^2 t^{-10}$, and the extra powers
of $4Y_i$ are covered by $\exp(O(d^2))$. No variance payment
is needed there. Both branches retain the edge bound (6).

### Common scale and final row calculation

Take $E_*=L^4/A^4+\eta_*$ and use the single scale
$T_*=\min(t^{.48},A^3/E_*)$ in both $M(u)=\min(T_*,u/F)$
and $g_i$ for every level. Increase the depth to the first
$b_d^*\ge9\log_2 A$, ensuring $W_d\le A^{-2}$ since
$T_*\le A^7/L^4$. At every clean time
$$
 e^4+\eta(u)\ll E_*(H/u)^{3/4}
$$
by $u\ge L^9$, since $L^6/u^2\le L^{7/4}/u^{3/4}$,
and $A^2 L=o(H)$. Thus (6) is paid at every level by the
same release calculation as in (7). For the remaining variance,
interpolate $w_3 y^3V_0=w_3(y^4 V_0)^{2/3}(yV_0)^{1/3}$
using (15) of the shared clock and the new pointwise bound.
The resulting fraction of the release is at most
$2^{O(i+1)} 2^{-b_{i+1}^*/6}(u/H)^{3/4}$ up to a fixed factor,
since $E_*T_*\le A^3$. Without rank four the last weight itself
suffices. All other costs and exits are covered as in (7).
With $X=H/T_*$ this proves
$$
 H-D\le\tfrac12\log H+O(\ell+X+F^{2/3}X^{1/3}).
$$

Use $U_j=L^{18} j^{15}/t^7$ and heights
$H_j=b_j+Lc(v_j)+C_1 v_j\ell+C_2(U_j+\ell^{5/6}U_j^{1/6})$.
In the large rows as above $U_j/j=o(1)$ since $.47\cdot14<7$,
and all added increments are $o(1)$. With $H=H_j$,
$$
 X=\max\{Ht^{-.48},H^{15}L^4/t^7+H^{15/2}L^{3/2}/t^{7/2}\}
       \ll t^{-.01}+L U_j+\sqrt{U_j}.
$$
The [same summation](triangle-endpoint.md#summing-the-new-error)
works by splitting at $U_j=\ell$ and using
$j\Delta U_j\ge15 U_j$ and $j\Delta U_j^{1/6}\ge(15/6) U_j^{1/6}$.
The link caps and small rows are unchanged. This gives (8).

At $m\sim t^{7/15}$ the separate contributions to $X$ from
the fourth power of the test error and from the information
estimate are of orders $L^{19}$ and $L^9$ respectively. Both
must be addressed for polynomial accuracy at this endpoint.
