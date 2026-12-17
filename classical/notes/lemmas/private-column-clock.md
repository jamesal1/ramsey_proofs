# Keeping the endpoint labels private during the column experiment

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Proof flow · [Moving profile](moving-profile.md) · [Information identity](square-root-information.md#a-one-observation-information-identity) · [Variance policy](fourth-power-transfer.md#combining-with-a-variance-test)

**Mathematical draft outside Lean.** The local estimate and the
alternative below use the existing clock lemmas. The extension to
$8/17$ requires a further exclusion. The unconditional polynomial
threshold is still $7/15$ with the logarithmic restriction in the
moving profile.

## The alternative

Write $L=\log t$. Work at any clean state of the weighted clock
with $t^{.46}\le H\le t^{.475}$, $A=t/H^2$, $L^9\le u\le H$,
and the current rate $q$ before or after a level change. Write $\mu$
for normalized vertex mass, $N$ for total mass, $T$ for open
adjacency divided by $q$, $w=T^2$ for the integral operator square,
$d_x=\int T_x\le1$, $p=\int d_x$, and $\langle f\rangle=\iint Tf$.
Use $e=1000L/\bar s$ from the
[weighted tests](shared-clock.md#uniform-tests-and-the-cost-of-one-alarm).
In particular $1-p=O(e)$ and all but $O(t^{-5})$ of the vertices
have $d_x\ge1-Ce$. All measures are finite. Let
$$
 \eta=L\sqrt{e/u},\qquad n=\lceil\sqrt{u/L}\rceil,\qquad
 a=\exp(-20nL).
$$

Use the [prediction channel](../targets/triangle-endpoint.md#reporting-a-partner-label)
and deterministic averaged predictor of the
[selection proof](../targets/cubic-selection.md#weighted-conventions-and-inherited-tests).
For its centered residuals $r_x$ put $K(x,y)=\int r_x r_y$.
There is a specific random history $S$ of $n$ column indices and
a number $\beta$ defined in (2) below such that
$$
 \boxed{\langle K\rangle \ \le\
 C\left(e\sqrt{L/u}+e\eta+\frac{L\beta}{n}\right).}           \tag{1}
$$
If $\beta>e/L$, the graph contains a collection of vertex-disjoint
pairs $(B_i,C_i)$, disjoint also within each pair, satisfying
$$
 |B_i|=|C_i|=\lfloor aN\rfloor,\qquad
 d(B_i,C_i)>(1+e/4)q,\qquad
 \mu\left(\bigcup_i(B_i\cup C_i)\right)\ \ge\ c q e^2/L .
$$
Here $d$ between sets denotes ordinary edge density. Thus the costly
case requires many disjoint dense rectangles at log order
$u-O(\sqrt{uL})$. A single dense pair need not cost anything
significant. The proof uses only the full edge law on this branch.

## The observation and the exceptional probability

Let $\alpha$ denote the law of a vertex and its private label.
Draw $U=(X,Z),V=(Y,W)$ with density $T(X,Y)/p$ against
$\alpha\otimes\alpha$. Take the centered residual $r_U$ of $T_X$
against the clipped prediction at $Z$, before averaging the label.
Here use the constant prediction one on a **label** whose predicted
row mean is below $1-C'e$. The probability of this change is
$O(t^{-5}/e)=O(t^{-4})$ by the degree and clipping estimates. The
deterministic fallback in the original policy changes at most this
much row mass too. Bounded changes cost $O(t^{-4})$ in the integrated
inner product since every residual has bounded first absolute moment
and the edge marginals are dominated by $\alpha/p$. Use the original
deterministic policy for actual selections.

Keep $w(X,Y)\le 2$, normalizing the resulting edge law to $P$.
Write $p_0=\int T{\bf1}_{w\le2}$, so $p_0=p-O(t^{-39})$.
The omitted integral of absolute inner products is $O(t^{-38})$.
Put $k(U,V)=\int r_U r_V$, $h_U=1+r_U/16$ and similarly for $V$.
Draw $n$ independent columns conditional on $U,V$ with density
$h_U h_V/(1+k/256)$ against $\mu$. Both factors exceed $1/2$,
have mean one, and $|k|\le 40$ here. Each draw has likelihood
at most $t^3$. **Only the columns are public.** For
$c_S(y)=\int T(x,y)\,dP_{X|S}(x)$ let
$$
                    \beta=P\{c_S(Y)>1+e\}.                    \tag{2}
$$
The same conclusions hold with the endpoints interchanged.
Except on histories of probability $\le\exp(-nL)$ both endpoint
posteriors have densities at most $\exp(5nL)$ relative to $\mu$.
Indeed histories of smaller likelihood than $\exp(-nL)$ against
$\mu^n$ have at most that mass. Elsewhere use the marginal bound
$1/p_0$ and the conditional likelihood bound $t^{3n}$.
Their atoms are below $\exp(-.6u)$ because $\log N=u+O((d+3)L)$
for depth $d=O(\log L)$. The independence cap and the inherited
clique caps now apply through the weighted clique test. For **each**
such history the exceptional set in (2) has original mass at most
$t^{-40}$. Its probability under the actual posterior is kept in (1).

## Why the signed estimate works

For an arbitrary history, compare the conditional law of $U$ given
$V,S$ with $P_{U|S}$ tilted by $T(X,Y)$ and normalized by $c_S(Y)$.
The divergence inequality gives
$$
 I_P(U;V\mid S)\ge \mathbb E_P\log T(X,Y)-\mathbb E_P\log c_S(Y).
$$
The initial information is at most the divergence from
$\alpha\otimes\alpha$, equal to $\mathbb E_P\log T-\log p_0$.
Consequently the information lost is at most
$-\log p_0+\mathbb E_P\log c_S(Y)\le O(e)+L\beta$.
No entropy of either private label is charged. In particular an
arbitrary private report from just $X$ of likelihood at most
$\exp(u/100)$ loses only $O(e)$ about $V$ under the full edge law.
For that report the density of $(S,Y)$ against the independent
report marginal under $\mu$ times $\mu$ is at most $t/p_0$, so
the exceptional centers have negligible probability. The same
$O(e)$ bound holds for two reports $B,C$ generated independently
at the respective endpoints with these likelihood budgets. Indeed
$$
 I(U;V)-I(U;V\mid B,C)=I(B;V)+I(C;U)-I(B;C),
$$
by the two private Markov chains. This covers private sequences
of fixed-column observations up to total likelihood cost $u/100$
per endpoint, even with independent local adaptation. It does
not give the same bound for shared columns.

Apply the one-observation identity to $U,V$ at every public prefix
$S_j$. The predicted product term in its logarithmic form is at
most $1/512$ times the sum of squared norms of the two conditional
mean residuals. For each side we have
$$
 \mathbb E_P\|\mathbb E_P[r_U\mid S_j]\|_2^2
             \ll e(1+nL)/u+t^{-4}.                          \tag{3}
$$
Indeed first condition additionally on $Z$ by Jensen. Refine the
private channel at $U$ by simulating the subprobability
$T(X,Y){\bf1}_{w\le2}d\alpha(V)$, reporting success and the
prefix, with a failure flag for the rest. The cost beyond $Z$ is
at most $\log 2+3nL=o(u)$ and success has probability $p_0$.
The channel optimization bounds the squared change of the raw
posterior by $O(e(1+nL)/u)$ after dividing by $p_0$. Centering
contracts it, and clipping and the label fallback cost $O(t^{-4})$.
This proves (3) without ever exposing $Z,W$ to the public history.

To convert the log normalizer back to a signed inner product,
$|k|\ll e$ off $P$-mass $O(t^{-4})$. Indeed the raw centered
product is $w-d_Xd_Y=O(e)$ there. The centered predictions have
absolute first moment $O(e)$ and are bounded by two. For a fixed
label on the other side test the absolute centered prediction
plus $e$, normalized to a probability density on the columns.
The weighted upper test puts its integral against $T_X$ at $O(e)$
outside $\mu$-mass $t^{-40}$, costing $O(t^{-39})$ in edge measure.
The other mixed term is identical. The raw pair exceptions use
the two-sided codegree estimate in the selection proof.
The original positive-part information estimate **before averaging
labels** gives $\mathbb E_P k_+\ll\eta$. Therefore
$$
 \mathbb E_P k^2\ll e(2\mathbb E_P k_+-\mathbb E_P k)+t^{-4}.
$$
Use $\log(1+k/256)\ge k/256-O(k^2)$, sum the information identity
and use (3). The term linear in the signed mean on the left has
coefficient $1/256+O(e)$, bounded away from zero. This gives (1)
since $nL/u\asymp1/n$, by independent label averaging and the
fallback comparison. Restricting instead to $k>0$ at the beginning
would spend a selection entropy that this argument avoids.

## Extracting disjoint pairs

Suppose $\beta>e/L$. For any forbidden vertex set $D$ with
$\mu(D)\le c q e^2/L$, the mean of $P_{X|S}(D)$ is at most
$\mu(D)/p_0$. Thus the probability it exceeds $qe/16$ is below
$e/(8L)$ for sufficiently small $c$. The probability $Y\in D$
is also below $e/(8L)$. Removing these events and the bad histories
leaves a good history with $P_{X|S}(D)\le qe/16$ for which the
set $C$ of exceptional centers outside $D$ has posterior $Y$-mass
at least $e/(2L)$. Hence $\mu(C)\ge e\exp(-5nL)/(2L)$.
Take any $\lfloor aN\rfloor$ of them as the right side. Their
total posterior $X$-mass is at most $2a\exp(5nL)=o(qe)$.
Remove them and $D$ from the left posterior and renormalize.
Each right vertex still sees normalized density above $1+e/2$.
Every remaining atom is below $1/\lfloor aN\rfloor$, so taking
the $\lfloor aN\rfloor$ left vertices with most neighbors on the
right attains at least the same average. Repeat with the union
of earlier pairs forbidden until the claimed mass is covered.

## Which histories would change the exponent?

Use the [moving profile](moving-profile.md) notation for $b_m,v,L',a_t,J$.
Here is one way of stating the implication without assuming a
uniform density theorem. For $0\le m\le t^{.472}$ either
$$
 \log R(m+2,t)\le b_m+\tfrac74 L'J_{a_t}(\log(m+1)/L')
           + C(v+E_m'),\qquad E_m'=L^9 m^{17/2}/t^4,          \tag{4}
$$
or a first failing row has a clean running state in the shared
experiment with **both** $\beta>e/L$ and the disjoint pairs above.
It suffices to consider states with $H\ge t^{.46}$ and
$u>H/A^2$. The state may be in a link after a level change.
The precise first-failure induction uses the enlarged heights
specified below. Only states satisfying all the inherited tests
and the running risk limit are needed.

In particular excluding this event would yield a polynomial
multiplier for $m=O(t^{8/17}L^{-16/17})$. At $m\sim t^{7/15}$
the new error term $E_m'=L^9t^{-1/30}(1+o(1))$ would tend to
zero. The coefficient of the moving profile is unchanged.

### Signed payment on a posterior step

Set
$$
 I_*=\frac{L^{3/2}}{A\sqrt H},\qquad
 I(u)=I_*(H/u)^{3/4},\qquad
 \Gamma(u)=A I(u),\qquad T_*=\min(t^{.48},A^3/I_*).
$$
We show that in the absence of the indicated event
$$
                \langle K\rangle\ll I(u),\qquad e\eta\ll I(u). \tag{5}
$$
For $u>H/A^2$ we have $u\gg A^2L$ since $H\gg A^4L$ in the
stated range. Hence $e\ll L/A$ and the first term of (1)
is $O(I(u))$. The last term obeys the same bound when
$\beta\le e/L$. Here $e\eta\ll I(u)$ since $L/\sqrt A=o(1)$.
For $u\le H/A^2$ use the **old** positive-part estimate, since
$$
 \eta\ll L^{3/2}/\sqrt{Au}+L^{7/4}u^{-3/4}\ll I(u)
$$
by $u/H\le A^{-2}$ and $A L^{1/4}\le H^{1/4}$.
These estimates cover $e\eta$ throughout.

Take a posterior step if $X_3-1>I(u)$ or if rank four is
present and $V_{\rm edge}=\langle(w-1)^2\rangle>\Gamma(u)$.
On other steps use ordinary flags. The main edge bill on a
posterior step uses the signed pair expansion and (5). It costs
$O(q^2 y^2(I(u)+q))$, where $y$ is the order factor.
The signed clique terms need a separate check because the
positive-part bound has stayed at $\eta$.

Use (3) of the [weighted drift](../targets/weighted-endpoint.md#common-inputs).
Write $S_0=1+P_i$ for one plus the weighted positive debt at
level $i$, and $w_j=W_{i+j-2}(u)$ for the rank weights there.
For $j\ge4$ replace the completion $Z_j$ by $w^{j-2}$. On
$w\le2$ the error in $w_j y^j\langle Z_j K\rangle$ is
$O(2^{O(i+1)} S_0)$ by (14) of the [link transfer](shared-clock.md#absolute-counts-and-transfer)
and $|K|\ll1+w$. On $w>2$ discard the original term directly
using the absolute completion estimate and exceptional edge
mass as in the weighted drift. No power $w^{j-2}$ is used there.
At $j=3$ the completion is already $w$.

On the ordinary pairs $|w-1|\le C e$,
$|w^{j-2}-1|\le C j e\exp(C j e)=O(j e)$ since
$j=O(\log L)$ and $e\ll L/A+L^{3/2}/\sqrt u\ll L^{-3}$.
The exceptional pairs with $w\le2$ cost $O(2^jt^{-4})$ in
the mean. Thus
$$
 \langle{\bf1}_{w\le2}w^{j-2}K\rangle
 \le \langle K\rangle + Cj e
         (2\langle K_+\rangle-\langle K\rangle)+O(2^jt^{-4})
 \ll j I(u).
$$
This keeps the signed coefficient positive even at maximum depth.
The exceptional $2^jt^{-4}$ term is negligible.
Geometric weight ratios therefore sum the first terms, including
binomial factors, to $O(w_3 y^3 I(u))$. The transfer errors sum to
$\exp(O(d^2))S_0$, harmless since $A\ge t^{.05}$.
After multiplication by the usual debt coefficient $g_i$ the
new rank bill fits the same edge bill by $g_iw_3Y_i\ll1$.

### Completing the alternative

Use the [three-quarters interpolation](fourth-power-transfer.md#combining-with-a-variance-test)
with $I_*$ in place of its $I_0$ and $\Gamma_*=A I_*$.
The three payments hold because
$$
 T_*I_*\le A^3,\qquad T_*\Gamma_*\le A^4,\qquad
 T_*I_*^2\le A^2\Gamma_* .
$$
Ordinary steps have $X_3-1\le I(u)$ and the required variance
cutoff when rank four is available. On high-triangle steps use
$y^2 I(u)\le (D_3^+)^{2/3}I(u)^{1/3}$, and on the remaining
posterior steps use the rank-four bound on $y^2$. All powers
of $u/H$ in those payments are the same. Use the depth cutoff
$b_d^*\ge\log_2(T_* A^2)+\ell^3+1$ at its first occurrence.
The scale stays below $t^{.48}$, $qT_*=o(1)$ with a fixed power
saving and $d=O(\ell)$. The running risk, trims, level changes
and initial caps are those of the moving profile. The separate
small-order continuation and last interval keep their **original**
predictors, estimates and starting clock $U$. They do not require
any restriction on $\beta$.

Thus the local price above the reserve $\tfrac12\log(H/U)$
is $O(1+X+L^{2/3}X^{1/3})$ with
$$
 X=H/T_*=\max(Ht^{-.48}, L^{3/2}H^{17/2}/t^4).
$$
Use the row comparison in the moving profile with a sufficiently
large constant times $v_j+E'_j+(E'_j)^{1/3}$ added to the baseline
and the displayed profile. For $H=H_j\asymp(j+1)L$ above
$t^{.46}$, $X\ll t^{-.005}+LE'_j$. The powers $17/2$ and
$17/6$ both exceed $5/2$, and the increments are $o(1)$ since
$.472(15/2)<4$. Also $H\le t^{.475}$ for large $t$.
Below $t^{.46}$ use the earlier moving profile directly since
$L^8j^{15/2}t^{-7/2}=o(v_j)$ there for positive $j$.
Monotone corrections retain the initial caps. Absorb the cube
root in $O(v_j+E'_j)$ as in the earlier comparison.

Apply this argument at a first failure of the enlarged heights.
If the exceptional event is absent throughout the eligible
clean states of its experiment the local price contradicts that
failure. Otherwise the extraction above applies at such a state.
This gives the alternative and does not assert the first branch
unconditionally.
