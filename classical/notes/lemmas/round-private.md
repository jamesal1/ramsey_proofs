# Larger clique ranks for the private-column experiment

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Signed edge estimate](private-column-clock.md) · [Shared clock](shared-clock.md) · [Page bound](centered-blocks.md#a-block-estimate-for-a-single-list) · [Moving profile](moving-profile.md)

**Mathematical draft outside Lean.** The [second estimate](#a-second-use-of-the-larger-ranks) reaches $9/19$ with a logarithmic restriction. The first removes the exceptional-history
condition in the signed estimate, using the other clock arguments
as inputs. For $L=\log t$, $\ell=\log L$, $m=k-2$, put
$$
 b_0=L,\quad b_{j+1}=b_j+L-\log b_j,\qquad
 v=\log(m+1)/L,\qquad L'=L-\ell,\qquad a_t=(3L-12\ell)/(7L').
$$
Let $J_a(x)=0$ for $x\le a$ and
$J_a(x)=x-a+(1-x)\log((1-x)/(1-a))$ otherwise. Then uniformly
for $0\le m\le t^{.472}$,
$$
 \boxed{\log R(m+2,t)
 \le b_m+\tfrac74 L'J_{a_t}(\log(m+1)/L')
      +O\left(v+L^9 m^{17/2}/t^4\right).}                    \tag{1}
$$
In particular the multiplier above $e^{b_m}$ is polynomial for
$m=O(t^{8/17}/L^{16/17})$. At $m\sim t^{7/15}$ the last error in
(1) is $O(1)$ including $v$. The logarithmic restriction at the
new power remains.

## Proof flow

Keep the original ranks and tests, including their definition of
$e$. They give the hit variance for additional lists of clique links.
The crossing cost in each block grows linearly with the rank, so
allow these lists proportionally more doublings. For a rank $s$
well above the original maximum this gives common neighborhoods
bounded by $Np^s\exp(O(sL/A))$ at the original base rate $p$,
with the usual adjustment for roots already taken. In the weighted
clique test take about $As$ draws. The slack buys an exceptional
set of mass $\exp(-\Omega(sL/A))$, small even against the actual
column posterior. A constant change in the upper test threshold
suffices in the signed information argument.

## Extra lists

Use the [local problem](shared-clock.md#the-local-goal), the
[weighted experiment](weighted-clock.md) and the rates and levels
of the [moving profile](moving-profile.md). Work at
$$
 t^{.463}\le H\le t^{.475},\qquad
 A=t/H^2,\quad p=H/t,\quad u_0=H/A^2 .
$$
Thus $A\ge t^{.05}$ and $H/(A^6 L^3)\to\infty$ with power
slack, since $13\cdot .463>6$. At clocks $u\ge u_0/2$ the
old error $e=1000L/\bar s$ is $\Theta(L/A)$, because
$u_0\gg A^2L$ and the old long ranks extend to $c_0 A$.
The other parameters, including the active ranks of the
original tests, stay as in the signed argument.

For each dyadic $h=H2^{-j}\ge u_0$ add a list rank
$$
 s=s(h)=\left\lfloor\frac h{A L^2}\right\rfloor .
$$
Monitor it **from the initial graph** down through its target
block $h/2<u\le h$. The initial link caps apply since
$2sL\le H$. In detail, for a clique of size $s$ the input cap
$e^Hp^{s-1}$ is at most $N_0p^s$. This use of larger ranks
is available in the row induction too. If the log height at
row $m-1$ is $H$, each of the preceding increments is at least
$L-\log H$ by monotonicity of the corrections and $b_i\le H$.
Hence the order bound at row $m-s$ is at most $e^Hp^{s-1}$,
and $s\le m$ on these rows.

Write $h_b=H2^{-b}$. In each intervening block $0\le b\le j$
list the current links of rank $s$ **including** the roots
already taken. Use the reference $N_0 e^{u-H}p^s$ multiplied
by all previously allowed doublings, and allow
$$
       D_{s,b}=\left\lceil C_1(sL/A)2^{-b/4}\right\rceil
                                                               \tag{2}
$$
more doublings with a sufficiently large absolute $C_1$.
Use the same entry marks, alarms, block resets and deterministic
restrictions as for the old long lists. A new root contributes
to the total rank by adjoining it to the marked clique. The
test for any present link therefore comes from a mark at
block entry. Below the target block drop this rank.

We verify the [single-list estimate](centered-blocks.md#a-block-estimate-for-a-single-list)
with the [weighted changes](weighted-clock.md#signed-page-estimate)
and the [probability precision of the shared clock](shared-clock.md#uniform-tests-and-the-cost-of-one-alarm).
There is no need for $s^2L\ll u$ in this part. Here are the scale
and uniformity checks.

* Throughout this list $sL\le 2u/(AL)=o(u)$. For its reference
  $B_s$ including previous doublings, $\log B_s\ge u-O(sL)$,
  $N/B_s\le \exp(10sL)$ by the original order bounds, with
  $N$ current mass. The log number of entry marks is $O(h_b s)$
  since support size is at most $2N$. For depth $d=O(\ell)$ and
  record probability $P\ge t^{-20(d+1)}$ the entropy bound is
  $O(Ph_bs)$. As in the original list proof one may record an
  earlier violation by any entry mark even if its roots have
  disappeared.
* For $\rho=\exp(-20sL)$ use
  $k_u=\lfloor u/(1000sL)\rfloor\gg AL$ through-page draws.
  The good tuple atom bound is at most
  $3\rho^{-k_u}\exp(u/5)/B_s\le\exp(-.6u)$.
  The costs $O(tq\exp(-10sL))$ and $O(t\exp(-u_0/10))$
  are $o(P)$, with $q$ here any upper bound of order $p$ on
  the selection rates. The original tests, unaffected by the
  extra lists before the first alarm, give hit variance
  $O(p^2 L/A)$ and exceptional hit cost $O(tPt^{-30})$.
* The recorded-mark proof uses $w_e\le1$ for the weight of each
  mark and credits its halvings up to (2). Neither the tuple
  argument nor the tangent bound uses a lower bound for $w_e$.
  Only one halving per move is needed since the ratio of mass
  to reference increases by at most $1+O(p)$, including rounding.
  For the [predictable rates](one-rate-switch.md#one-permitted-change)
  in $[p/2,2p]$ the same selection index sums give
  $O(Ph_b p)$ and $O(Pp sL)$ for the sums of squared rates and
  squared rates divided by $k_u$, against the posterior mass
  in this block.

Thus (3) of the single-list estimate with $E=C_2L/A$ implies
$$
 D_{s,b}\ll h_b p sL+s\sqrt{h_b p L E}+o(1)
          \ll (sL/A)(2^{-b}+2^{-b/2})+o(1)
$$
if $P\ge t^{-20(d+1)}$. The implicit constants are independent of
$C_1$. This contradicts (2) for large $C_1$. There are $O(L^2)$
extra lists. The previous proof for the old lists and the weight
alarm still gives combined probability at most $t^{-10(d+1)}$
after including them, using the same individual bounds. Use the
maximum future alarm probability for this enlarged experiment
throughout the induction. Every old deterministic move remains
available. The old high-risk exit estimates and comparisons at
calls therefore still apply.

## Testing the actual posterior

Consider a clean running state before the floor or risk exit with
$u>u_0$. Use the extra rank for $h/2<u\le h$, let $r\le d$ be
the number of roots taken, and put $a=s-r$. Then $a\sim s$ and
$$
 sL/A\asymp h/(A^2L)\gg \sqrt{uL},                           \tag{3}
$$
where the ratio tends to infinity by $H/(A^6L^3)\to\infty$.
In particular the total of (2) is $O(sL/A)$ even with rounding.
All current $a$-cliques have common-neighbor **cardinality**
at most
$$
              D_a=N q^a \exp(C_3 sL/A)                      \tag{4}
$$
for an absolute $C_3$, with $q$ the current selection rate.
Indeed the mass cap is $N_0e^{u-H}p^s\exp(O(sL/A))$ and each
positive vertex mass is at least $1/2$. The current order
satisfies $\log N=u+O((d+3)L)$, and at principal or level-changed
states $|\log(p/q)|=O(L/H+(d+1)^2L/u)=o(L/A)$ by the
[rate changes](moving-profile.md#charging-only-the-roots-already-taken).
These comparisons cost $O((d+3)L)+o(sL/A)$ in logs. We need
(4) only on the branches using the improved signed payment.

We claim for any probability law $\nu$ of maximum atom
$\exp(-.6u)$ or less that
$$
 \mu\{y:\nu(N(y))>q(1+C_4 L/A)\}\le\exp(-sL/A)               \tag{5}
$$
for a sufficiently large absolute $C_4$. Here $N(y)$ means the
open neighborhood and $\mu$ is the vertex mass law. Use the
[weighted clique test](clique-crossing.md#a-weighted-clique-test)
at rank $a$, common-neighbor bound (4), threshold
$z=q(1+C_4L/A)$ and $l=\lceil As\rceil$ draws. Its independence
bound $\alpha\le t$ holds also on links. With
$M_0=\binom{t+a-1}{a-1}$ we have $\log M_0=O(sL)$ and
$l\log(1/z)\le 2lL=O(h/L)=o(u)$. This verifies
$2M_0^2\max\nu\le z^l$.

If the center set is nonempty its cardinality is at most
$$
 D_a z^{-a}\exp\left(
     \frac{(a+1)\log 2+a\log M_0}{l}\right)
 \le N\exp\left(C_3sL/A-a\log(1+C_4L/A)+O(sL/A)\right).
$$
Choosing $C_4$ large pays even the factor two when converting
cardinality back to mass. This proves (5). The key balance is
$s^2L/l=O(sL/A)$, exactly the precision of (4).

Now use the [public column history](private-column-clock.md#the-observation-and-the-exceptional-probability)
of length $n=\lceil\sqrt{u/L}\rceil$ from the full edge law
restricted to $w\le2$. Except with probability $\exp(-nL)$
both endpoint posteriors have density at most $\exp(5nL)$
relative to $\mu$. The first has atoms at most
$2\exp(5nL)/N\le\exp(-.6u)$. Apply (5) to that posterior, then
integrate the exceptional set against the second posterior. Thus
for $c_S(y)=\int T(x,y)\,dP_{X|S}(x)$,
$$
 P\{c_S(Y)>1+C_4 L/A\}
 \le \exp(-nL)+\exp(5nL-sL/A)\le 2\exp(-nL)
$$
eventually by (3). In particular $\mathbb E_P\log c_S(Y)\ll L/A$,
using $T\le t$. The test here permits a larger absolute constant
than the original definition of $\beta$. The information argument
only needs this bound on the log, so no estimate of $\beta$ at
its exact original threshold is necessary.

## Returning to the row bound

By [the signed information argument](private-column-clock.md#why-the-signed-estimate-works)
the information lost is at most $-\log p_0+\mathbb E_P\log c_S(Y)=O(e)$
at the early states. Here $p_0$ denotes its retained normalized
edge mass. Keeping its predictors and using $\eta=L\sqrt{e/u}$
gives
$$
 \langle K\rangle\ll e\sqrt{L/u}+e\eta
     \ll I(u),\qquad I(u)=\frac{L^{3/2}}{A\sqrt H}(H/u)^{3/4}.
$$
For $u\le H/A^2$ the old positive-part estimate gives
$\langle K_+\rangle\ll I(u)$ as in
[the signed payment](private-column-clock.md#signed-payment-on-a-posterior-step).
Thus the signed estimate and the bound $e\eta\ll I(u)$ hold at
every required selection. In particular the earlier positive-part
error in higher ranks remains multiplied by $O(j e)$ at rank $j$.

Apply the [remaining drift and interpolation](private-column-clock.md#completing-the-alternative)
with $I_*=I(H)$, $\Gamma_*=A I_*$, and
$T_*=\min(t^{.48},A^3/I_*)$. The three inequalities there hold
unchanged. The extra tests are only alarms, so the weight and
order controls, deterministic calls on descendants, small-order
continuation and final degree interval have their original
estimates. This gives local additive price above the reserve
$$
 O(1+X+L^{2/3}X^{1/3}),\qquad
 X=\max(Ht^{-.48},L^{3/2}H^{17/2}/t^4).
$$
In its row comparison use the new estimate starting at $t^{.463}$
instead of $t^{.46}$. For heights below $t^{.463}$ the moving
profile already suffices since $.463\cdot15/2<7/2$, so
$L^8j^{15/2}t^{-7/2}=o(v_j)$ uniformly for positive such indices.
Above the join, $X\ll t^{-.005}+L E'_j$ where
$E'_j=L^9 j^{17/2}/t^4$. The same increments for
$v_j+E'_j+(E'_j)^{1/3}$ pay the price and preserve the initial
caps used by the extra ranks. Absorbing the cube root as there
proves (1).

## A second use of the larger ranks

We can also test the two distributions involved in a **change**
of posterior. With [deficit entropy](../targets/degree-extend.md)
the resulting stronger version is, uniformly through $m\le t^{.474}$,
$$
 \boxed{\log R(m+2,t)
 \le b_m+\tfrac74 L'J_{a_t}(\log(m+1)/L')
      +O\left(v+L^{11}m^{19/2}/t^{9/2}\right).}               \tag{6}
$$
This gives polynomial accuracy through
$m=O(t^{9/19}/L^{20/19})$. Here we first prove a lower density
estimate on small sets by restarting the independence argument
with one of the extra ranks. Then compare the conditional expected
deficits of the refined and original predictors given the public
history. Neither endpoint label is made public.

### Two-sided tests after a longer run

Work at $t^{.468}\le H\le t^{.475}$ and put $u_1=H/A^4$.
Thus $H/A^7=H^{15}/t^7$ tends to infinity with power slack.
Use the enlarged experiment through $u_1$ in place of $u_0$.
For $u>u_1$ take $s=s(h)$ as above and put $D'=sL/A$.
The list estimates, (4) and (5) still apply. Indeed
$u_1\gg A^2L$, $sL=o(u)$ and
$D'\gg H/(A^6L)$ dominates every fixed power of $L$.
The stronger comparison with $\sqrt{uL}$ in (3) is no longer
required. We shorten the transcript whenever $D'$ would be too
small.

For any probability law $\nu\le\exp(D'/4)\mu$ we claim
$$
 \int T\,d\nu\,d\nu=1+O(e).                                  \tag{7}
$$
The upper bound follows by (5) and $T\le t$. For the lower bound
consider first an unweighted induced subgraph of order $N'$ with
$u-2D'\le h'=\log N'\le u+2D'$. It inherits $\alpha q\le u$
and the $a=s-r$ clique cap $D_a$ of (4). Use the
[coarse restart](centered-blocks.md#verifying-the-tests-without-circularity)
on this graph, at rate $q'=q(1-L/A)$ and with no forced deletions.
We give the changes needed since the inherited cap has a larger
relative allowance.

* Even after $\alpha+1$ selections, the clock
  $v'=h'-j q'$ is at least $uL/(2A)$ because
  $D'=O(u/(A^2L))$. Thus $aL\ll u/(AL)=o(v')$.
  Use the usual order exits at $t^{-1/4}$ and $4$ times
  $N'\exp(-jq')$. The initial cap is
  $D_a\le N'(q')^a\exp(O(D'))$, since $aL/A=O(D')$.
* Track this one rank in dyadic blocks with the same entry
  convention, starting with that enlarged cap. In block $b$
  allow $\lceil a(L/A)^{1/4}2^{-b/4}\rceil$ doublings.
  Their sum is $O(a(L/A)^{1/4}+L)=o(a)$. Thus at current
  order $W$ before an exit the cap is $W(q')^a\exp(o(a))$,
  including the floor loss. Test laws of maximum atom
  $\exp(-.6v')$ using the weighted clique test at $2q'$ with
  $l'=\lceil 100aL\rceil$ draws. The atom condition holds since
  $aL^2=O(u/A)=o(v')$, and
  $((a+1)\log 2+a\log M_0)/l'<a/10$.
  The fraction of exceptional centers is at most
  $\exp(-a/3)<t^{-40}$. Here $a\gg L$ throughout.
* Thus the hit estimates with $E=1$ hold, using ordinary independent
  flags and the same atom and Hoeffding bounds as the original
  coarse restart. For a list with record probability at least
  $t^{-6}$ the single-list estimate costs
  $O(a(L/A)2^{-b}+a\sqrt{L/A}\,2^{-b/2})+o(1)$
  since $h'q'=O(1/A)$. This is below the allowance at every
  block. The tuple condition uses only $aL=o(v')$, as above.
  The usual order bound applies since $h'q'L=O(L/A)=o(1)$.

The neighborhood tests give $O(1)$ normalized triangle count at
each clean step, by applying the $2q'$ test inside every ordinary
neighborhood of relative size at least $t^{-2}$ and the trivial
bound on smaller ones. Thus the [edge credit](centered-closure.md#process)
costs $O((q')^2)$ per step. Trims cost nothing, floor exit costs
$O(t^{-1/2})$, and the order and list exits together have probability
below $t^{-4}$ with bounded terminal credit. There is no surviving
state after $\alpha+1$ selections. This yields initial normalized
edge density at least $1-O(h'q'+t^{-1/2})$ at $q'$, hence
$1-O(e)$ at $q$.

To transfer this to $\nu$, retain each vertex independently with
probability $N\exp(-D'/2)\nu_x\le1$, where $\nu_x$ is its atom.
The mean order is $N\exp(-D'/2)$ and the expected ordered edge
count divided by its square is $\iint A_{\rm open}\,d\nu\,d\nu$.
Both quantities after normalization concentrate within $t^{-10}$
for some outcome. For the edge count, expanding the variance
leaves only pairs of edges sharing at least one endpoint, of
total contribution at most a constant times the cube of the
mean order. Its log order lies in the restart range. This proves
(7). Applying (7) to two such laws and their equal mixture gives
the same bound for their cross density, with no disjointness
restriction. In particular, for each such $\nu$,
$$
 \int T(x,i)\,d\nu(x)\ge 1-Ce
 \quad\text{outside column mass }\exp(-D'/4),                \tag{8}
$$
by conditioning $\mu$ on a violating population.

### Averaging the deficits with the labels private

Take the [deficit entropy channel](../targets/degree-extend.md#a-channel-priced-by-deficit-entropy)
instead of the squared-energy channel at these states. Use the
same deterministic predictor in the selection and the private
label version for the signed analysis as before. In this section
$P_*(v)=\min(v,1+e)$, $b=1+e+t^{-20}$, and
$D_*(v)=b-P_*(v)$. Denote the original posterior profile given
$Z=z$ by $A_z$. Write
$$
 n=\left\lfloor\min\{\sqrt{u/e}/L,\ D'/(100L)\}\right\rfloor .
$$
Both arguments grow with power slack. Run the public observation
of the signed proof for $n$ draws. By (5), $5nL\le D'/20$ and
the same likelihood comparison, its information loss is $O(e)$.

Let $S$ be any prefix. Refine $Z$ with the success flag and the
prefix as in [the private-column argument](private-column-clock.md#why-the-signed-estimate-works).
On success, let $A'_{z,S}(i)$ denote the posterior profile.
Under the retained edge law $P$ this is the conditional mean
of $T_X(i)$ given $(Z,S)$. The refinement costs $O(1+nL)=o(u)$
and success probability is bounded below. Hence (3) of the
deficit entropy proof gives
$$
 \mathbb E_P\int
 \frac{|P_*(A'_{Z,S})-P_*(A_Z)|^2}
      {D_*(A'_{Z,S})+D_*(A_Z)}
 \ll e L(1+nL)/u .                                           \tag{9}
$$
The original and refined clipping errors have squared integral
$O(t^{-38})$ under this law by the channel budget and marginal
domination. The fallback to a constant on private labels costs
$O(t^{-4})$ in squared predictor error as in the signed proof.

For each prefix outside probability $\exp(-nL)$ the conditional
joint law of $(X,Z)$ has density at most $\exp(5nL)$ relative to
its original labeled law $\alpha$. Indeed the likelihood bound
for the prefix and the marginal estimate $P_{X,Z}\le\alpha/p_0$
hold also before averaging $Z$. Thus both the conditional law
of $X$ and the law obtained by taking $Z$ conditional on $S$
then resampling $X$ from its **original** posterior given $Z$
have density at most $\exp(5nL)$ relative to $\mu$. For the latter
use $P_{Z|S}\le\exp(5nL)\alpha_Z$ and integrate the original
conditional kernel. These two laws give precisely
$$
 \mathbb E_P[A'_{Z,S}(i)\mid S],\qquad
 \mathbb E_P[A_Z(i)\mid S]
$$
after applying $T$. Thus by (8) both means are at least
$1-Ce$ off column mass $2\exp(-D'/4)$. After clipping, each
conditional mean loses at most $e$ outside additional joint mass
$O(t^{-38}/e^2)$ by Jensen and the clipping error. Hence
$$
 \mathbb E_P[D_*(A'_{Z,S}(i))+D_*(A_Z(i))\mid S]
       \ll e
$$
outside joint prefix-column mass $O(t^{-5})$.

Apply conditional Cauchy-Schwarz with this denominator to (9),
using the bounded clipped difference on the exceptional pairs.
Restore the raw refined profile, use the private-label fallback
on the original prediction and center in the column. For the
centered residual $r_U$ the result is
$$
 \mathbb E_P\|\mathbb E_P[r_U\mid S]\|_2^2
    \ll e^2 L(1+nL)/u+t^{-4}.                              \tag{10}
$$
The same holds for $V$. The extra factor $e$ comes from
conditioning only on the shared prefix in this application
of Cauchy-Schwarz. A bound after revealing the private labels
would need different density tests.

We also need a positive-part estimate before label averaging.
Repeat this argument on the retained pairs where $k>0$.
Let their unnormalized edge mass be $z$ out of $p_0$.
If $z<t^{-10}$ use $k\le40$. Otherwise the extra restriction
costs at most $1/z$ in the marginal density bound, so the
bound $\exp(5nL)$ on good prefixes still holds, since
$3nL+nL+\log(1/z)\le5nL$. The information lost is at most
$-\log z+O(e)$ by the same divergence comparison, now with
the positive pair restriction in the initial law. In the
success report include this restriction when simulating
the partner and prefix. The added likelihood cost is unchanged.
Estimates (9) and (10) hold after multiplying their left sides by
$z$ since this is precisely the new success probability. The
clipping and fallback errors are likewise charged against the
original marginal after multiplying by $z$. As
$\log(1+k/256)\gg k$ on these positive pairs, the information
identity and $z\log(1/z)\le1$ give
$$
 \mathbb E_P k_+\ll 1/n+e^2L^2 n/u+t^{-4}=:\eta_P.           \tag{11}
$$
Here the expectation is back on the full retained law, dividing
by $p_0\asymp1$. The deterministic fallback changes the integrated
product by $O(t^{-4})$ as before.

Now sum the signed information identity using (10), the information
loss $O(e)$ and the same normalizer expansion with (11). We obtain
$$
 \langle K\rangle
 \ll e/n+e^2 L^2 n/u+e\eta_P+t^{-4}
 \ll \frac{L^{5/2}}{A^{3/2}\sqrt u}+\frac{A L^3}{u}.          \tag{12}
$$
Indeed $e=\Theta(L/A)$, $D'\asymp u/(A^2L)$ and the
second term of the final bound covers shortening the experiment.

At later states $u\le H/A^4$, where we have no extra tests,
we retain the original positive-part estimate
$\mathbb E_P k_+\ll\eta_D=L^{3/2}\sqrt{e/u}$. Use
$\lceil\sqrt{u/(eL)}\rceil$ observations in the
[positive-part argument](../targets/degree-extend.md#survival-bias),
with both laws $\mu$ and the same channel. The observations in
this estimate are separate from the shorter signed experiment.
The initial information costs $O(L+\log(1/z))$ and the
unweighted gain from the bounded denominator of (9), with
this longer length $n_+$, is $O(eL^2(1+n_+)/u)$ after multiplying
by the success mass. Thus the bound follows from
$O((zL+z\log(1/z))/n_+ +eL^2(1+n_+)/u+t^{-4})$, including
clipping and fallback. For zero mass there is nothing to test.

### Final comparison

Set $I_*=L^{5/2}/(A^{3/2}\sqrt H)$ and $I(u)=I_*(H/u)^{3/4}$.
For $u>H/A^4$ both terms of (12) are $O(I(u))$. For the second
term the ratio is at most
$O(A^{7/2}\sqrt{L/H})=o(1)$ by the new lower cutoff on $H$.
We also have $e\eta_P=O(I(u))$. For $u\le H/A^4$ use the
same deficit predictor with just its positive-part bound
$$
 \eta_D\ll L^2/\sqrt{Au}+L^{9/4}u^{-3/4}\ll I(u).
$$
This uses $A^6\ll H$. Thus all required signed and positive
estimates in the [rank payment](private-column-clock.md#signed-payment-on-a-posterior-step)
hold with $\eta_P$ early and $\eta_D$ late. That argument
only uses the positive estimate multiplied by $O(j e)$, and
the predictor range, fallback and mass rules are unchanged.
The small-order and degree continuations remain the original
ones.

Use $\Gamma_*=A I_*$ and $T_*=\min(t^{.48},A^3/I_*)$ as
above. The same three inequalities and depth choice give
$$
 X=H/T_*=\max(Ht^{-.48},L^{5/2}H^{19/2}/t^{9/2}).
$$
At height $H=H_j\asymp(j+1)L$ this is
$O(t^{-.005}+L E''_j)$ for
$E''_j=L^{11}j^{19/2}/t^{9/2}$. The row increments of
$E''_j$ and its cube root have powers $19/2$ and $19/6$,
both above $5/2$ and with increments $o(1)$ through
$j=t^{.474}$, where $H\le t^{.475}$ eventually.
Below $H=t^{.468}$ use (1), whose error beyond $O(v)$
is $o(v)$ there since $.468\cdot17/2<4$. Thus the
same increasing profile with a sufficiently large multiple
of $v_j+E''_j+(E''_j)^{1/3}$ closes the induction. Absorption
of the cube root proves (6).
