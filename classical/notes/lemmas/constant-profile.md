# A bounded multiplier through the two-fifths power

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Degree tracking with predictions](../targets/degree-variance.md) · [Short final clock](../targets/degree-cycle.md) · [Two surviving pages](terminal-books.md) · [Frontier](../../README.md)

**Mathematical draft outside Lean.** Set $L=\log t$, $\ell=\log L$,
$m=k-2$, $b_0=L$, $b_{j+1}=b_j+L-\log b_j$ and
$v_j=\log(j+1)/L$. Let $a=2/5$, $J_a(v)=0$ for $v\le a$,
and $J_a(v)=v-a+(1-v)\log((1-v)/(1-a))$ for $v>a$.
There is an absolute $c_0>0$ such that uniformly for
$0\le m\le c_0\sqrt{t/L^3}$,
$$
 \boxed{\log R(k,t)\le b_m+\tfrac54 L J_a(v_m)
  +O\left(v_m+(v_m-a)_+\ell+\frac{L^8m^{15/2}}{t^{7/2}}\right).} \tag{1}
$$
In particular the multiplier on $e^{b_m}$ is bounded through
$m\le t^{2/5}\exp(O(\sqrt L))$, and is at most $1+o(1)$
whenever $m=t^{o(1)}$. Through $m\le t^{2/5}$ the upper
multiplier is $\exp(O(\log(m+1)/L))$. The ideal recurrence itself
has a nontrivial correction to the factorial expression, so the
last assertion is specific to $e^{b_m}$. The comparison is
one-sided.

**Proof flow.** In the range where the adjusted degree run can
start at time zero, omit the preliminary signed hierarchy. Use
a constant vertex weight ceiling. For the finish, first track
all original neighborhoods, edge links and incident triangle
counts. Switch to tracking arbitrary pairs and count the
two surviving pages of a book. A bound on how often almost
identical neighborhoods occur pays for correlated pages.
The signed book estimate at the end costs an absolute constant.
Use this smaller reserve on all rows except a short band before
the new profile starts to grow, and the previous local estimate
on subsequent rows.

## A constant terminal price

Suppose $t^{-1}\le Q\le t^{-1/2}$, $D=Qn$,
$1.4L\le\log D\le 3L^{100}$, and every closed degree is at
most $D$. Suppose edge codegrees are at most $D t^{-1/5}$
and each open neighborhood contains at most $C QD^2$ edges
for a fixed $C$. Then
$$
 Q\alpha\ge\log D-O_C(1).                                  \tag{2}
$$
For $\log D\le10L$ use the [terminal book proof](terminal-books.md).
Otherwise assume $Q\alpha\le\log D$, apply the
[ten-hit thinning](../targets/degree-cycle.md) and then that
proof at $10L+o(1)$. The output rate $Q'$ is at most
$t^{-.49}$ as required. The independence bound there is
$Q'\alpha'\le10L+o(1)$ by the thinning comparison.
For clarity the thinning proof allows $3L^{100}$ in place
of $K L^9$ here. In its moment calculation the bound on
$\theta^{20}$ becomes $O(t^{-2/3}L^{100})$, still giving
$\mathbb EF^2\le r t^{-1/40}$. Accumulated drift and variance
now cost $O(L^{100}t^{-1/6})$ and $O(L^{100}t^{-1/40})$.
The same exponential tilt works against $\exp(O(L^{100}))$
marks. The rate comparison costs $O(L^{100}t^{-1/500})=o(1)$.
All these constants are uniform. The signed bound on squared
codegrees used in (2) is [the general graph estimate](book-signed.md#an-early-estimate-with-no-maximum-codegree-hypothesis).
Its fixed-clique application, whose constants can depend on the
row, is not used here.

## A constant price for the larger initial rows

Use the [local problem](shared-clock.md#the-local-goal) with
$$
 L^{100}\le H\le t^{2/5}/L^{12},\quad p=H/t,\qquad
 n_0=\lceil te^H/D_0\rceil,\quad 2\le D_0\le H-C_* .
$$
Here $C_*$ is a sufficiently large absolute constant.
We claim no avoiding graph meets these caps.
Take $q=(H-C_*+1)/t$. The initial closed degree bound follows
from $qn_0\ge e^H+1$ and the one-root cap.

Use $A=t/H^2$, $B=\min(A,\sqrt H/L^2)$.
Then $pH^2/B\le L^{-20}$, by $H^5/t^2\le L^{-60}$
and $H^{5/2}L^2/t\le L^{-28}$ respectively. Thus the final
interval of the [adjusted degree proof](../targets/degree-variance.md)
has $U=H$. Start at once with $y=1$ and use
$Q(u)=q(1+L^{-2}/u)$. The independence budget at every step
satisfies $Q(u)\alpha\le u-C_*+1+o(1)$ since
$\sum(Q-q)=O(1/L)$ and $(Q/q-1)u=L^{-2}$.
There is no downward switch or link move.

The following checks allow the constant reserve in this use of
the proof.

* The long ranks end at $c_1 B$ for small absolute $c_1$,
  and $s|\log(p/Q)|=o(1)$ at active ranks. The static restart
  needs only $Q\alpha\le u$. The single policy starts at the
  initial state, so use the ordinary alarm probability directly.
  There is no induction on risk levels. In the
  [weighted experiment](weighted-clock.md#weight-alarm-and-order)
  take depth parameter $d=0$ for the lists and weight alarm,
  including short ranks 0 through 4. The log moment cost
  $O(L^2/A)=o(1)$ permits the constant ceiling two with the
  original cutoff. The order floor of the alarm test is unchanged.
* The variance, survival tilt and trim bounds use this same
  predictor and rate, with the hypothesis $pU^2/B\le L^{-20}$
  just checked. They depend on $q\asymp p$ and the static tests,
  with $pB^3\le B^2/H\le L^{-4}$. The stopping comparison
  $N/\big(n_0\prod(1-Q)\big)\in[1/2,2]$ now yields some clean
  terminal state with $y\ge1/3$, $L^9\le u\le L^9+1$.
* To return to a simple unweighted graph, sample independently
  with probabilities equal to mass divided by two. Use rate
  $\widehat Q=Q(1+t^{-1})$ and write $\widehat D=\widehat Q\widehat n$.
  The order and all degrees and edge codegrees differ from their
  means by at most $Nt^{-6}$ for some outcome, by concentration
  and a union bound, taking the neighbor counts before testing
  whether their roots survive. This gives closed degree cap
  $\widehat D$ and edge codegree cap $\widehat D t^{-1/5}$
  by the short-rank bound $p^2 n_0 e^{u-H}\exp(O(L^{4/5}))$.
  For each original open neighborhood, weighted internal edges
  are $O(Q^3N^2)$ by the upper test on that neighborhood, using
  the trivial square bound when its mass is below $Nt^{-2}$.
  The sampled count is concentrated within $N^2t^{-6}$ of
  one quarter of that value simultaneously for all roots.
  Indeed changing one indicator changes at most $2N$ edges,
  and the bounded differences exponent is $\Omega(Nt^{-12})$.
  Thus the uniform triangle hypothesis in (2) holds.
  We have $t^{-1}\le\widehat Q\le t^{-1/2}$,
  $u-O(1)\le\log\widehat D\le u+2L$ since $y\ge1/3$,
  $qn_0\ge e^H$ and $D_0\ge2$.

Applying (2) contradicts the remaining budget for large $C_*$.
Thus the local price $H-D_0$ in this range is bounded above
by an absolute constant on any avoiding input.

## Uniform induction through the join

Put $E_j=L^8j^{15/2}/t^{7/2}$, $a_L=a-16\ell/L$ and take
$$
 H_j=b_j+\tfrac54 L J_a(v_j)+C_1v_j+
 C_2\ell(v_j-a_L)_++C_3(E_j+\ell^{2/3}E_j^{1/3}).
$$
All corrections are nondecreasing with increments $o(1)$.
For row $j+1$ use divisor $D_j=t\exp(H_j-H_{j+1})$.
It is at most $b_j\le H_j$, preserving the link hypotheses
from the preceding rows. Also $D_j\ge2$ and
$H_j\asymp(j+1)L$. The term $C_1 v_j$ alone gives
$H_j-D_j\ge c C_1$ with absolute $c>0$ by
$\log((j+2)/(j+1))\ge1/(j+2)$ and $b_j\ge(j+1)L/2$.

At $j=0$ choose $C_1$ to use [the triangle-free row](../../../off-diagonal/Discard/HitThree.lean).
For $j\ge1$ and $H_j<L^{100}$ consider a putative avoiding
graph at $\lceil t e^{H_j}/D_j\rceil$. Use
$Q=(H_j-C_*+1)/t$, taking $C_1$ large compared to $C_*$.
The preceding row gives closed degrees at most $e^{H_j}+1$,
and the edge links have at most
$e^{H_{j-1}}\le e^{H_j}H_j/t$ vertices. These imply both
the edge and uniform triangle caps in (2), since $Qn\ge e^{H_j}+1$
and $H_j/t\le2Q$ eventually. Also $1.4L\le\log(Qn)\le3L^{100}$.
Applying (2) gives the contradiction directly. For
$L^{100}\le H_j\le t^{2/5}/L^{12}$ use the preceding local argument.

For $H_j>t^{2/5}/L^{12}$ one has $v_j>a_L$ eventually.
The [adjusted profile calculation](../targets/degree-variance.md#consequences-for-the-profile)
applies with the full slope $C_2\ell$ in the correction,
even though its value has been reduced by $C_2\ell a_L$.
Indeed the local comparison uses the increment to pay at least
$C_2\ell/10$, and only nonnegativity for the current correction.
Choose $C_2,C_3$ sufficiently large. As before
$J_a(v)+(1-v)J_a'(v)=(v-a)_+$, so the main slope exactly
accounts for the new reserve across the join. This proves the
height bound. The shift of the positive part costs $O(\ell^2/L)$
only when $v_j\ge a_L$, and is absorbed by $O(v_j)$ there.
For $j\le t^{.45}$ the mixed term is polynomially small and
otherwise $\ell^{2/3}E_j^{1/3}=O(\ell+E_j)$ with $v_j-a\ge .05$.
This yields (1).
