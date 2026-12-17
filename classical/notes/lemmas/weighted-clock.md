# Bounded vertex weights on the shared clock

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Shared clock](shared-clock.md) · [One switch](one-rate-switch.md) · [Cubic estimate](../targets/triangle-endpoint.md) · Four targets

**Mathematical draft, outside Lean.** Use the hypotheses, list
parameters and permitted switch of the linked arguments, with
$t^{.44}\le H\le t^{.47}$ and $d=O(\log L)$, $L=\log t$.
Here we prove the static tests, alarms, trimming and terminal
statements for adjusted weights. Clique drift at an adjusted step
is a separate obligation.

## Experiment

Start with unit weights. A live vertex $x$ has mass $a_x\in[1/2,2]$.
Write $N=\sum a_x$, $\mu_x=a_x/N$, and measure links and ordered
cliques with these weights, once per vertex. Keep the reference
sizes $n_r$ and $y=N/n_r$. A deterministic restriction retains the
weights on its subset. Clean means $a_x+\deg_a(x)\le qN$ for every
$x$. Sample a pivot $i$ from $\mu$ and delete its closed neighborhood.
The independence budget concerns the support throughout.

Allow the usual independent flags using weighted closed degrees.
Alternatively on ordinary vertices propose mass $a_x g_x(i)$,
where for the closed mask $D_{xi}$,
$$
 g_x(i)=(1-D_{xi})[1+q(P_x(i)-\bar P_x)+c_x],\quad
 \bar P_x=\int P_x\,d\mu,\quad \int g_x\,d\mu=1-q .
$$
Assume $0\le P_x\le1+e$, $\bar P_x\ge1-Ce$ with fixed $C$,
where $e=1000L/\bar s$ at the largest active rank. The ordinary
closed fraction $d_x^*=\int D_{xi}\,d\mu(i)$ lies between
$q(1-Ce)$ and $q$. Thus
$$
 c_x=\frac{d_x^*-q+q\int D_{xi}(P_x(i)-\bar P_x)\,d\mu(i)}
             {1-d_x^*}=O(qe+q^2).
$$
Vertices of lower degree are forced out with virtual factor $1-q$
in the monitors. Their mass will be $O(t^{-5})N$.

If a proposed positive mass $z$ is below $1/2$, independently
conditional on the pivot replace it with $1/2$ with probability $2z$
and zero otherwise. This preserves expectations of products on
distinct vertices and can only increase expected powers of total
order by Jensen. Delete proposed masses above two.

## Weight alarm and order

Set $b=1000(d+10)L$, $n_0=N_0\exp(u-H)$ and
$Z=\sum_x(a_x+a_x^b)/n_0$. Stop on $Z>t^{40(d+10)}$.
Deterministic moves cannot increase $Z$, even at a switch. Since
$bq=o(1)$, on allowed entries $g^b\le 1+b(g-1)+O(b^2q^2)$.
The integral of $g-1$ on them is $d_x^*-q\le0$, so
$$
 \mathbb E g^b\le1-d_x^*+b(d_x^*-q)+O(b^2q^2)
                   \le1-q+O(b^2q^2).
$$
For flags the expectation is $1-q$. Lower rounding adds at most
$2^{1-b}a_x$ to the expected power. Upper clipping only helps.
The conditional growth factor of $Z$ is at most
$1+O(b^2q^2+2^{-b})$. Over $t$ steps the product
is $1+o(1)$ since $b^2 H^2/t=o(1)$. Stopping at first violation
bounds this alarm probability by $3t^{-40(d+10)}$ uniformly over
policies. Before alarm the mass which could cross two in a step is
at most
$$
 (3/2)^{1-b}\sum a_x^b \le (3/2)^{1-b}t^{40(d+10)}n_0
 \le t^{-100}N
$$
above the original floor, by $N\ge t^{-.27}q^r n_0$, $r\le d$.
This applies even on a move causing an alarm. For expected size
one may charge $O(t^{-5})N$ for forced vertices and upper clipping
together. For upper bounds on clique counts both deletions only help.

The order ratio $y$ is a supermartingale in fixed-rate runs with trims.
Its upward increment is $O(qy)$ even after rounding. A selection
has conditional second moment of the increment $O(q^2y^2)$ since,
given the pivot, the expected order change is $O(qN)$ in absolute
value and independent rounding or flags have variance $O(N)$.
The [order estimate](centered-blocks.md#parameters-and-exits)
therefore bounds an exit above $4Y_i$ by $t^{-10}$ starting below
$Y_i$, with child size at most $8Y_i$ before cleanup.

## Static tests

Given unalarmed link caps in mass, the weighted upper test of
[the shared clock](shared-clock.md#uniform-tests-and-the-cost-of-one-alarm)
holds unchanged. Indeed, in cardinalities both link and exceptional
center comparisons lose at most factors of two. The slack in
$\bar s\log(q(1+e)/p)$ pays these constants. Apply the test in
any eligible link using the remaining actual rank as there.

For the lower test on any prescribed subset of mass $N'\ge Nt^{-6}$,
independently retain each vertex of the subset with probability
$a_x/2$. The resulting log size is $\log N'-\log 2+o(1)$ with
high probability. Its normalized open edge density differs from
the weighted value by at most $t^{-10}$. Indeed the edge count
has variance $O((N')^3)$ since disjoint pairs are independent,
and the size variance is $O(N')$, with $N'$ larger than every
power of $t$. Its independence budget is inherited and the
initial rank cap for the separate coarse restart is inherited
up to a constant factor, absorbed in the $20L$ slack in that
proof (the original factors cost at most $10L+6L+.27L+O(1)$
in logs). Thus (8) applies by that unweighted restart.
No simultaneous sampling is required.

The two-sided codegree argument of
[predicted triangles](predicted-triangles.md#a-static-triangle-estimate)
now applies to masses. For the equal-size comparison take bad centers
of mass $Nt^{-5}+O(1)$ and a matched sample from the target minus
those centers. For precision use independent thinning of the latter
with constant probability giving the same expected mass. The actual
mass and cross count differ from their expectations by at most
$t^{-10}$ times the mass and $t^{-10}q$ times the squared mass
respectively for some outcome by bounded weights and Chebyshev.
This proves the same comparison. In particular the exceptional
low-degree vertices have mass $O(t^{-5})N$ for sufficiently large
fixed $C$. All posterior tests use $\mu$, whose largest atom is
at most $2/N$.

## Signed page estimate

For an ordinary vertex let $f_x$ be one minus the realized factor
including lower rounding, before upper clipping. On forced vertices
use $f_x=q$. Thus $-O(q)\le f_x\le1$, $\mathbb E f_x=q$, and
actual mass after the move is at most $a_x(1-f_x)$. For every
fixed law $\nu$ of largest atom at most $\exp(-.6u)$ the hit
$F=\sum\nu_x f_x$ satisfies
$$
 \mathbb E F=q,\quad
 \Pr(|F-q|>C' q)\le t^{-30},\qquad
 \mathbb E(F-q)^2\ll q^2 e .
$$
For ordinary flags this is the original argument. In the adjusted
case separate off the mask hit on ordinary vertices, using the
constant $q$ on forced vertices. Its mean differs from $q$ by
$O(qe)$, and the upper test puts it below $q(1+O(e))$ except
with probability $O(t^{-40})$, normalizing the ordinary law
when its mass exceeds $t^{-40}$ and otherwise bounding it trivially.
Thus its variance is $O(q^2 e)$ by the elementary second moment
estimate. The predictable correction has absolute value $O(q)$
and first absolute moment $O(qe)$, since
$\int|P_x-\bar P_x|\,d\mu\le2(1+e-\bar P_x)$.
Independent rounding adds a centered term of variance at most
$4\max\nu_x$ and tail above $qe$ smaller than any power of $t$
by Hoeffding. This proves the claim. The sharper upper tail at
$q(1+O(e))$ is only needed for the mask itself.

Apply the [single-list proof](centered-blocks.md#a-block-estimate-for-a-single-list)
with current page masses $a_x$ multiplying the potential
$\Psi(h_x)/B$ and the integrated page law. All mark sizes are in
mass. A single halving per move suffices since the largest
multiplicative increase including reference decay is $1+O(q)<2$.
List entropy is unchanged since support size is at most $2N$.
The posterior tangent gap is multiplied by $1-f_x\ge0$ as before.
For omitted pages $h_x<\rho$, the extra positive term when $f_x<0$
has conditional mean at most $O(q)\mathbb E h'_x=O(q)h_x$
before scaling, so the omitted cost stays negligible.
In the tuple atom bound there is just an extra factor at most two
in the numerator. The conditional variance of the sampled signed
mean and the entropy estimate for clipped excess $Z_x$ use
$w_e\sum_{x\in S_e}a_x/B\le 2$ exactly as before.

For clarity the signed hit now satisfies
$$
 \mathcal E f_x(1-h'_x/h_x)
 \le\mathcal E(F-q)G+O(q)\mathcal E Z_x ,
$$
since $1-h'_x/h_x=m_x-Z_x$, $f_x\ge-O(q)$ and the
posterior ratios have mean one. On good tuples put $c=F-q$.
For the conditional page mean $m_x$ with $|m_x|\le\min(1,Y_x+Z_x)$,
write $cm_x=f_x cm_x+(1-f_x)cm_x$. Bound this above by
$$
 C'q|f_x|+(1-f_x)
   [C'q Z_x+(\gamma/128)Y_x^2+O(q^2/\gamma)] .
$$
The first term has expectation $O(q^2)$ since
$\mathbb E |f_x|\ll q$. The square is paid by the tangent gap.
The noise $c(G-m_x)$ uses the same Cauchy estimate from the
hit variance. Hence (3) of centered blocks holds unchanged in
order, including the version spanning the full clock. This also
works with the predictable change of rate of
[one switch](one-rate-switch.md#one-permitted-change).
Using the [same list budgets](shared-clock.md#uniform-tests-and-the-cost-of-one-alarm)
and adding the weight alarm gives total probability at most
$t^{-10(d+1)}$. The maximum future risk argument holds also for
a supremum over policies by taking arbitrarily close continuations
on finitely many children. Every move except the unique switch
decreases support.

## Transfers, trims and finish

The recursions (10)–(15) in the [shared clock](shared-clock.md#absolute-counts-and-transfer)
integrate against $\mu$ using open links. They remain exact with
these masses, including the term for the edge codegree since
the two common neighbors in its square are sampled with replacement.
The exceptional mass bounds follow by the same test in each link.
In the edge credit use $qN^2-C_2-4N$ for the numerator. Removing
mass $a=a_x$ at closed degree at least $qN$ changes this by at least
$qa^2-2a^2+4a\ge0$. Use a subset of the open link of mass between
$qN-a$ and $qN-a+2$ by adding vertices until reaching the threshold.
The signed rank trim calculation now has factor $a/n_r$ in place
of $1/n_r$, including the decrease of $y$, with the same $o(1)$
in the bracket by $a\le2$. The linear correction to edge credit
at a selection still costs $O(y^2/(qN))$. In ordinary selections
the two closed-center corrections cost at most $4/N$ in a pair,
and ignoring the $O(t^{-5})$ forced fraction in the lower bound on
expected order costs less than the old $O(q^4)$ allowance.
Thus the ordinary drift estimates apply with absolute constant
changes. Reference powers and the conversion when switching rates
do not depend on the vertex masses.

At a clean terminal state $L^9\le u\le L^9+1$, independently
retain each vertex with probability $a_x/2$. Use $\hat q=q(1+t^{-1})$.
For some realization of order $\hat N$ we have
$\hat N=(1+O(t^{-3}))N/2$, all closed degrees at most
$\hat q\hat N$, and all edge codegrees at most
$\hat q\hat N t^{-1/5}$. Indeed the degree means including a
retained center are at most $qN/2+1$, and the weighted codegree
bound divided by $qN$ is at most
$q\exp(O(L^{4/5}))/t^{-.27}\le t^{-.25}$ eventually.
Use Hoeffding with absolute error $Nt^{-4}$ for order,
degrees and codegrees and a union bound over at most $(2N)^2$
pairs. The normalized triangle count is at most two as well.
Its unnormalized expectation is the weighted count divided by
eight and its variance is $O(N^5)$ by overlapping triples, so
the weighted upper test $X_3\le1+e+o(1)$ suffices.
The independence number cannot increase.

Apply split_finish
with $Z=u-rL$. Before switching take $a_*=\frac12\log H+4\log L+2$
at the earlier top floor, and after switching take $a_*=.27L+3$.
Indeed $\log(\hat q\hat N)\ge Z-a_*$ since $qN_0\ge e^H/2$
and $q^r\ge e^{-rL}$, and the upper bound is $Z+2L$ since
$y\le4Y_d$, $q\le t^{-.53}$ and $r=O(\log L)$.
The increased rate costs $O(u/t)=o(1)$ in the terminal budget.
The top reserve $\frac12\log H+300\log L$ or switched reserve
$(d+30)L$ pays for $rL+a_*+24\log(Z+2L)+1$ with slack.
Also $t^{-1}\le\hat q\le t^{-1/2}$ and $a_*\le L$. This
excludes a clean terminal state above the corresponding floor.

## Extending to the full shared clock

For the [overlap proof](deficit-overlap.md), one can allow
$t^{.44}\le H$, $A=t/H^2\ge C_0 L$ for sufficiently large absolute
$C_0$. Keep the original scale cap $t^{.48}$ on weights of the
clique counts. In this version the vertex weights instead lie in
$[1/2,K]$ with $K=\exp(d+10)=L^{O(1)}$. The changes are as follows.

* Keep $b=1000(d+10)L$, stopping at $Z>t^{40(d+10)^2}$.
  The cumulative log growth is $O(b^2/A)+o(1)\le (d+10)^2 L$
  after increasing $C_0$. This still pays the alarm probability
  since the initial value is two. To cross $K$ in one step a vertex
  must have mass at least $K/2$. The total such mass is at most
  $(K/2)^{1-b}t^{40(d+10)^2} n_0\le t^{-100}N$ as before.
  Lower rounding is unchanged.
* In the list proof, cardinalities are at most twice the mass.
  An exceptional set of centers may now have mass up to $K$ times
  its cardinality. Apply the upper test with exceptional fraction
  $t^{-40}/(2K)$ in cardinality. The additional log cost $O(\log K)$
  fits the original slack. The tuple atom numerator acquires factor
  $K$ and the prior atom is at most $K/N$, both absorbed in the
  exponential slack. Order variance from independent flags and
  rounding is at most $KN$. In the order exit test the accumulated
  log cost $O(L^2/A)$ is small compared to $L$ for large $C_0$.
  The support never grows.
* For the unweighted restart and terminal sampling retain each
  vertex with probability $a_x/K$. Replace the divisors two and
  eight for expected order and triangle count by $K$ and $K^3$.
  The same concentration estimates hold since $K$ is polylogarithmic
  and the smallest order exceeds every power of $t$. For the restart,
  log order changes by $O(\log K)$ within the existing slack.
  At the terminal clock the codegree ratio before sampling is
  at most $t^{-.23+o(1)}$, still sufficient. Use $a_*$ increased
  by $\log K$ and add $2\log K$ to the top reserve. This costs
  $O(\ell)$ at the top and the switched reserve already has
  more than $L$ slack. Here $q\le t^{-1/2}/\sqrt{C_0 L}$, which
  also suffices after increasing the terminal test rate by
  the factor $1+t^{-1}$.
* Use $-2KN$ for the linear correction in the credit. The trim
  gain is at least $qa^2-2a^2+2Ka\ge0$, the subset overshoot is
  at most $K$, and the factor $a/n_r$ is shared by the trim cost
  and the decrease in $y$. In the fractional pair and selection
  estimates replace closed-center errors $O(1/N)$ by $O(K/N)$.
  All such errors stay negligible after the absolute counts and
  weight factors. The remaining bounds use probability integrals,
  $q t^{.48}\le t^{-.02}$, $A^2L=o(H)$ and
  $\exp(O(d^2))/A=o(1)$, as in the original shared clock.

These changes leave the local price unchanged in order. They concern
the common scale $T_*\le t^{.48}$, without using the larger auxiliary
cap in the top-only adjustment.
