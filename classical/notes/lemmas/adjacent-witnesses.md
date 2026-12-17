# Adjacent repetitions in the weighted second moment

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Fixed ratios](../targets/growing-flags.md#beyond-the-full-first-moment).
Mathematical draft. Logs have base $q$.

Use the iid [nonincident construction](nonbinary-threshold.md) over a fixed
prime power $q>2$, with $\alpha=1-1/q$, $\lambda=-\log_q\alpha$,
$u=1/\lambda$. Suppose $t/k\to r$ with $u<r\le4u/\sqrt3$.
Put
$$
 d=\begin{cases}
 (r-u)/3 & r\le 2u,\\
 (3r-4u+\sqrt{16u^2-3r^2})/12 & r>2u,
 \end{cases}
 \qquad
 \beta=\frac r2-\frac{2d(r-u)-3d^2}{r}.
$$
For every fixed $\epsilon>0$, a stream of
$\lfloor q^{(\lambda\beta+\epsilon)k}\rfloor$ positions
has an independent $t$-set with probability tending to one.
Through $2u$ this saves $\lambda(r-u)^2/(3r)$ from $\lambda r/2$.
Above $2u$ it still gives an exponent strictly below one.
This is a result about the random stream only.

## A witness law

Set $T=r-4d$. Our parameters satisfy $0<d\le r/6$ and $r-2d<2u$.
For $r>2u$, the first follows from
$\sqrt{16u^2-3r^2}\le4u-r$, and the second from
$r-2d\le r/2+2u/3<2u$.
Choose $A>B$ with $A+B=r-2d$, $B>d$ and $A<u$ by splitting
just off the midpoint. Put $H=A-d$, $L=B-d$, so $H>L$ and
$H+L=T$. Below, lengths are in units of
$k$. Take integer counts for $dk,Bk$ by rounding down and let the
middle prefix have the remaining length $t-3\lfloor dk\rfloor-
\lfloor Bk\rfloor$. The four successive groups are

| Length | Points | Forms |
|---|---|---|
| $2d$ | repeated in adjacent pairs | separate |
| $H$ | separate | separate |
| $L$ | separate | separate |
| $2d$ | separate | repeated in adjacent pairs |

Use the notation $Q=(q^{k-1}-1)/(q-1)$ and
$\rho=\alpha/(1-q^{1-k})$. Generate the $Ak$ prefix point
representatives uniformly and independently conditioned on the
regular domain estimates [(1) of the prefix lemma](nonbinary-threshold.md#1-prefixes-below-saturation).
For each prefix position choose its form independently and uniformly
among forms avoiding all points so far, including its own. Choose the
$Bk$ suffix form representatives independently and uniformly from
the final prefix domain. Keep one form per prefix point, retaining
every middle prefix form. Apply [(4) and (5) of the split-list
estimate](suffix-enumerator.md#testing-many-sets-against-the-suffix)
to these retained forms and the suffix representatives. Their joint
law with the prefix points is exactly the one used there before
suffix point sampling, with effective length $(A+B)k+o(k)$
and prefix length $Ak+o(k)$. The hypotheses hold because
$u<A+B<2u$ and $(A+B)/2<A<\min(A+B,u)$.

Require two properties, which therefore hold with high probability.

1. Every terminal segment of $j$ suffix representatives has avoiding
   fraction $(1+O(k^{-3}))\alpha^j$.
2. Every subset of $j$ forms among the retained prefix forms and
   suffix representatives, up to the actual prefix representative
   count, has avoiding fraction at most $\alpha^j\exp(o(j))$
   uniformly. Indeed the multiplier in (5) is constant for linear
   sizes and $1+o(1)$ for small sizes.

Condition on both properties. Finally sample each suffix point
independently, uniformly among points avoiding its own and all
later forms. The resulting law $\nu$ is supported on independent
sequences.

## Overlap estimate

Fix a nonempty set of $\ell$ positions and prescribe their values.
In the first group let $sk$ pairs be touched and $ek$ of these
fully selected. In the last group use $gk,fk$ respectively.
In the two middle groups select $ck,bk$ positions respectively. Put
$w=\ell/k=s+e+c+b+g+f$. We bound the marginal log density relative
to the iid pair law in units of $\lambda k^2$, suppressing uniform
$o(w)$ errors. Rounding and replacing the actual normalized lengths
by their limits cost $o(w)$, since all resulting length errors multiply
selected counts. Independent uniform coordinates suffice for the
reference measure as in [the projection argument](nonbinary-threshold.md#3-two-bounds-on-projection-densities).

Each fully selected repeated pair costs one extra factor $Q$, giving
$u(e+f)$. The selected first-group forms cost at most
$$
 S(s,e)=d(s+e)-(s^2+e^2)/2.
$$
Indeed charge the largest $sk$ prefix indices among the first $dk$
representatives, then the largest $ek$ again. The last-group points
similarly cost $S(g,f)$ by counting remaining representative forms.
The selected middle suffix points cost $db+Lb-b^2/2$.

Each selected suffix representative form costs $A$ per normalized
unit. Each selected middle prefix form costs its prefix index in
units of $k$. Integrate unselected forms out, retaining constraints
of selected forms on unselected prefix point representatives.
These constraints factor over points after the regularity bounds on
the sampling denominators and removal of the conditioning indicators.
For fixed selected values the relevant subset estimates are necessary
for positive marginal density.

* If $c\ge b$, retain all selected middle prefix and last-group
  form tests wherever applicable, using property 2 since
  the number of these forms is at most the prefix representative
  count. The middle prefix charge reduces to $sc+c^2/2$
  since only selected earlier
  representatives remain to be charged. The last-group form charge
  reduces to $(s+c)g$. Middle suffix forms still cost $Ab$.
* If $c<b$, retain all selected suffix tests using property 2
  since $B<A$. Their charge reduces to $(s+c)(g+b)$.
  The selected middle prefix
  forms cost at most $Ac-c^2/2$ by taking the latest indices.

Put $h=s+g$, $T=H+L=r-4d$ and $E(h)=\min(h,2d-h)^2/8$.
The total is at most
$$
 u(e+f)+S(s,e)+S(g,f)+sg
 +(h/2+d+T/2)(c+b)+E(h). \tag{1}
$$
For $c\ge b$ the middle terms are
$hc+2db+c^2/2+Tb-b^2/2$. The first two sum to at most
$(h/2+d)(c+b)$ since $h\le2d$. The rest are below $T(c+b)/2$
by $(c-b)(T-c-b)/2$. For $c<b$ the middle terms are
$$
 sb+gc+d(b+c)+Hc+Lb-(b-c)^2/2.
$$
Subtracting $(h/2+d+T/2)(c+b)$ leaves
$(s-g-H+L)(b-c)/2-(b-c)^2/2\le (s-g)^2/8\le E(h)$,
using $H\ge L$ and $s,g\in[0,d]$.

## Balancing partial pairs

Subtract the first four terms in (1) from $\beta(s+e+g+f)$.
The difference is minimized at $e=s,f=g$, since $\beta<u$ and
$S$ is nondecreasing in its second variable. This leaves at least
$$
 F(h)=(2\beta-u-2d)h+h^2/4
$$
by $s^2+g^2-sg\ge h^2/4$. It suffices to show
$F(h)-(c+b)G(h)\ge E(h)$ where $G(h)=r/2-\beta-(2d-h)/2$.
Our choice of $d$ gives
$$
 u+2d\le 2\beta\le r/2+u-d. \tag{2}
$$
For $r\le2u$ the lower slack is $d(1-6d/r)\ge0$ and the
upper slack is $(u-3d)(u+d)/(2r)\ge0$. For $r>2u$ the
chosen $d$ solves $6d^2+(4u-3r)d+r^2/2-ru=0$, giving equality
on the right. The left follows from $d\le r/6$.
In both ranges $\beta<u$. Above $2u$ this uses
$2\beta=u+(r-2d)/2<2u$.

At $c+b=0$ the left side of the required inequality is at least
$h^2/4$ by (2). At $c+b=T$ it is at least $(2d-h)^2/4$ by expanding
the quadratic at $2d$, where $F(2d)=TG(2d)$ by the formula for
$\beta$ and $F'(2d)=2\beta-u-d\le T/2$ by (2).
Linear interpolation covers the entire range $0\le c+b\le T$.
Thus every marginal density is at most
$q^{\lambda\beta k\ell+o(k\ell)}$.

Partition the stream into $t$ successive blocks of equal size $M$
up to leftovers, and average the full witness density over all
choices of one index per block. This random variable has mean one.
For choices agreeing in $\ell>0$ blocks the expected product is the
second moment of the corresponding marginal density, bounded by
its supremum. Disjoint choices are independent. Hence the variance
is at most
$$
 \sum_{\ell=1}^t\binom t\ell M^{-\ell}
 q^{\lambda\beta k\ell+o(k\ell)}=o(1).
$$
A positive average supplies the required witness.
