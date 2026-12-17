# Wider saturation intervals and moving fields

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. [Fixed ratios](../targets/growing-flags.md#beyond-the-full-first-moment).
Use the iid [nonincident graph](fixed-ratio-overlap.md#statement),
base-$q$ logs, $\alpha=1-1/q$, $\lambda=-\log\alpha$, $u=1/\lambda$.
Write $r=t/k=u+\delta$ and
$$
 s_*=1-\frac{u}{2r}+\frac{\lambda\delta^2}{6r}.
$$

For each fixed prime power $q\ge4$ the iid threshold exponent is
$s_*$ throughout $0\le\delta\le a$, with $a$ as below. This holds
also at limiting ratios by the strict margins in the proof below
and continuity at zero. Moreover for
**moving** prime powers $q\to\infty$ with $u^2=o(k)$, uniformly for
$0\le\delta\le .45$, the threshold exponent is
$$
 s_*+o(1/u^2).
$$
Precisely, the probability of an independent $t$-set tends to zero
or one at $\lfloor q^{(s_*\mp\epsilon/u^2)k}\rfloor$, respectively,
for every fixed $\epsilon>0$. In particular
$$
 \frac1k\log R(k,t)\ge s_*-o(1/u^2).
$$
The improvement over the full moment for this field has order
$1/u^2$ for $\delta$ bounded away from zero. We do not optimize
over other fields here. The upper direction concerns iid lists only.

For clarity the full-moment rate $1-u/(2r)$ is valid to this
precision even for moving fields. The pattern bound below gives
negative log probability at least $(r-u/2)k^2-o(\lambda k^2)$
for a prescribed independent set. Conversely take a regular prefix
of length $b=\lfloor u(k-20\log_q k)\rfloor$ and insist that all
remaining forms equal one available form chosen after that prefix.
On the regular prefix each domain has size at least $k^{15}$,
since the projective order is at least $q^{k-2}$ and $q\le k$.
The variance bound and a union bound give relative errors at most
$k^{-5}$ per step with probability $1-o(1)$ for iid prefix points.
Choosing the prefix forms in their respective domains and forcing
the final forms therefore costs at most
$\lambda b^2/2+k(t-b)+O(t)=(r-u/2)k^2+o(\lambda k^2)$.
Position binomial factors change the log count from $t\log N$
by at most $O(t\log_q t)$ in the exponential range.

## Longer ends

Use the [end proof](ternary-ends.md) and
[middle proof](ternary-middle.md) with the following constants.
Take the last applicable row.

| Field | $a$ | $H$ | $\lambda$ at most | $s_*$ at most | Rank fraction $\rho$ | $C$ | $\gamma$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $q\ge4$ | .20 | .25 | .208 | .521 | .40 | 2 | .12 |
| $q\ge8$ | .30 | .39 | .065 | .511 | .36 | 4 | .18 |
| $q\ge32$ | .45 | .54 | .0092 | .503 | .35 | 6 | .26 |

Put $D=\lfloor Hk\rfloor$. For the absence proof take the stream
exponent at most $s_*$. The rank fraction lower bound on every
sublist of length $j\le D$ follows as before because
$(1-\rho)(1-\rho H)>s_*$ in each row. For minor size $m\le.014k$
the projected subspace in that proof has dimension at most $.042k$.
The cost for a projected group of size $n\ge3$ after choosing its
positions, in units of $k$, is at least
$$
 .958(n-1)-.521n\ge .353(n-2)
$$
up to $O(n/k)$. Hence the total excess over two per group is at
most $(m+.521\ell)/.35$ with high probability for a projected space
specified by $\ell\le2m$ stream labels and $m$ free vectors. Use
the same geometric sum over the total excess as in the end proof.
Projecting the greedy basis onto each prefix now gives
$$
 j/2-R_j\le 1+\tfrac12((m+.521\ell)/.35-\ell)\le1+2m .
$$
For larger $m$ use $(.5-\rho)D\le Cm$. Thus we may use $1+Cm$
throughout. For $L/k\ge u-\gamma-2H$ regular middle steps the
end losses are absorbed since
$$
 H(2-\rho+C\lambda)< (1-(\gamma+2H)\lambda)c_q/\lambda
 \le (L/k)c_q,
$$
where $c_q$ is the [two-minor coefficient](post-saturation.md#two-disjoint-minors).
Indeed $c_q/\lambda\ge .63,.83,.96$ respectively by
$1-q/(q-1)^2$ and the direct value
$1-\ln(10/9)/\ln(4/3)>.63$ at four.
All these counts use absolute error constants in base $q$ since
a projective $j$-space has between $q^j$ and $2q^j$ points and
the product $\prod_{i\ge1}(1-q^{-i})$ is bounded below.

## Paying for the middle

Call a step regular at available fraction $\alpha+k^{-5}$ or
less. All errors below in costs divided by $k^2$ are $o(\lambda)$.
Indeed $u^2\log_q k=o(k)$, by splitting at $q=k^{1/10}$ and
using $u\le q\ln q$ below that cutoff. We can afford
$O(uk\log_q k)$ additive errors, including masks, end descriptions,
integer choices, rounding and success factors polynomial in $k,q$
per step. Replacing $\lambda$ by $-\log(\alpha+k^{-5})$ in at most
$t^2$ tests also fits. In the [pattern estimate](fixed-ratio-overlap.md#1-the-cost-of-a-prescribed-pattern)
the variance loss becomes $O(k^{10})$ instead of $O(k^2)$.
In the [quadruple estimate](ternary-improvement.md#an-energy-witness-for-any-fixed-field)
a stalled point still gives a frequency of magnitude at least
$k^{-5}$, so the energy loss is polynomial. Its selection of
$\lfloor l k\rfloor$ independent pairs needs
$(1-y-\eta-2l)k\gg\log_q k$ with a sufficiently large multiplier,
which holds below with slack $\Omega(\lambda k)$.

Use $y=z_i/k$ and the preceding regular count $g_i$ as in the
middle proof. We need a saving over $r-u/2$ of $\lambda a^2/6$
to exclude exceptional patterns. Discard $G/k<u-\gamma$ since
$\gamma^2/2>a^2/6$. Thus $L/k\ge u-\gamma-2H$ as required above.
We have $g_i/k\ge uy-\gamma-o(1)$, since the remaining regular
steps cost their prescribed decay. For $y\le.5$ improve this to
$g_i/k\ge uy-.003-o(1)$ by discarding excess decay above
$.003\lambda k$ as in the middle proof. Indeed
$.003(u/2-\gamma)>a^2/6$ in each row.

Take the following parameters, again using the last applicable row.
Here $\theta\le\nu u-2$, where
$\nu=-\log((q^2-3q+3)/q^2)$, by the middle proof and
$\nu u-2\ge1-1/(q-1)$. Also $\nu\le3\lambda$.

| Field | $\theta$ | $B$ | $P$ | $V$ | $l_0$ |
|---|---:|---:|---:|---:|---:|
| $q\ge4$ | .74 | .030 | .068 | .115 | .023 |
| $q\ge8$ | .74 | .050 | .101 | .190 | .044 |
| $q\ge32$ | .96 | .091 | .151 | .240 | .044 |

Use the first applicable row below. For positive $\eta$,
exclude $|B_i|\ge q^{z_i-\eta k}$ via the quadruple estimate.
The last column bounds $l(\nu g_i/k-2y-\eta)$ from below
up to $o(\lambda)$.

| $y$ at most | $\eta$ | $l$ | Additional saving |
|---|---|---|---|
| $.05$ | $\theta y-B\lambda$ | $.42$ | $.42(B-.009)\lambda$ |
| $.5$ | $P\lambda$ | $.20$ | $.20(.05\theta-(.009+P)\lambda)$ |
| $.9$ | $P\lambda$ | $.036$ | $.036(.50\theta-(3\gamma+P)\lambda)$ |
| $1-V\lambda$ | $P\lambda$ | $l_0\lambda$ | $l_0\lambda(.90\theta-(3\gamma+P)\lambda)$ |

For all three parameter rows $P+2l_0<V$ and every saving exceeds
$\lambda a^2/6$ by $\Omega(\lambda)$, by substitution of the
upper bounds on $\lambda$. Thus a stall costs at least
$(1+\eta)k$ up to the stated errors, using the ordinary estimate
when $\eta\le0$.

As in the middle proof set $p=\delta/3$ and let $b_1,b_2$ be the
rank deficits divided by $k$. For $y\le.05$ the stall surplus in
units of $\lambda k$ is at least
$\theta(H-b_1)-B\ge p-\theta(b_1-p)$ because
$\theta(H-a/3)-B\ge a/3$. For the next three rows it is at
least $P>p$. For $y>1-V\lambda$ the form cost and avoidance of
the last basis give at least $H-b_2-V\ge p-(b_2-p)$ since
$H-V\ge2a/3$. The [joint optimization](ternary-middle.md#joint-optimization)
therefore applies verbatim with $.70$ replaced by $\theta\le1$.
The resulting cost is at least $r s_*-o(\lambda)$, proving absence
by the union bound since $r\epsilon/u^2\ge\epsilon\lambda$.
For fixed fields [adjacent repetitions](adjacent-witnesses.md)
give the other direction, including the boundary by the
[regular estimate](suffix-enumerator.md).

## Uniform subset estimates for moving fields

It remains to prove existence above the stated rate for $q\to\infty$.
We include the dependence on field size since fixed-field constants
in a second moment need not be uniform. Put
$$
 D=\lfloor\delta k/3\rfloor,\qquad n'=t-2D,\qquad
 a'=\lfloor 2n'/3\rfloor,\qquad m'=n'-a'.
$$
Use the [split-list law](suffix-enumerator.md) on $n'$ positions
with prefix and suffix lengths $a',m'$. We require the same prefix
and terminal segment estimates with relative errors $O(k^{-3})$,
and for every subset of $j\le a'$ representative forms the bound
$$
 \text{avoiding fraction}\ \le\
 \alpha^j q^{C j(\log_q k)/k}. \tag{1}
$$
For $j\le c_0 k$ we can use $\alpha^j/(1-q^{1-k})$ instead,
with an absolute $c_0>0$. These assertions hold with probability
$1-o(1)$ before the final conditioning.

Here are the uniform details. The prefix domains have sizes
at least $Q\alpha^{a'}/2\ge q^{k/4}$, with $Q$ the projective
order, on the usual regular event. The [prefix proof](nonbinary-threshold.md#1-prefixes-below-saturation)
works with tolerance $k^{-5}$ since $t\le k^2$. The product
errors are $1+o(1)$ as $t^2 k^{-5}=o(1)$, and the stall
sum uses $O(t k^{10}/(Q\alpha^{a'}))=o(1)$. Thus the retained
prefix forms are within $o(1)$ in total variation of iid forms.
For a fixed subset of $j$ iid forms, as long as the domain is at
least $q^{k/5}$, a stall has conditional probability at most
$q^{-k/6}$. Union over subsets and marked stall indices, at most
$k^{4j}$ choices, excludes more than $36j(\log_q k)/k$ stalls
on such paths with high probability. Smaller final domains
already satisfy (1). Each stall loses at most a factor
$1/\alpha$, proving (1) on the prefix alone.

For the Fourier step of the split-list proof take fixed
$\gamma_0=1/20$, $\delta_0=\gamma_0/2$ there. Use fixed nullity
cutoff $D_0$ with $3\gamma_0 D_0>2$, and fixed even moment
$H_0\ge4D_0$. The probability for a specified circuit of size
$w\in[4,H_0]$ is at most
$$
 (1+o(1)) Q^{-1}(q-1)^{w-2}
 (1+(q-1)^{1-w})^{a'}=q^{-k+o(k)}
$$
by [the circuit count](nonbinary-threshold.md#2-controlling-all-suffix-dependencies),
since $a'=O(q\ln q\cdot k)$. This is sufficient for (2) of the
split-list proof with absolute positive $\eta_0=\delta_0/(3H_0)$.
Its terminal segment variance estimate works unchanged since
$Q\alpha^{m'}\ge q^{k/4}$, and the numbers of segments and
the factors $q^2$ there are polynomial in $k$.

For (3) there use tuples of length $\lfloor c k\rfloor$ with
fixed $0<c<\min(\gamma_0,\eta_0/2)$. For a combined subset of size
$j>0$ use multiplier $q^{C'j(\log_q k)/k}$ in place of a constant.
The same moment calculation bounds failure by
$3 k^{-c C'j/2}$, summable over $\le k^{2j}$ choices for large
$C'$. The floor term $q^{2\gamma_0 k}$ in that calculation
is below $Q\alpha^j$. Combining with the prefix bound gives (1).
Finally for small subsets use the rank bound there, summing
$\binom tj j q^j q^{-k/4}$ up to $j=c_0 k$. This is $o(1)$
since $\binom tj\le(et/j)^j$, $t/k=O(q\ln q)$ and $c_0$
is sufficiently small.

## Overlaps when the field moves

Insert a duplicate of each of the first $D$ points immediately
after its occurrence, drawing a fresh form uniformly from the same
prefix domain. Do the dual insertion for each of the last $D$
forms, reading backwards. The resulting witness has length $t$.
For a marginal fixing $\ell>0$ positions let $p,z$ count touched
representatives in prefix and suffix, $l=p+z$, and let $e,f$
count fully selected pairs on these sides. Put $h=e+f$, so
$\ell=l+h$. A single selected copy uses the same conditional
domain as its representative. For each fully selected pair we
pay at most $q^k$ for the duplicated coordinate and the inverse
domain fraction for the extra coordinate. In log units the latter
is at most $\lambda i+O(k^{-3})$ at index $i\le D$ counted
from the corresponding end. Thus the total extra cost of full pairs is bounded
by
$$
 k h+\lambda\min(Dh,D(D+1))+o(1).
$$

If only the inserted copy of a prefix representative is selected,
use its prescribed form at the representative position. Its denominator
is identical, but this fresh form need not satisfy (1) together with
the canonical forms. Drop all its constraints on hidden earlier
points. There are at most $D$ per such substitution. Let $J$ count
these substitutions, so $J\le\min(p-e,2D-h)$. For a substituted
suffix point the canonical form stays the same and no such loss
occurs.

Use [(6) and its slack](suffix-enumerator.md#marginal-bounds-with-slack)
on the representative positions. The marginal log density relative
to iid, before adding the extra cost above, is at most
$$
 \lambda\{l(n'-1)/2-D_*+DJ\}
 +O(1+(a'-p)l(\log_q k)/k).                                  \tag{2}
$$
Indeed (1) is used at most $a'-p$ times on at most $l$ forms,
and the second error term can be omitted if $l\le c_0 k$.
All other sampling errors are $1+o(1)$ factors. The uniform
constants follow by using the same integration as in the split-list
proof after bounding the extra denominators. We show a combined
bound of $s_* k\ell+o(k\ell/u^2)$.

* If $z\ge a'-p$, then $D_*\ge(a'-m')(n'-l)/2$.
  The error term involving $a'-p$ is $O((n'-l)u\log_q k)$,
  absorbed by this slack after multiplication by $\lambda$.
  At full overlap
  $$
   \lambda\binom{n'}2+2Dk+\lambda D(D+1)=s_*kt+O(k)
  $$
  by substitution. Relative to this bound each missing representative
  saves $\lambda(n'-1)/2$ plus order $k$ from the slack, hence at
  least $s_* k$ since $q\to\infty$. Each missing duplicate saves
  at least $k-\lambda D\ge s_*k$ after the substitutions. The error $O(k)$ fits since $\ell\ge a'\asymp uk$.
* If $z<a'-p$ and $l\ge1000D$, then $D_*\ge n'l/100$ for
  large $k$. Indeed $2D_*\ge p(m'-z)+z(a'-m')$ and one may
  split at $z=m'/2$. This absorbs the error $O(1+ul\log_q k)$
  and the extra costs since $h\le2D\le l/500$ and
  $\lambda DJ=o(kl)$.
  Here $\lambda(n'-1)/2\le s_*k+O(1)$.
* For $l<1000D$ keep the actual suffix indices at the $f$ fully
  selected pairs. With $v=p-e$, $w=z-f$, the combined log cost
  is at most
  $$
   kh+\lambda\{p^2/2+pz+m'w+Df+Dh+DJ\}
          +O(1+ul\log_q k).
  $$
  Indeed in (6) of the split-list proof the term $a'z$ less
  $(a'-p)z$ is $pz$. The suffix points cost at most $m'$
  each on the $w$ singly touched representatives and $D$ on
  the others, before the extra copy charges. The braces are at most
  $2.5Dh+(m'+O(l+D))(v+w)$ since
  $e^2/2\le De/2$ and $ef\le Dh/2$ and $J\le v$.
  Now $2s_* k-k\ge(3-o(1))\lambda D$ by $\delta k\ge 3D$,
  and $s_*k-\lambda(m'+O(l+D))\ge k/8$.
  For $l>c_0k$ the error is $o(\lambda Dl)$ by $D>c_0k/1000$
  and $u^2\log_q k=o(k)$. Otherwise the error reduces to $O(1)$
  by small-subset independence, which fits the claimed bound.

Finally average the witness density over choices from $t$ equal
successive blocks as in [the adjacent proof](adjacent-witnesses.md#balancing-partial-pairs).
In the log variance bound the per-coincidence margin
$\epsilon k/u^2$ dominates $O(\log_q t)$ and the uniform
$o(k/u^2)$ errors. The sum over nonempty overlaps is therefore
$o(1)$, proving existence.
