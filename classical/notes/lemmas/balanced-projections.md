# Projecting with small known domains

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft.
[Projection cost](slow-projection-cost.md) (PC) ·
[Slow incident geometry](slow-incident-geometry.md) (SI) ·
[Shared domains](hybrid-slow-rows.md).

Use natural logs and the hypotheses, notation and external
[fixed-dimensional input](sparse-pair-input.md) of PC §1. For this
geometric estimate alone allow $2\le d\le\sigma=\log q$. Write
$x=\log(|U|/|S|)$ and $y=\log(|V|/|T|)$ for the gaps between
known domains and hidden supports. The cap, coverage, pointwise and
failure guarantees of PC (2) hold for a description of cost
$$
 O\left(qP(x+y+Y)(1+x/\sigma)(1+y/\sigma)\right). \tag{1}
$$
There is also a second bound. Put $a=1+\max(x,y)/\sigma$ and
$b=1+\min(x,y)/\sigma$. The cost is at most
$$
 O\left(qP\sigma ab(1+\log(a/b))\right)
 \le O\left(qP\sigma a^2\right).                             \tag{2}
$$
In particular for $x,y=O(\sigma)$ there is no dimension factor.
For arbitrary domains it is $O(qP d^2\sigma)$, dropping to
$O(qP d\sigma\log(d+2))$ if just one gap is $O(\sigma)$.
The two new projections preceding PC have only **one child each**.
They use knowledge of the domains to avoid a first lift.

## Reducing one side

At a node in dimension $j$ let $s=\log_q|S|$, $z=\log_q|T|$
in the current orientation. Mixing and the product hypothesis give
$s+z=j+1+O(K/\sigma)$ and $s,z\ge1-o(1)$. Set
$$
 m=\max(0,\lfloor z-x/\sigma-5/4\rfloor).
$$
If $m=0$, the second side already satisfies $z\le x/\sigma+9/4$.
Otherwise $j-m\ge s+1/4+x/\sigma-o(1)>1$, so the child has
projective dimension at least two.

Choose a uniform vector $m$-space as center. On the first side
keep singleton fibers in the projection of the **whole known domain**
$U$, excluding the center. As in SI §1, for any fixed point of $S$
the probability of loss is at most
$$
 O(q^{m-j-1}+|U|q^{m-j})
 =O(q^{-1/4}).
$$
Indeed $|U|q^{m-j}=q^{s+x/\sigma+m-j}$ and
$s+z-j\le1+O(1/\sigma)$ by the upper mixing bound.
On the second side cut $T,V$ by the orthogonal space. Their expected
cut sizes are their original sizes times $(1+o(1/Y))q^{-m}$,
both at least $(1-o(1))q^{5/4}$, with variances at most their
means by pair counting. The expected new incidence count is at
most $q^{-m}e(S,T)$ by incidence preservation against the cut.

Take $\epsilon=1/Y$. Choose a center losing at most $\epsilon$
of $S$, with relative cut errors at most $\epsilon$ from the
$q^{-m}$ prediction and new incidence count at most
$(1+\epsilon)q^{-m}e(S,T)$. The first two requirements together
fail with probability $o(\epsilon)$ and the last succeeds with
probability at least $\epsilon/(1+\epsilon)$ by Markov.
Describe the center by a basis. Both new domains are now known,
the first by projecting only its singleton fibers, the second by
the cut. Both gaps increase by at most $O(\epsilon)$. The first
log size is at most $s$, and the second is at most
$x/\sigma+9/4+o(1)$. The incidence density increases by a factor
at most $1+O(\epsilon)$ and the log product deficit increases by
at most $O(\epsilon)$.

## Reversing and returning

Repeat once with the sides exchanged and the updated gaps.
Thus the two log sizes in base $q$, in their original order, are
$O(1+y/\sigma)$ and $O(1+x/\sigma)$ respectively. Now invoke PC §1.
Its proof bounds the node count by the product of the two current
$f$ values up to an absolute factor, with $f(v)=\max(1,v-4)$.
Indeed until dimension drops below twelve the sum of child products
is bounded by the parent product, every leaf has product at least
one, and each remaining continuation has bounded size. The depth
is $O(1+\log d)=O(Y)$ also in the enlarged dimension range. The two
extra steps therefore preserve all scale and depth estimates of PC.
The resulting number of calls, including the two new steps, is
$O((1+x/\sigma)(1+y/\sigma))$.

At each new step in reverse order, lift the child's first cap through
the singleton fibers. This gives size $O(q^{j+1}/|T|)$ and at least
$.9$ coverage of $S$ because both the projection and the child lose
only $O(\epsilon)$ fractions. Use both fresh SI validations at this
node with the PC coverage target $1-\epsilon$. This restores the
pointwise guarantee over the parent domains, including points outside
the singleton fibers or cut. Each new step costs at most
$O(qK(x+y+Y)+d^2\sigma)$ nats, absorbed in (1). All failure bounds
are preserved by a union bound over polynomially many calls.

## Charging each node at its own dimension

After the two single-child steps, charge every node of the PC tree
at dimension $j$ only $O(qP j\sigma)$ nats. Indeed each domain
contains at most $2q^j$ points, so its gap in this node is at most
$j\sigma+\log 2$, independently of the original gaps. This bounds
the cost of the two validations at an internal node or the fixed
input and validations at a leaf. The basis and size costs
$O(j^2\sigma)$ also fit. The single-child steps themselves cost
$O(qP\sigma a)$ including their centers, since $d\le\sigma$.

Stop counting at the first nodes with $j<12$, absorbing each of
their bounded continuations into its cost. At a node let
$F=f(s)f(z)$ and $M=\max(f(s),f(z))$, so $j=O(M)$ and $M\le F$.
Initially $F=O(ab)$ and $M=O(a)$ by the two projections.
At every split the larger $f$ value is at least halved in each
child while the other never increases. Hence $F$ is at least
halved at every step on a path, and $M$ is at least halved in
every two steps. The latter holds because after one step at most
one side can exceed half of the previous maximum, and that side
must be split next if it does.

At depth $i$ there are at most $2^i$ nodes, each of dimension
$$
 O\left(\min(ab\,2^{-i},a\,2^{-i/2})\right).
$$
Since $F\ge1$, the depth is at most $\log_2(ab)+O(1)$. Thus the
sum of dimensions through depth $\lfloor 2\log_2 b\rfloor$ is
$O(ab)$ by geometric summation, and the remaining $O(1+\log(a/b))$
levels cost $O(ab)$ each in dimension. This proves (2).

## Application to shared domains

In the [coarse band tree](hybrid-slow-rows.md#one-node) each
sparse-pair call at width $G$ has gaps $O(G+\sigma)$. By (2) it
costs $O(qP\sigma(1+G/\sigma)^2)$. At depth $i$ each width is
$O(\sigma(1+d/2^i))$ by balanced splitting of the ordered bands,
so the entire coarse tree costs $O(qP d^2\sigma)$ for these calls,
including both passes and orientations. This includes the full
initial domains.

For the fine calls inside each band the initial gaps are $O(\sigma)$,
and subsequent in-band calls have gaps $O(G+K)$ at interval width
$G\le O(\sigma)$. In these calls (1) omits the $d^2$ factor in
PC (2), so their combined cost is $O(qP d\sigma Y)$ by the SI
bisection. Fresh validation into the full domains at band roots,
as in PC §4, still costs $O(qK d^2\sigma)$. These conclusions
bound the geometric costs alone. A smaller overall Ramsey divisor
also requires separate exposure, high-rank and scan estimates.
