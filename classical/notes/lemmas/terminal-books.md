# A terminal independence bound with constant loss

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Near copies](near-copy-count.md) · [Terminal thinning](../targets/degree-cycle.md) · [Signed book estimate](book-signed.md#results)

**Mathematical draft outside Lean.** Let $L=\log t$ and
$t^{-1}\le p\le t^{-.49}$, $D=pn$ with $1.4L\le\log D\le11L$.
Suppose every closed degree is at most $D$, every edge
codegree at most $Dt^{-.1}$, and each vertex belongs to at
most $C pD^2$ triangles, with $C$ fixed. Then
$$
                    p\alpha(G)\ge\log D-O_C(1).              \tag{1}
$$
In particular this supplies an additive-constant finish for
the output of the [ten-hit procedure](../targets/degree-cycle.md).
The range of $\log D$ there extends up to $K L^9$ with the
stronger initial caps in that note.

**Proof flow.** Use many simultaneous hits to maintain the
edge caps and also the original codegree ratios of arbitrary
pairs up to small additive error. Count the two pages of
each book according to their initial common degree. For close
pairs use a population estimate in addition to the survival
bound. Finish from a squared codegree bound, which only needs
to hold on average over edges of one surviving graph.

## Keeping the pair ratios

Assume $\alpha\le12L/p$, since otherwise (1) already holds.
Set $\epsilon=t^{-1/100000}$, $r=p(1+10\epsilon)$, and
$B_j=n(1-r)^j$, $D_j=pB_j$. Stop after
$$
 m=\left\lfloor\frac{\log(Dp/t^{.08})}{-\log(1-r)}\right\rfloor
$$
selections, so $D_m=(1+O(r))t^{.08}/p$ and
$.3L\le mr\le11L$ eventually. At each step choose a uniform
vertex, remove its closed neighborhood and use ordinary flags
for marginal deletion probability $r$. Freeze at failure of
any of the following tests, applied even after the final move.

1. The surviving order $n_j$ satisfies $|n_j/B_j-1|\le\epsilon$.
2. Each original closed neighborhood has remaining size at most
   $(1+\epsilon)D_j$.
3. Each original edge link has remaining size at most $D_jt^{-.03}$.
4. Each original common neighborhood of distinct $z,w$ has
   remaining size at most $D_j(c_{zw}/D+\epsilon)$, using
   the initial open codegree $c_{zw}$.

All tests hold initially. The first two guarantee legality.
Before failure a fixed surviving edge is hit at both ends with
probability at most $4rt^{-.03}$, counting both closed centers
and the independent flags as in the ten-hit proof.

Here are the parameter checks to apply that proof at the smaller
orders. For any law $\nu$ on surviving vertices with largest
atom at most $p t^{-.04}$ put $F=\nu(\text{deleted set})$.
Take 100 independent draws biased by $F/r$. The intersection
mass $Z$ satisfies, by Jensen and the weighted independent-set
bound in [the hit calculation](../targets/degree-cycle.md#weighted-ten-hit-estimate),
$$
 (\mathbb EF^2/r)^{200}\le(\mathbb E Z)^2
 \le (12L/p)\big(p t^{-.04}+(4t^{-.03})^{100}\big).
$$
Thus $\mathbb E F^2\le r t^{-.00015}$ eventually. This also
bounds the second moment up to absolute factors for weights
of mass at most two and maximum atom $p t^{-.05}$, by dividing
by four and completing with uniform mass. Every mark in tests
2–4, divided by its moving scale $D_j$ or $D_jt^{-.03}$,
meets these conditions, since $D_jt^{-.03}\ge t^{.05}/p$.
Its normalized size is a martingale before stopping with
upward increments $O(r)$ and total conditional variance at most
$O(L t^{-.00015})$. The probability of upward deviation
$\epsilon$ is smaller than every inverse power of $t$ by the
one-sided exponential bound (take tilt $t^{.00005}$, using
$e^x\le1+x+2x^2$ for $x\le1$).
For test 1 truncate the deleted fraction at $4r$ to get both
tails. Given the pivot, it has mean at most $3r$, and the
probability of a truncation is at most $\exp(-\Omega(r n_j))$
by independent flags. The total bias is negligible.
There are at most $O(n^2)=O(t^{24})$ tests, so with probability
$1-o(1)$ all pass.

## Two pages

Count a book by an unordered edge and two ordered distinct
common neighbors $z,w$. Up to failure, joint deletion at any
one of the five prescribed edges costs at most $4rt^{-.03}$.
For the pair $z,w$ it costs at most
$r(c_{zw}/D+O(\epsilon))$ by test 4, including flags and
closed-center terms. Bonferroni therefore bounds the probability
of survival through all $m$ steps with no failure by
$$
 O(1)\exp[-(4-c_{zw}/D)mr].
$$
For a triangle the bound is $O(e^{-3mr})$. These are bounds
on paths killed at the first failure, obtained by multiplying
the one-step bounds. Set $b=(1-r)^m$, so $b\sim e^{-mr}$.

* For $c_{zw}<D/L^2$ use $O(b^4)$. Initially there are at most
  $O_C(npD^2\cdot Dt^{-.1})$ books, by counting a triangle
  then the other page. This contribution is $O_C(B_mD_m^2)$
  because $pD_m t^{-.1}=o(1)$.
* For the other pairs use
  $O(b^3)\exp[-.3L(1-c_{zw}/D)]$. For a fixed ordered pair
  the edge has both ends in the neighborhood of $z$, giving
  at most $CpD^2$ choices. The [near-copy estimate](near-copy-count.md)
  bounds the weighted number of ordered pairs by $O_C(n/p)$.
  This contributes $O_C(B_mD_m^2)$ as well.

The diagonal in the squared codegrees costs only the triangle
count with a constant factor. Its expected contribution on
successful paths is $O_C(npD^2 b^3)$. Thus some successful
path has final graph $J$ with
$$
 \sum_{ij\in E^\to(J)} c_{ij}(J)^2=O_C(B_mD_m^2).
$$
Use [(2) of the signed comparison](book-signed.md#results) at
mean degree ceiling $V=(1+\epsilon)D_m$ and order
$n_m=(1+O(\epsilon))B_m$. Its parameter $C_2$ is $O_C(V)$.
Consequently $p\alpha(J)\ge \log D_m-O_C(1)$ since
$\epsilon L=o(1)$. The selected vertices and $J$ are
anticomplete and $pm=\log(D/D_m)+o(1)$, proving (1).
