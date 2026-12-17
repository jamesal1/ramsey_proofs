# Half-density bounds for all circulants

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026. Investigation
· [Integer driver](../../experiments/exchanges/ratio_hybrid/cyclic_diagonal.cpp)

Mathematical draft. The numerical bound uses the [general pair
implication](dense-contraction.md#the-graph-implication). The argument
using the group action below gives an additional restriction on the
size of a set with a smaller clique target. Its use as a way to
separate the two diagonal exponents remains open.

## Inputs and cost accounting

Use natural logs and integer scale $S=10^{14}$. Start from the
[eighteen planes](dense-envelope.md), the quartic supports and outer
estimates of the [joined calculation](joined-envelope.md) and the
intermediate estimates of the [fixed-ratio calculation](cross-density.md).
The initializer inserts thirteen inputs (five outer and eight intermediate estimates) and their reversals
before taking the lower convex hull. The auxiliary programs proposing
the parameters play no role in validating the bound. This argument
does not require the [separate moment improvement](diagonal-persistence.md).

For the desired first coefficient $a$, take $x$ just above $\exp(-a)$
and verify $-\log x\le a$ with directed rounding. Two applications
of the integer chain at density $1-x$ give planes whose **second**
coefficients straddle $a$. Their convex combination at $a$ gives
a density bound $b k+a\ell$ (up to a uniform sublinear term).
If the density is lower, keep the blue neighbors of a vertex of
maximum blue degree and reduce $\ell$ by one. The logarithmic cost
is at most $a$ per reduction up to negligible errors, as in the
[degree step](dense-transfer.md#a-degree-step). Reversing colors
gives a global plane $(a,b)$. Add both orientations to the hull.

Now use the half-density chain, ending at weight $w$. Write $u,v$
for the two rounded output coefficients. For a pair of disjoint sets
$X,Y$ with cross red density at least $1/2-o(1)$, no red $K_k$ in
the union and no blue $K_t,K_\ell$ in the respective sets, the
pre-division estimate gives
$$
 w\log |X|+\log |Y|\le (1+w)u k+b\ell+C t+o(k)
 \quad (2\le t,\ell\le k),
$$
where $(1+w)(v-1/S)-b\le C\le (1+w)v-b$. Indeed the last row
starts at the new plane and its column coefficient stays fixed
through all accepted increments. The interval follows from rounding
the last division upwards. Put $D=u+v$. A balanced random partition
has expected cross density equal to the original density. Apply the
estimate to a split attaining the mean or better in the denser color
with $t=\ell=k$. Thus $\log n\le Dk+o(k)$ for every avoiding order.
This argument has no primality, transitivity or multiplier hypothesis.

## Additional restriction from translations

In any vertex-transitive coloring of avoiding order $n$, choose red
to be the denser color. If $X,Y$ are arbitrary nonempty sets with
respective blue targets $t,\ell$, the same pair estimate applies.
Indeed a uniform automorphism applied to $Y$ gives expected cross
density $d/n\ge1/2-1/(2n)$, where $d$ is the red degree. Count
ordered pairs with repetitions and count loops as nonedges. Select a
translate attaining the mean. Assign each vertex independently to
the left or right, keeping rows on the left and columns on the right.
When both sets grow, their sizes are asymptotically halved and the
cross density drops by at most $o(1)$ for some assignment. To see
this, the variance of the retained edge count divided by
$|X|^2|Y|^2$ is $O(1/|X|+1/|Y|)$ by counting pairs sharing an endpoint.
If a set remains bounded, keep a single vertex on that side with
at least the mean relative red degree and keep only its red neighbors
on the other side. This loses $O(1)$ in the weighted logs on any
such subsequence. These alternatives suffice by subsequence extraction.

In particular set $Y$ equal to the full graph and $\ell=k$.
Every subset $X$ without a blue $K_{k-j}$ satisfies
$$
 \log |X|\le Dk-\frac{C}{w}j+\frac{Dk-\log n}{w}+o(k).
$$
This case needs only regularity. At $\log n=Dk-o(k)$ it gives a loss
of at least $.6842j-o(k)$ in the optimized calculation for the common
blue neighborhood of any
blue $j$-clique, since such a neighborhood has the smaller blue
target. The bound extends to subexponential sets directly because
the right side is then positive and linear in $k$ even at $j=k$
for the parameters below.

## Control calculation

Keeping $a=1.06$ but using 8,500 rows at the outer threshold with
seed perturbations $\pm.00019$ and 10,000 rows at half density gives
$b=.31874201679249$ and
$$
 (u,v,w)=(.76021379867147,.46837515332151,.69429008783630).
$$
The sum $1.22858895199298$ lies below the directed lower bound
$1.22858895448070$ for $\log(3.41640543)$. The earlier log rate was
$1.22859262853849$. This comparison fixes the old starting slope
to measure the effect of refining the calculation.

## Changing the off-diagonal input

The improved comparison at $a=1.056$ gives
$$
 \boxed{\limsup_{k\to\infty} \frac{\log R(k,k)}{k}
 \le 1.22857336683692<\log(3.41635219).}
$$
In particular the same eventual upper base holds for every circulant,
including composite orders and disconnected color classes. Under the
one-plus-maximum convention this follows immediately from
$R_{\rm circ}(k,k)\le R(k,k)$.

A floating-point trial varied $a$ from $1.048$ to $1.072$ in steps
of $.002$ and optimized the starting tangents on coarser grids.
After adjusting the seed to straddle the desired coefficient, a
near-zero initial slope in the outer calculation performed better
than linear interpolation of the two old controls. Only the two
fixed controls in the driver are needed for the proof.

The outer estimates each use 10,000 rows, at seeds $.181317\pm.0001$.
The result is $(1.056,.32048081000443)$. The final half-density
estimate also uses 10,000 rows. Its rounded outputs give
$$
 u=.75902835450063,\quad v=.46954501233629,\quad
 w=.69437240338313,\quad C/w\ge .68421973386262.
$$
The two coefficients sum to the displayed log rate. The directed
lower log of the proposed base is $1.22857337072870$, leaving a
strict gap to absorb the uniform sublinear error. No claim is made
that the controls are optimal.

## Replay and limits

The [arithmetic replay](../../experiments/README.md) builds the prior planes and runs this driver. The intermediate outputs are read as constants, so the earlier graph arguments are also needed. The original GCC and Clang runs `cycdiag16c` and `cycdiag16d`
passed with identical output and undefined-behavior checks enabled.
The source SHA-256 is
`ef68dd7482ae705647dfdf07828c976bbcf95ebf6bf08a138bbac788b437e1f0`.
The earlier control runs `cycdiag16a` and `cycdiag16b`
also agreed. Pass `control` to the compiled driver to reproduce the earlier parameters. These are arithmetic checks. The graph
implications remain research drafts requiring independent review.
Neither additional multiplier symmetry nor a case enumeration enters
the result.
