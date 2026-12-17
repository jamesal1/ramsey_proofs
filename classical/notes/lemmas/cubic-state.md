# A cubic triangle excess in a clean graph

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Four targets · [Static tests](predicted-triangles.md#a-static-triangle-estimate) · [Selection](shared-clock.md#a-controlled-experiment)

**Mathematical draft.** The static density tests of the shared clock,
even together with its active link caps, allow a positive triangle
excess of order $e^3$. This can occur in a simple graph where one
centered selection really charges the edge potential at that order.
We do not require an independence bound, the caps at inactive ranks,
or a low risk of a future alarm. We test the static estimates alone.

## Parameters and tests

Take $L=\log t$, $H=t^{6/13}L$, $A=t/H^2$ and $p=H/t$.
Use $q=(H-f)/t$ with $0\le f\le20L$, $u=H$ and no roots.
Let $s_*=\lfloor c_0 A\rfloor$ for the fixed small monitor constant
$0<c_0<1$. This rank is active since $1000s_*^2L\le H$. Set
$$
 e=1000L/s_*,\quad a=L/(100A),\quad
 T_0=A^6/L^3,\quad T_0\le M\le t^{.48},\qquad
 y=A^{-1}(T_0/M)^{1/3}.
$$
Thus $a=\Theta(e)$, $a=o(1)$, $y\gg t^{-.27}$ and $My^3a^3=10^{-6}$.
Use reference order $n=\lceil te^H/(H-20L)\rceil$ and round $yn$
down to an even integer $N$, changing $y=N/n$ negligibly.

Split $N$ vertices equally between signs $s_x=\pm1$. Include each
unordered pair of distinct vertices independently with probability
$$
 q(1-\delta+a s_xs_z),\qquad \delta=t^{-4}.
$$
The following properties hold simultaneously with probability
tending to one.

* All degrees divided by $qN$ are $1-\delta+O(t^{-6})$, giving
  cleanliness even including the closed vertex. Every set of
  size at least $Nt^{-6}$ has normalized internal density at least
  $1-2\delta$. Its expected density is at least
  $1-\delta-O(t^6/N)$ by the square of the sum of the signs.
  Hoeffding bounds for vertices and sets have exponents at least
  $Nt^{-O(1)}$ and $N^2t^{-O(1)}$ respectively, enough for both
  union bounds.
* For every probability law of largest atom at most
  $2t^{50}\exp(-.6H)$, at most $Nt^{-40}$ centers see normalized
  degree above $1+e$. Indeed, take $B$ of $\lceil Nt^{-40}\rceil$
  centers and $S$ of $\lfloor\exp(.6H)/(2t^{50})\rfloor$ vertices.
  Even if they overlap, the sum from $B$ to $S$ uses independent
  edge bits with weights at most two. The probability of crossing
  $q(1+e)|B||S|$ is at most $\exp(-\Omega(q^2e^2|B||S|))$.
  This beats $4^N$ choices. Mixtures of uniform laws on the sets
  $S$ cover every stated law by the coordinate cap.
  The same argument works with the Light cutoff $\exp(-20s_*^2L)$,
  since then $|S|=\lfloor\exp(20s_*^2L)\rfloor$ still beats every
  polynomial in $t$.
* Every set of $s\le s_*$ vertices has at most $np^s$ common
  neighbors. Its expected count is at most
  $ynp^s\exp(a s_*)=o(np^s)$ since $y\le1/A$ and
  $a s_*\le L/100$. The common-neighbor indicators outside the
  set are independent, $np^{s_*}=\exp((1-o(1))H)$, and the
  resulting Chernoff exponent dominates $O(s_*\log N)$.

## Clique counts and the edge cost

As in the shared clock, $X_j$ counts ordered cliques divided by
$N^jq^{\binom j2}$. For $2\le j\le d+2$, $d=O(\log L)$, we have
simultaneously
$$
 X_j=\mathbb E_{s_1,\ldots,s_j}
 \prod_{l<h}(1-\delta+a s_ls_h)+O(t^{-6})
$$
with independent fair signs on the right. Repeated vertices in
the sampling formula cost at most $2^{O(j^2)}j^2/N$. For the
random edge error, disjoint edge sets have zero covariance, giving
variance at most $j^4q^{-2\binom j2}/N^2$ by counting pairs sharing
two or more vertices. In the expansion only even-degree subgraphs
survive, so $|X_j-1|\le 2^{O(j^2)}a^3$ and
$$
 X_3-X_2=a^3+O(\delta),\qquad X_3-1=(1+o(1))a^3.
$$
Consequently $\sum_{j=3}^{d+2}M y^j |X_j-1|=O(1)$, including
at $M=T_0$. The terms above rank three sum to $o(1)$ because
$y\le1/A$ beats $\exp(O(d^2))$.

Write $D_2=y^2(X_2-1)$ and let the next reference size be
$ne^{-q}$. For a uniform pivot remove its closed neighborhood.
Ordinary flags to make the deletion probability $q$ have probability
$O(q\delta)$ per vertex. Even allowing another $2q^4N$ forced
deletions, the expected change they cause in either normalized
count (edges or squared order, relative to the old actual size)
is $O(q\delta+q^4)$ by the degree bound.
For just the closed neighborhood the joint survival probability of
two adjacent vertices $x,z$ is
$$
 1-2q+q^2 w(x,z)+O(q\delta+1/N),
$$
where $w$ denotes open codegree divided by $q^2N$. Integrating $w$
against normalized edges gives $X_3$. The squared surviving fraction
is $(1-q)^2+O(q\delta+1/N)$.
Thus, before any subsequent trim,
$$
 \mathbb E D_2'=e^{2q}y^2
 \big[(1-q)^2(X_2-1)+q^2(X_3-X_2)+O(q\delta+q^4+1/N)\big].
$$
In particular the loss of edge credit is
$\mathbb E D_2'-D_2=(1+o(1))q^2y^2 a^3$.

For a clock release of order $q/(HM)$ times one plus the weighted
clique deviations, the ratio of the loss to the release is
$$
 \Theta(qH M y^2 a^3)=\Theta((M/T_0)^{1/3}).
$$
Increasing that weight scale by an unbounded factor therefore
requires more information, cancellation with a different term,
or a change of selection. The two signs themselves already
predict the cubic contribution. A more accurate estimate of the
unpredictable residual alone cannot remove it.
