# A fixed exponential saving from a constant times the square

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Target · [Weighted clique count](sparse-clique-moment.md) · [Transfer](sparse-threshold.md) · Local checks

Mathematical draft, outside Lean. Let $B=1-1/e$, $Q=\binom{t+k-2}{k-1}$.
For sufficiently large $k$ we obtain
$$
 t\ge 10^9 k^2\quad\Longrightarrow\quad
 R(k,t)\le Q B^k\exp(-k/20000). \tag{1}
$$
The constants are deliberately loose. In particular the [transfer proof](sparse-threshold.md#transfer-proof)
now applies with $\sigma=2,\lambda=0$. If $2a+e^{-a}=e$ with $a>1$ and
$\tau=2-1/(a+1)=1.547521484\ldots$, then for some $K_0,c>0$ and all
sufficiently large $k$,
$$
 t\ge K_0 k^\tau\quad\Longrightarrow\quad
 R(k,t)\le Q B^k\exp[-c\min\{k,t^a/k^{2a-1}\}]. \tag{2}
$$
There is no logarithmic factor in the threshold. For every fixed
$\gamma>0$, (2) gives the additional factor
$\exp(-c\min(1,\gamma^a)k)$ throughout $t\ge\gamma k^2$.
At $t\ge k^{1.88}$ it gives $\exp(-c k^{1-.12a})$, with
$1-.12a= .854794038\ldots$. The *linear* extra saving at this
power requires more than the unweighted argument below. The
[subsequent weighted selection proof](compensated-drift.md) gives that
saving by compensating the change in survivor degrees.

## Keeping the density bounded on exponentially small subsets

It suffices to work in $k^{1.88}\le t\le k^3$. Above this use the
[direct half product](uniform-sparse.md#inductive-estimate), which saves
$\exp(-\omega(k))$ relative to $Q$. Set
$$
 q=\frac{k}{Bt},\quad g=(e/q)^k,\quad M=g\exp(k^{1/4}),\quad
 n=\left\lceil Q B^k e^{-k/20000}\right\rceil .
$$
Suppose a blue graph on $n$ vertices contains no $K_k$ and has
independence number below $t$. Then
$\log(M/n)=k/20000+o(k)$ by Stirling. For every $1\le i\le .3k$
each blue $i$-clique has at most $M q^i$ common neighbors. Indeed the
[finite powered bound](powered-excess.md#result) at $(k-i,t)$ gives a
strict bound before rounding. The shift and polynomial prefactor cost
at most $20k^2/t+10\log k<k^{1/4}$ in log order. The function
$u\log((e-1)t/u)$ is concave with derivative $-\log q$ at $u=k$.

For an induced set $S$ of size at least $M e^{-Dk}$ let $p_o$ denote
its ordered blue density with no loops, using denominator $|S|^2$.
For constants $0<\alpha\le .3$, $\beta>0$, $\alpha+\beta<1$, we claim
$$
 \log(p_o/q)\le D(1/\alpha+1/\beta)
 +\frac{\alpha}{\beta}\left(1+\tfrac12\log(4/\alpha)\right)+o(1). \tag{3}
$$
It suffices to consider $p_o\ge q$. Take $r=\lfloor\alpha k\rfloor$,
$l=\lfloor\beta k\rfloor$ and apply the [center sampling inequality](sparse-clique-moment.md#sampling-centers)
with centers and uniform law both on $S$. Its atom loss is at most
$q^l/2$ for large $k$, since
$\log D_r(t)\le r\log(1/q)+O(k)$ and
$\log |S|\ge k\log(1/q)-O(k)$. Its ordered clique probability satisfies
$C_r\le e^{Dk(r-1)}q^{\binom r2}$ by exposing vertices successively.
Further,
$$
 \log(q^{\binom r2}/c_r(t))
 =\sum_{i=1}^{r-1} i\log(3q(t+r)/i)
 \le r^2\left(1+\tfrac12\log(5.0/\alpha)\right)
$$
eventually, since $3q(t+r)/k\to 3/B<5$ and
$\sum_{i<r}i\log(r/i)\le r^2$.
In fact the same bound holds with 4 in place of 5. To see the slack,
$\log(r/i)\le r/i-1$ gives $\sum_{i<r}i\log(r/i)\le r(r-1)/2$.
This absorbs $\frac12\log(5/4)$ in the parentheses.
Substitute these bounds and $H_r/|S|\le e^{Dk}q^r$ into the sampling
inequality, then divide the log by $rl$. This gives (3), including
rounding errors since $r,l$ are linear in $k$.

In the rest of the proof **include a loop at each vertex**, so a
pivot deletes exactly its neighborhood. This changes densities by
$1/|S|$. Two consequences of (3) will suffice.

* The starting density is at most $1.1q$ using $D=.0001$,
  $\alpha=.005,\beta=.5$. The limiting upper bound on the log ratio
  is at most $.0652$ by $\log 800<7$.
* Every subset of order at least $M e^{-2.5k}$ has density at most
  $Lq$, where $L=e^{15}$. Use $\alpha=.3,\beta=.6$ and
  $\log(4/.3)<3$, giving at most $13.75$ before the vanishing error.

The second estimate permits an absolute factor throughout the process.
It uses the clique count on **both** sides of the moment inequality.

## One pivot and the exact sign of the drift

At a current graph of order $N$ write $d_v=|N[v]|/N$, $p=\mathbb E_v d_v$,
$V=\mathbb E_v(d_v-p)^2$ with a uniform vertex $v$. Let $T$ be the
probability that three independent uniform vertices are pairwise
adjacent in the looped graph. If $p_v'$ is the density outside $N[v]$,
$$
 \mathbb E_v (1-d_v)^2(p_v'-p)=T-p^3-(2+p)V . \tag{4}
$$
Indeed the unnormalized surviving edge density averages to
$p-2\mathbb E d_v^2+T$ by inclusion-exclusion. Subtract
$p\mathbb E(1-d_v)^2$. Empty survivors contribute zero to this identity.

Run until the first time $p\ge1.4q$, or the number of pivots reaches
$J=\lceil (1-e^{-3})t\rceil$. Use the following two operations.

1. If $d_v>p+q/k^{7/8}$ for some $v$, trim that vertex alone, without adding it
   to the independent set. Its density change is
   $[-2N(d_v-p)+1-p]/(N-1)^2\le -q/(k^{7/8}N)$ for the orders below.
2. Otherwise select a pivot minimizing $p_v'$, add it to the independent
   set, and retain the graph outside its closed neighborhood. Write
   $\Delta p$ for the change. Equation (4) gives
   $$
   \Delta p\le\frac{T-p^3-(2+p)V}{(1-p)^2+V}. \tag{5}
   $$

Throughout any prefix with $N\ge M e^{-2.45k}$, neighborhoods of relative
order at least $q^3$ have density at most $Lq$ by the second application
of (3), as $\log(1/q)=O(\log k)$. On pivot steps the smaller neighborhoods
contribute at most $q^6$ to $T$. Thus
$$
 T\le Lq\,\mathbb E d_v^2+q^6\le 2.25 L q^3+q^6,\qquad
 \Delta p\le 4Lq^3. \tag{6}
$$
Here we used $d_v\le p+q/k^{7/8}\le1.5q$ before a pivot. The log order
lost to trims is $o(k)$. Indeed the sum of all density drops is
at most $1.1q+4Ltq^3$ by nonnegativity and (6). Each trim costs
$\log(N/(N-1))\le 2/N$, so the total cost is bounded by
$2k^{7/8}(1.1+4Ltq^2)=O(k^{.995})$ since $tq^2=O(k^{.12})$.
The log loss from all pivots is at most
$$
 -t\log(1-(1.4+k^{-7/8})q)\le (1.4/B+o(1))k.
$$
Together with $\log(M/n)$ the loss from $M$ is below $2.4k$ for large
$k$. This also applies through the first supposed crossing below
$M e^{-2.45k}$, so such a crossing cannot occur.

If we reach $J$ pivots the survivors have independence number below
$t-J$. The finite powered bound at $(k,t-J)$ puts their log order
below $\log M-3k+o(k)$ since $t-J\le e^{-3}t$ and $k^2/t=o(k)$.
This contradicts the order just proved. Hence $p$ must reach $1.4q$.
The statistic $(p-1.1q)_+$ has increased by at least $.3q$.
Its positive changes arise only from pivots starting at $p\ge1.09q$,
since a single pivot increases density by at most $4Lq^3=o(q)$.
Thus (6) gives
$$
 .3 q\le 4L t q^3. \tag{7}
$$
For $t\ge10^9 k^2$ this fails, since $4e^{15}/(10^9 B^2)<.04$.
This proves (1).

## A persistent obstruction at the smaller power

In the entire proposed range, a counterexample must have at least
$1/(20Lq^2)$ pivot steps with $1.09q\le p<1.4q$ and $\Delta p\ge q/(10t)$.
Indeed all other pivots together can contribute at most $.1q$ to the
rise of $(p-1.1q)_+$ and each
of these steps contributes at most $4Lq^3$. At each such step all
possible pivots increase density by at least $q/(10t)$. In particular
$$
 T\ge p^3+(2+p)V+\frac{q}{11t}. \tag{8}
$$
This uses (4) and $(1-p)^2>10/11$ eventually. The surplus is at least
$B^2t/(11 k^2)$ in units of $q^3$. Every such graph satisfies
$$
 \max_v d_v\le p+q/k^{7/8},\quad
 \mathbb E|d_v-p|\le2q/k^{7/8},\quad V\le pq/k^{7/8}.
$$
Indeed positive and negative deviations have equal total mass and
$\mathbb E d_v^2\le(p+q/k^{7/8})p$. At
$t\asymp k^{1.88}$ this gives $\Omega(k^{1.76})$ distinct stages,
with surplus $\Omega(k^{-.12})$ in those units. The surviving sets
are nested and all have size at least $M e^{-2.4k}$.

A sufficient remaining estimate is that on this path
$$
 \sum_{\rm pivots} (T-p^3-(2+p)V)_+ < .25 q .
$$
Indeed (5) would bound the sum of positive changes by less than $.3q$.
This would allow exceptional neighborhoods and even entire exceptional
stages. Bound (6) only gives $O(tq^3)$ for the sum. The missing
improvement is polynomial at $t=k^{1.88}$.

## Checks

The exact diagnostic
verified the two exponent estimates and the trim and pivot identities
on 120 graphs with 6, 13, 25 and 54 vertices. Six weighted drifts were
negative, six zero and 108 positive. job `sparsedrift1216a`
exited 0. The checks do not certify the asymptotic argument.
