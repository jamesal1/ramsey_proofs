# 5. Bounded ratios and the diagonal

[Contents](README.md) · [Lower bounds](constructions.md#binary-prefactors-and-the-diagonal) · [Replay](experiments/README.md) · [Exact output](experiments/reference.txt)

## What is claimed

For $k\to\infty$ the binary lower estimate and the computer-assisted upper draft give
$$
 (1-o(1))\frac{k}{e}\,2^{k/2}\le R(k,k)\le 3.41635219^k .
$$
The upper argument applies to **all graphs**. The last numerical driver originated in a project on circulants. Only a separate conclusion about translates uses symmetry. The smaller proposed base $3.41628025$ is discussed separately below.

For $t\ge k$ put $r=t/k$, $y=(t-k)/(t+k)$, $Q=\binom{t+k-2}{k-1}$ and $C_*=\log(e/(e-1))$. The [uniform estimate](notes/lemmas/uniform-profile.md) and [interpolation](notes/lemmas/cross-density.md) give, eventually and simultaneously,
$$
 R(k,t)\le Q\exp(-kg(y)),\qquad
 g(y)=\max\{.157696,\ .15769+.15y+.14y^3+(C_*-.44769)y^{100}\}.
$$
For $2\le r\le2.5$ include $.216+.045(r-2)$ in the maximum. At $r=2.28$ one can use $.23026$. For a fixed limiting ratio the corresponding upper log rate per $k$ is at most $(1+r)\log(1+r)-r\log r-g(y)$, with the appropriate improvements. The lower rates in [Chapter 2](constructions.md#fixed-ratios) are in base $q$ and must be multiplied by $\log q$ for this comparison.

For illustration, let $E(r)=(1+r)\log(1+r)-r\log r$ and $u_3=1/\log_3(3/2)$. Each lower entry bounds the liminf of $\log R/k$ from below and each upper entry bounds the limsup from above. At four and five the lower entries use the final integrated rows of the [two-end calculation](notes/lemmas/round-ratios.md#integrating-the-initial-stalls).

| Ratio | Lower rate | Upper rate |
|---|---|---|
| $1$ | $(\log 2)/2$ | $1.22857336683692$ |
| $2$ | $3(\log 2)/4$ | $E(2)-.216$ |
| $3$ | $(1-u_3/6+.00132)\log 3$ | $E(3)-g(1/2)$ |
| $4$ | $(1-u_3/8+.00315)\log 3$ | $E(4)-g(3/5)$ |
| $5$ | $(1-u_3/10+.004)\log 3$ | $E(5)-g(2/3)$ |

## A graph implication before the numerics

The starting point is the score of [Chen, Fan and Wang](https://arxiv.org/abs/2612.04894) and the change of weights and simultaneous argument of [Gu](https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/cbbd4f87ad3630d1eeefce5c0a193b7f8664ca63/diagonal-ramsey/paper/diagonal_ramsey_bounds.tex). The [full implication](notes/lemmas/dense-contraction.md#the-graph-implication) includes the uniformity and endpoint conventions.

Fix a common target scale $N$. Take disjoint sets $X,Y$ whose union avoids a red $K_k$, with no blue $K_t$ in $X$ and no blue $K_\ell$ in $Y$. At red cross density at least $p-o(1)$ aim to prove
$$
 w\log |X|+\log |Y|\le T+o(N),\qquad T=Ak+b\ell+Ct+\gamma N .
$$
A global estimate on $Y$ starts the chain at $w=0$. To increase $w$ by $\Delta>0$, take a bound $H(k,t)$ at red density $1-x$ and require $T\ge T_{\rm old}+\Delta H$. The starting step may use $x=0,H=0$. For an admissible tilt $0\le z<1$, $x+z>0$, put $v=p+(1-p)z$, $D_p(z)=v\log(v/p)+(1-v)\log(1-z)$. The second test is
$$
 z(1-q)(-\log p-A-w\log(1-q))
 +q(D_p(z)-C-w\log q)\le0,\qquad x\le q\le1 .
$$

To see the role of these two tests, maximize the signed bilinear form of cross adjacency minus a slightly reduced density against nonnegative row and column vectors of appropriate norms. Raise its positive part to power $\sqrt N$ with the size normalization in the linked proof. Hölder bounds the score above by $|X|^w|Y|$. Uniform vectors give the reverse comparison up to $\exp(o(N))$ at the required density. In a minimal violation restrict to a subpair maximizing the score. The maximizing vectors give probability marginals even though the entries of the signed form may be negative. A sufficiently red row set uses the old bound with the extra cost $\Delta H$. Otherwise compare the two neighborhood children at a pivot. The entropy cost of the tilt is $D_p(z)$, and averaging the two child inequalities forces a violation of the scalar test. The slack in the minimal violation absorbs the sublinear errors.

## Why the simultaneous estimates can use each other

Call $(a,b)$ a plane if $\log R(k,\ell)\le ak+b\ell+o(N)$ uniformly up to scale $N$. Allow all proposed planes and their reversals a common excess $\Lambda N$. A row starts at positive weight $w_*$ without a donor estimate. Further increases cost at most $\Delta\Lambda N$ each. At the end, a balanced split with at least average density and equal blue targets divides the bound by $1+w$. The excess shrinks to at most $(1-w_* /(1+w))\Lambda N$. The maximum of these factors for a finite family is strictly below one. Taking the least common asymptotic excess forces it to vanish.

For a desired first coefficient $a$, choose $x$ with $-\log x\le a$. At density $1-x$ obtain **two bounds at the same density** whose second coefficients straddle $a$. Interpolate them at $a$. If the density is too low, pass to a largest blue neighborhood, losing at most $a$ in log order for a unit decrease of the blue target. Repeat until the density estimate applies or the target is exhausted, then reverse colors. This [degree step](notes/lemmas/dense-transfer.md#a-degree-step) supplies a new global plane. Interpolating numerical controls alone would give no such implication.

## Numerical chain

| Input | Result carried forward |
|---|---|
| [Eighteen simultaneous planes](notes/lemmas/dense-envelope.md) | A finite family in both color orders, including bounds on the intervals between the chosen ratios |
| [Quartic supports](notes/lemmas/joined-envelope.md) | A choice of starting tangent depending on density and five updated outer planes |
| [Compact interval cover](notes/lemmas/uniform-profile.md) | Bounds near equality and up to ratio 250. The sparse comparison supplies the tail. |
| [Intermediate estimates](notes/lemmas/cross-density.md) | Eight additional usable planes and the improved pair $(1.06,.31874713263622)$ |
| [Last half-density calculation](notes/lemmas/cyclic-diagonal.md#changing-the-off-diagonal-input) | Start at $(1.056,.32048081000443)$ and end with $w=.69437240338313$ |

The last calculation uses 10,000 rows per outer control and 10,000 rows at half density. Choose the denser color in any avoiding graph, split evenly and take a partition with at least the mean cross density. For $k=t=\ell$ the rounded coefficients after division by $1+w$ give
$$
 \limsup k^{-1}\log R(k,k)\le
 .75902835450063+.46954501233629=1.22857336683692 .
$$
The directed lower bound on $\log(3.41635219)$ is $1.22857337072870$. Its strict margin absorbs the asymptotic error. The [release replay](experiments/README.md) checked the integer and rational inequalities. The passage from those inequalities to graphs is a mathematical draft.

## Conditional tensor improvements

The [first shift](notes/lemmas/diagonal-amplification.md) proposes $3.41634782$. The [centered shift](notes/lemmas/diagonal-shift-refinement.md) instead fixes the same starting plane and moves every positive weight in the last row by $\eta=.00032$, paying $1.117\eta$ on the blue row target. A scalar comparison pays for the late steps. Earlier steps use the [weighted tensor estimate](notes/lemmas/diagonal-persistence.md#weighted-tensor-bound) with a tangent at the proposed variance and control overlap in both orientations. Under the stated graph and numerical inputs this gives
$$
 \limsup k^{-1}\log R(k,k)<1.22855230683692,
 \qquad R(k,k)\le3.41628025^k\quad\text{eventually}.
$$
The two shifts use the same original row. Their gains cannot be added. The release replay stops at the unshifted row. The marginal-price and tensor comparisons in this refinement require their own review.
