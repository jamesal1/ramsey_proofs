# Exterior contacts under component swaps

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

17 December 2026 · Mathematical draft, outside Lean · Factorial gap · Activity response · Components

**Result.** On the fixed activity scale the whole expected swap square
has a two-sided estimate in terms of the degree deficits and the number
of four-step closed walks in the host. This includes the mixed terms
from *different* exterior vertices. Under the draft uniformity conclusions
at four it gives pointwise cancellation, uniformly on every compact
positive interval of activities. The [quadratic approximation](#a-quadratic-approximation-with-vanishing-absolute-error)
shows that all higher odd terms together tend to zero even in absolute
units. The [next scale](#the-limit-with-two-additional-rate-hypotheses)
has an integrated lower bound of order one, far below the required
order $r$. The result gives no unconditional strict improvement of the
factorial coefficient.

## Statement and proof flow

Write $L=\log t$, $D\sim t^2/L$, $n\sim t^3/(2L^2)$, $r=n/D$.
Let $G$ have adjacency matrix $A$, maximum degree at most $D$,
mean degree $\Omega(D)$ and maximum adjacent codegree $P=O(t)$.
Write $d_x$ for degrees, $c_{xy}=(A^2)_{xy}$ for common-neighbor
counts (so $c_{xx}=d_x$), $\tau=\max(0,-\lambda_{\min}(A))$.
Take $w$ in a fixed compact subinterval of $(0,\infty)$ and
$\lambda=w e^w/D$. Define
$$
 H=\lambda\sum_x(1-d_x/D)^2+\lambda^4\operatorname{tr}A^4 .
$$
Let $Q$ be the exterior square
for two independent hard-core samples at activity $\lambda$.

1. For every such graph, $\mathbb E Q\gtrsim H$.
2. If $\lambda\tau\le1-\delta$ for a fixed $\delta>0$, then
   $\mathbb E Q\lesssim_\delta H$.

The constants may depend on the interval and the scale constants.
Neither part assumes an independence cap or a clique exclusion.
At four with $K_4$ excluded and $\alpha<t$, we also have
$$
 1\lesssim\lambda^4\operatorname{tr}A^4\lesssim L. \tag{1}
$$
At the hypothetical ceiling $\bar d\sim D$, and the
[uniform links draft](uniform-links.md) implies $\tau=o(D)$
as shown below. Thus
$$
 \boxed{\displaystyle
 \frac{\mathbb E Q}{r}\asymp
 \frac1n\sum_x(1-d_x/D)^2+
 \frac{\operatorname{tr}A^4}{nD^3}=o(1).} \tag{2}
$$
At this stage of the proof a positive lower bound on this swap test
would already require contradicting one of the static filters. In
particular, the existence or size distribution of large components
is unnecessary for the upper bound.

The proof first checks the swap expansion. It then replaces the
sum over components by a sum over individual vertex insertions.
Conditioning on one available vertex makes the pair contacts visible.
The final step relates the conditional means to the original degrees.
All estimates apply to the entire host.

## Checking the signed count

Write $\xi=\mathbf1_I$, $U=V\setminus N[I]$, $u=\mathbf1_U$,
$K=|I|$, $X=|U|$. Put $S=wK+\lambda X$. Condition on
$I\cap I'$ and $I\triangle I'$ and use the reference shores,
eligible vertices and signs of the component note.
For clarity, if $b$ weights exterior rows, write
$$
 C_{J,b}=\sum_{x:A_x\supseteq J}
     b_x 2^{1-|A_x|}\prod_{i\in J}\epsilon_{xi}
$$
for odd $J$, summing over eligible vertices outside the union.
For arbitrary deterministic $a,b$, expand
$S_{a,b}=\langle a,\xi\rangle+\lambda\langle b,u\rangle$.
In $S_{a,b}(I)-S_{a,b}(I')$ the coefficient on sign $i$ is
$$
 \sum_{x\in H_i}\epsilon_i(x)
       (a_x-\lambda b_x\mathbf1_{|H_i|=1})-\lambda C_{\{i\},b},
$$
where $\epsilon_i(x)$ is the reference shore sign of $x$ in $H_i$.
The coefficient on an odd product $J$ of size at least three
is $-\lambda C_{J,b}$. Every other coefficient vanishes.

Indeed an eligible exterior row contributes the difference of the
products of $(1-\epsilon_{xi}\sigma_i)/2$ and
$(1+\epsilon_{xi}\sigma_i)/2$ over its contacts. Inside the union
only a singleton can be available to the other sample. This gives
the **minus** sign in the singleton correction. Every orientation has
the same probability, so the expected sum of squared coefficients is
$2\operatorname{Var} S_{a,b}$. In particular
$\mathbb E Q=2\operatorname{Var} S$ exactly for $a=w\mathbf1$,
$b=\mathbf1$.

## A finite identity for insertions

Use the continuous-time chain adding each available vertex at rate
$\lambda$ and deleting each selected vertex at rate one. For any
function $f$ of an independent set, let $g_x(I)=f(I+x)-f(I)$ when
$x\in U$. Write $\mathcal L$ for the generator and
$$
 \mathcal D(f)=-\mathbb E[f\mathcal L f]
   =\lambda\mathbb E\sum_{x\in U}g_x^2 .
$$
This follows by detailed balance. All the following pair sums are
ordered. For distinct nonadjacent $x,y\in U$ put
$g_{xy}=g_x(I+y)-g_x(I)$. Then
$$
 \mathbb E(\mathcal L f)^2
 =(1+\lambda)\mathcal D(f)
 +\lambda^2\mathbb E\sum_{x,y\in U,\ x\sim y}g_xg_y
 +\lambda^2\mathbb E\sum_{x,y\in U,\ x\ne y,\ x\nsim y}g_{xy}^2.
 \tag{3}
$$
To verify it, square
$\lambda\sum_U g_x(I)-\sum_{x\in I}g_x(I-x)$.
The diagonal terms give the first term. Two distinct deletions
require a nonedge, as does an insertion paired with a deletion.
Moving deletions back to insertions leaves the adjacent terms alone.
On nonedges the summand, after symmetrizing, becomes
$(g_x(I+y)-g_x(I))(g_y(I+x)-g_y(I))=g_{xy}^2$.

Extend the vector of available differences by zero. Its adjacency
quadratic form is at least $-\tau$ times its squared norm. Applying
(3) to each nonconstant eigenfunction of the reversible irreducible
chain proves
$$
 \operatorname{Var} f\le \mathcal D(f)/(1+\lambda-\lambda\tau)
 \tag{4}
$$
when the denominator is positive. It applies on every induced
subgraph with the same denominator by extending vectors by zero.
For the reverse direction, Cauchy always gives
$\mathcal D(f)^2\le\operatorname{Var}(f)\mathbb E(\mathcal L f)^2$.

## Recounting pairs through a marked available vertex

Put $q_x=\Pr(x\in U)$. On $x\in U$ the sample has exactly the
hard-core law on $G-N[x]$. In this law let
$$
 T_x=|N(x)\cap U|,\qquad h_x=\mathbb E_x T_x,\qquad
 v_x=\operatorname{Var}_x T_x,\qquad
 B_x=\sum_{y\notin N[x]}c_{xy}^2,\qquad B=\sum_x B_x .
$$
For any fixed $j$, the probability that $j$ specified vertices have
no selected point in their closed neighborhoods is bounded below by
$(1+\lambda)^{-j(D+1)}\gtrsim1$. Condition outside their union and
bound the remaining partition function by that of an edgeless graph.
This includes the same assertion in every induced graph, and
$q_x\gtrsim1$.

We claim
$$
 v_x\gtrsim\lambda B_x,\qquad
 v_x\lesssim_\delta\lambda B_x\quad
       \text{if }\lambda\tau\le1-\delta . \tag{5}
$$
In the conditional graph an insertion at $y$ removes from $T_x$
the available common neighbors of $x,y$, a number at most $c_{xy}$.
This proves the upper bound by (4). For the lower bound apply the
conditional generator to $f=\sum_{y\notin N[x]}c_{xy}\xi_y$.
Its second differences vanish, so (3) gives
$\mathbb E_x(\mathcal L f)^2\lesssim\lambda B_x$ by
$\|A\|\le D$. The bilinear form instead gives
$$
 \mathbb E_x[T_x\mathcal L f]
 =\lambda\sum_{y\notin N[x]} c_{xy}
   \sum_{z\in N(x)\cap N(y)}\Pr_x(y,z\in U)
 \gtrsim\lambda B_x .
$$
For $z$ outside the conditional graph the event $z\in U$ still
means no selected point in $N[z]$ in the original graph.
The probability bound applies by intersecting these neighborhoods
with the conditional graph. Centering $T_x$ and applying Cauchy proves
(5), including the trivial case $B_x=0$.

Allow $S_a=\sum_x a_x\xi_x+\lambda X$. Then
$$
 \mathcal D(S_a)=\lambda\sum_x q_x
  \left[(a_x-\lambda(1+h_x))^2+\lambda^2v_x\right]
 \gtrsim\lambda^4 B. \tag{6}
$$
For distinct available nonneighbors $x,y$, the second difference
equals $\lambda|N(x)\cap N(y)\cap U|$. Thus the last term of (3)
is at most $\lambda^4 B$, and the middle term is at most
$\lambda D\mathcal D(S_a)$. We obtain
$$
 \operatorname{Var}S_a\gtrsim\mathcal D(S_a),\qquad
 \operatorname{Var}S_a\lesssim_\delta\mathcal D(S_a)
 \quad\text{under the spectral hypothesis for the upper bound}. \tag{7}
$$
The first estimate uses Cauchy after (4). In particular even the
optimal linear correction to $\lambda X$ leaves variance of order
$\lambda^4 B$ under the spectral hypothesis. Take
$a_x=\lambda(1+h_x)$ for the matching upper bound.

Here the identity
$$
 B=\sum_{x,y:\ y\notin N[x]}
   \sum_{z,z'\in N(x)\cap N(y)}1
$$
retains every mixed pair of exterior rows $z,z'$ through the same two
insertion sites. The weights in (5) recover this scale despite the
signs and possible cancellations in the component expansion.

## Removing the conditional means

The remaining term in (6) admits a static comparison for
$a=w\mathbf1$. Set $p=e^{-w}$ and
$\eta=\lambda+\lambda^2D(1+P)$. Uniformly in $x$,
$$
 |\log q_x+\lambda h_x|+
 \lambda |(Aq)_x-h_x|
 \lesssim\eta+\lambda\sqrt{v_x}. \tag{8}
$$
To see this, draw the conditional configuration outside $N[x]$.
Inside $N[x]$ we can choose $x$ alone or an independent subset of
the $T_x$ available neighbors. Let $Z_x$ be the independence
polynomial at activity $\lambda$ on these neighbors. Reweighting
the outside configuration by $q_x(\lambda+Z_x)$ gives the
unconditioned outside law. This density is bounded and
$q_x^{-1}=\lambda+\mathbb E_x Z_x$.
Since those neighbors induce maximum degree at most $P$,
$$
 |Z_x-e^{\lambda T_x}|\lesssim\lambda^2D(1+P).
$$
Indeed Bernoulli sampling with success probability
$\lambda/(1+\lambda)$ sees an edge with probability at most
$\lambda^2DP/2$, and $(1+\lambda)^{T_x}$ differs from
$e^{\lambda T_x}$ by $O(\lambda^2D)$. The exponential is Lipschitz
on $[0,\lambda D]$, proving the first estimate of (8).

The bounded change of law shifts the expected $T_x$ by at most
$O(\sqrt{v_x})$. Completing inside $N[x]$ loses at most $D$
neighbors if $x$ itself is chosen and at most $1+P$ per selected
neighbor. Each selection probability is at most $\lambda$.
The resulting expectation is $(Aq)_x$, giving the second estimate.

Use the norm $\|u\|_*^2=\lambda\sum_x u_x^2$. Put
$$
 M=\|w\mathbf1-\lambda(\mathbf1+h)\|_*,
 \qquad J^2=\lambda^3\sum_x v_x,\qquad
 E=\sqrt{n\lambda}\,\eta,\qquad
 R=\|w(\mathbf1-d/D)\|_* .
$$
Here $E=o(1)$ by the scales at four. By (8) we have
$\|q-p\mathbf1\|_*\lesssim M+J+E$, since
$\log p=-w$ and all $q_x\le1$. As $\lambda p D=w$ and
$\|A\|\le D$, the second estimate gives $R\lesssim M+J+E$.

For the converse assume $\lambda\tau\le1-\delta$.
On $(0,1]^n$ the map $\Psi(u)=\log u+\lambda Au$ satisfies
$$
 \langle u-v,\Psi(u)-\Psi(v)\rangle
 \ge\delta\|u-v\|_2^2
$$
by the derivative of the logarithm. Thus
$$
 \|q-p\mathbf1\|_*
 \le \delta^{-1}\|\Psi(q)-\Psi(p\mathbf1)\|_*
 \lesssim_\delta J+E+R .
$$
Here $\|\Psi(q)\|_*\lesssim J+E$ by (8) and
$\|\Psi(p\mathbf1)\|_*=R$. Substitution in (8) yields
$M\lesssim_\delta R+J+E$.

Finally $B\gtrsim D^4$ since
$\sum_{x,y}c_{xy}=\sum_x d_x^2\gtrsim nD^2$ and the diagonal
and adjacent entries cost at most $nD(1+P)=o(nD^2)$ in this sum.
Cauchy on the remaining entries suffices. Moreover
$$
 0\le\operatorname{tr}A^4-B\le nD^2+nDP^2=o(D^4).
$$
Consequently $J^2\gtrsim\lambda^4 B\gtrsim1$ absorbs $E^2$,
and $J^2\lesssim_\delta\lambda^4 B$ for the upper bound by (5).
Combining (6) and (7) proves both assertions about $H$.

## Applying the graph filters

For $K_4$-free $G$ with $\alpha<t$, the common-neighbor count at
a fixed root satisfies
$$
 \sum_y c_{xy}^2\le t(D^2+DP^2). \tag{9}
$$
Indeed $c_{xy}^2\le t(c_{xy}+2e(N(x)\cap N(y)))$ by the
random-order bound. Sum the first term by degrees. For the second,
each ordered edge in $N(x)$ has at most $P$ choices for $y$, and
there are at most $DP$ such edges. Summing over roots proves (1).

To check the spectral hypothesis at the putative ceiling, use
[uniform links, conclusion 2](uniform-links.md#statements), then
[contact rigidity, item 5](discard-contacts.md#rigidity-if-the-coefficient-reaches-one-half).
For a direct explanation, partition $N(x)$ into independent sets while
at least $\epsilon D$ vertices remain. The link is triangle-free
of maximum degree at most $t$, so each step can take
$\Omega_\epsilon(t)$ vertices by the triangle-free independence
bound. The independent-contact errors sum to
$O_\epsilon(D/t)o(nL)=o_\epsilon(D^2)$ in absolute value over the
other root, and the leftover costs $O(\epsilon D^2)$ by the degree
bound. Send $\epsilon$ to zero to obtain
$$
 \max_x\sum_y |c_{xy}-d_x D/n|=o(D^2).
$$
Write $\Pi=\mathrm{Id}-\mathbf1\mathbf1^\top/n$.
The maximum absolute row sum of $\Pi A^2\Pi$ is $o(D^2)$ since
$\Pi$ has maximum absolute row sum at most two. Symmetry gives
$\|A\Pi\|_2=o(D)$ in operator norm. Also
$\|d-D\mathbf1\|_2=o(D\sqrt n)$ by the degree ceiling and the
mean. Hence
$$
 \|A/D-\mathbf1\mathbf1^\top/n\|_2=o(1),
$$
as needed for (2). In particular this proof of the *pointwise*
upper bound is conditional on the cited mathematical drafts.
The finite insertion estimates do not depend on those drafts.

There is a shorter observation for **integrated** cancellation.
Suppose merely that $\Delta\le D$, $P=o(D)$ and
$2e(W)\ge D|W|^2/n-o(nD)$ for every $W$. With
$a=\mathbb E K/r$ and $z=\lambda D$, the
exposure bound
and Jensen give
$$
 a\log(z/a)+o(1)\ \ge\ \lambda^2\mathbb E[2e(U)]/r
 \ \ge\ a^2-o(1).
$$
Together with $a\ge w-o(1)$ this forces $a=w+o(1)$, uniformly
on compact positive intervals. Integrating the
response derivative
gives $\int\mathbb E Q\,dw=o(r)$ on each such interval.
The availability of this argument explains why integrated cancellation
is compatible even with examples that fail the independence cap.
The [shore analysis](shore-imbalance.md#uniform-cuts-force-a-vanishing-integral)
gives a proof from two-sided cut control without an adjacent
codegree hypothesis.

## Weighting individual exterior rows

For every deterministic real vector $b$ take
$a=\lambda A\operatorname{diag}(q)b$. Under the spectral hypothesis
one has the uniform bound
$$
 \operatorname{Var}S_{a,b}
 \lesssim_\delta
 \left(\lambda^3+\lambda^4\max_x\sum_y c_{xy}^2\right)\|b\|_2^2.
 \tag{10}
$$
At four under the independence and clique caps this is
$O_\delta(\lambda L^2/t)\|b\|_2^2$ by (9). The same estimate,
with a factor two, holds for the expected weighted swap square.
The weights can target one edge common neighborhood, or a linear
combination of many such rows. They must be chosen independently
of the two configurations.

To prove (10), an insertion at $x$ changes $S_{a,b}$ by
$-\lambda b_x-\lambda\sum_{y\sim x}b_y(u_y-q_y)$.
Apply (4), bound the sum of squares over available $x$ by that over
all $x$, and use (4) again on each centered sum. An insertion at $z$
changes the latter by absolute value at most
$\sum_{y\in N(x)\cap N[z]}|b_y|$. Summing the squares over $x,z$
gives
$$
 \sum_{y,y'}|b_y b_{y'}|c_{yy'}
 (c_{yy'}+2A_{yy'}+\mathbf1_{y=y'})
 \le 3\|b\|_2^2\max_y\sum_{y'} c_{yy'}^2
$$
by symmetry and integrality. This proves (10).

The exact diagnostic
checks the weighted swap expansion, (3), the bilinear projection in
(5) and the identity in (6). Priority-one job `exteriorswaps1217a`
passed 12 laws on six graphs, 110 marked vertices and 38,056
weighted sample pairs. These finite checks do not test the asymptotic
estimates.

## A quadratic approximation with vanishing absolute error

There is more information at the next scale. Assume the hypothetical
Ramsey ceiling at four, including the cited uniformity conclusions.
Write $m=\mathbb E\xi=\lambda q$, and define a symmetric matrix
$$
 \Gamma_{xy}=\lambda\sum_{z\in N(x)\cap N(y)}q_z
 \quad (y\notin N[x]),\qquad \Gamma_{xy}=0\quad(y\in N[x]).
$$
Then
$$
 \boxed{\displaystyle
 \operatorname{Var}\left[
 S-\langle w\mathbf1-\lambda Aq,\xi\rangle
   -\tfrac12(\xi-m)^\top\Gamma(\xi-m)\right]=o(1).} \tag{11}
$$
Thus the centered error tends to zero even without dividing by
$\sqrt r$. Taking differences for two samples transfers (11) to all
the swap coefficients simultaneously in expected squared norm.
The quadratic polynomial itself has only linear terms in the signed
difference under swaps. Indeed $\xi+\xi'$ is fixed and $\xi-\xi'$
is linear in the signs, so the difference of two quadratic forms is
bilinear in these two vectors after centering. Consequently
$$
 \boxed{\displaystyle
 \lambda^2\mathbb E\sum_{|J|\ge3\ \mathrm{odd}} C_{J,\mathbf1}^2=o(1).}
 \tag{12}
$$
This excludes even a constant contribution from the higher odd terms
under the stated assumptions.

More precisely let $s_i$ be the vector supported on $H_i$ giving its
reference shore signs, and let
$\ell_i=(w-\lambda\mathbf1_{|H_i|=1})d_i-\lambda C_{\{i\},\mathbf1}$
be the linear swap coefficient with $d_i$ the signed imbalance. Then
$$
 \mathbb E\sum_i\left[
 \ell_i-s_i^\top\left(w\mathbf1-\lambda Aq+
       \tfrac12\Gamma(\xi+\xi'-2m)\right)\right]^2=o(1).
$$
The predictor uses the unoriented union with multiplicities and the
common-neighbor matrix weighted by the host availability probabilities.

### Ruling out many almost identical contact rows

For every fixed $\epsilon>0$, uniformly over $x$, only $o(t)$ vertices
$y$ satisfy $c_{xy}\ge\epsilon D$. Otherwise take a set $Y$ of
$\Theta(t)$ such vertices. Choose two independent uniform vertices
of $N(x)$, with replacement, and let $Y'$ be those members of $Y$
adjacent to both. Then $\mathbb E|Y'|\ge\epsilon^2|Y|$, while
$$
 \mathbb E e(Y')\le |Y|^2(P/(\epsilon D))^2=O_\epsilon(L^2)=o(t).
$$
For the second estimate use $d_x\ge\epsilon D$ and the adjacent
codegree cap on every edge of $Y$. Removing one endpoint per edge
gives an independent set of order $\Omega(t)$ in $Y$ for some choice.
This set sends $\Omega(tD)$ edges to $N(x)$, contradicting the
uniform independent-contact estimate, since $|N(x)|=o(n)$ and
$nL\asymp tD$.

We deduce
$$
 \sum_{x,y}c_{xy}^3=o(D^5). \tag{13}
$$
For $c_{xy}<D/L^2$ this follows from (1), with bound $O(D^5/L)$.
For $c=c_{xy}\ge D/L^2$ the common neighborhood is triangle-free,
with independence below $t$. Its mean degree $d'$ is at least
$c/t-1=t^{1-o(1)}$ and at most $t$, so the triangle-free independence
bound yields $c^2\lesssim (t/L)\,2e(N(x)\cap N(y))$.
Thus the sum of squares on this range is at most
$O((t/L)nDP^2)=O(D^4)$ by the edge count in (9). The part below
$\epsilon D$ costs $O(\epsilon D^5)$ in the third moment. The part
at least $\epsilon D$ costs $n\,o_\epsilon(t)D^3=o_\epsilon(D^5)$ by
the preceding paragraph. Now send $\epsilon$ to zero.

### Where a large fourth moment could remain

There is a further restriction using typical triangle-free links.
For each fixed $\beta>0$,
$$
 \sum_{c_{xy}\ge t^{1+\beta}} c_{xy}^2=o(D^4).
$$
Indeed set $F_{xy}=2e(N(x)\cap N(y))$. Then
$\sum F_{xy}=\sum_{z\sim z'}c_{zz'}^2\sim nDt^2$, using ordered
edges and typical edge codegrees. This entire mass, up to $o(nDt^2)$,
lies on pairs with $c_{xy}\sim2t$. To see this, expose $z$ with
weight $d_z^2$ and sample $x,y$ independently in its link.
The law on $x,y$ has weights $c_{xy}$ and is within $o(1)$ in
total variation of the uniform law by typical pair concentration
and its matching mean. Also $z$ has a typical link of order
$\sim t^2/L$ with probability tending to one. The pair conclusion
of [uniform links](uniform-links.md#statements) at row three makes
the number of common neighbors of $x,y$ **inside this link**
$(1+o(1))L$ in probability. Each of these contributes one to
$F_{xy}$ for the mark $z$. Hence typical pairs already contribute
at least $(1-o(1))LnD^2\sim nDt^2$, as claimed. The triangle-free
bound for $c_{xy}\ge t^{1+\beta}$ now gives
$c_{xy}^2\lesssim_\beta(t/L)F_{xy}$, proving the restriction.

In fact the same argument gives $\operatorname{tr}A^4=o(LD^4)$.
For the atypical pairs use $c_{xy}^2\le t(c_{xy}+F_{xy})$
and the two negligible masses. Thus an excess above
$\operatorname{tr}A^4\sim D^4$ on the $D^4$ scale must come from
the intermediate range $c_{xy}/t\to\infty$ with
$c_{xy}=t^{1+o(1)}$, after taking a diagonal subsequence.

### Controlling the means and the second differences

In (8) the right side can be sharpened to
$O(\eta+\lambda^2v_x)$ for both terms. For the logarithm, expand
$e^{\lambda T_x}$ around $\lambda h_x$ to second order before taking
expectations. For the second term the change of density
$q_x(\lambda+Z_x)$ has standard deviation
$O(\eta+\lambda\sqrt{v_x})$ by the same approximation and the
Lipschitz estimate. Multiply this by $\lambda\sqrt{v_x}$ to bound
the change of the mean, using $\lambda\sqrt{v_x}\le\lambda D$.
By (5) and (9), $\eta+\lambda^2v_x=O(L^2/t)$ uniformly.

Let $F$ denote the expression in brackets in (11).
On $x\in U$ its first difference is
$$
 g_x=\lambda((Aq)_x-1-T_x)
   -\sum_{y\notin N[x]}\Gamma_{xy}(\xi_y-m_y).
$$
The first term has conditional mean $O(L^2/t)$. For the second,
the linear statistic uses only the outside configuration. Under
the conditional law its standard deviation is at most
$O(\sqrt{\lambda\sum_y\Gamma_{xy}^2})=O(\sqrt{\lambda^3 B_x})$
by (4). Its unconditional mean is zero. Cauchy against the above
change of density shows that its conditional mean is
$O(\sqrt{\lambda^3 B_x}(\eta+\lambda\sqrt{v_x}))=O(L^2/t)$.
Hence $\lambda\sum_x q_x(\mathbb E_x g_x)^2=o(1)$.

Apply (4) conditionally to $g_x$ on $G-N[x]$. Its difference at
an available $y$ there is
$\lambda\sum_{z\in N(x)\cap N(y)}(u_z-q_z)$.
Multiplying by $\lambda q_x$, summing over $x$ and dropping the
availability indicators from the resulting nonnegative sums gives
$$
 \lambda\sum_x q_x\operatorname{Var}_x g_x
 \lesssim\lambda^4\sum_{x,y}
   \operatorname{Var}\left(\sum_{z\in N(x)\cap N(y)}u_z\right).
$$
Another application of (4) bounds the right side by
$$
 O\left(\lambda^5\sum_{x,y,v}
     |N(x)\cap N(y)\cap N[v]|^2\right)
 =O\left(\lambda^5\sum_{z,z'} c_{zz'}^2
   (c_{zz'}+2A_{zz'}+\mathbf1_{z=z'})\right)=o(1)
$$
by (13) and integrality. This proves $\mathcal D(F)=o(1)$, hence
(11) by (4).

### The limit with two additional rate hypotheses

For a concrete normalization suppose in addition that
$R=o(1)$ and $\operatorname{tr}A^4\sim D^4$. Neither rate has been
proved at the Ramsey ceiling. Then at each fixed $w>0$,
$$
 S-\mathbb ES
 =\frac{w}{2r}\big((K-\mathbb EK)^2-\operatorname{Var}K\big)
    +o_{L^2}(1),\qquad
 \mathbb E Q\longrightarrow \frac{w^4}{(1+w)^2}. \tag{14}
$$
Indeed the strengthened (8) gives $\|\Psi(q)\|_*=o(1)$, so
$\|q-p\mathbf1\|_*=o(1)$ by the inverse estimate and $R=o(1)$.
Thus $\|w\mathbf1-\lambda Aq\|_*=o(1)$ and (4) removes the
linear part of (11). On the nonedge entries, replacing $q$ by
$p\mathbf1$ in $\Gamma$ costs squared Frobenius norm, multiplied
by $\lambda^2$, at most
$$
 \lambda^4\|A\operatorname{diag}(q-p\mathbf1)A\|_F^2
 \le \lambda^4\max_x\sum_y c_{xy}^2\,
     \|q-p\mathbf1\|_2^2=o(1)
$$
by (9), expanding the square as in (10).
Since $\sum c_{xy}\sim nD^2$, the trace hypothesis gives
$\sum(c_{xy}-D^2/n)^2=o(D^4)$. The same scaled squared norm
therefore permits replacing the new off-diagonal coefficients by
$w/r$, including on edges since $\lambda^2 nD/r^2=o(1)$.
For a zero-diagonal symmetric error matrix $H'$,
two uses of (4) give
$\operatorname{Var}((\xi-m)^\top H'(\xi-m))
\lesssim\lambda^2\|H'\|_F^2$, by centering each linear first
difference before dropping its availability indicator.
Finally $\sum_x(\xi_x-m_x)^2$ has variance $O(r)$ by (4).
This proves the first formula in (14).

The one-sample normal limit
applies pointwise by (2) and $\mathbb EK/r\to w$. Its variance
parameter is $w/(1+w)$ in units of $r$. The normalized sixth
moments stay bounded. Indeed, for $Z=K-\mathbb EK$, (4) bounds
$\operatorname{Var}(Z^j)$ by $O_j(r(1+\mathbb E Z^{2j-2}))$
for $j=1,2,3$. Bound $(\mathbb E Z^3)^2$ by
$\mathbb E Z^2\,\mathbb E Z^4$. Thus fourth moments converge too,
and taking twice the variance gives the second formula in (14).

Under the same two extra rates the linear coefficients simplify to
$$
 \mathbb E\sum_i
  \left(\ell_i-\frac{w}{2r}(K+K'-2\mathbb EK)d_i\right)^2=o(1).
$$
This follows by subtracting the two versions of (14) and comparing
sign coefficients. If $v=w/(1+w)$ and $v_h$ is the
tree sum
in units of $2r$ for orders up to $h$, then
$$
 \lim_{h\to\infty}\lim_{t\to\infty}
 \mathbb E\sum_{|H_i|>h}\ell_i^2
 =w^2 v\left(v-\frac{wq_*}{1+wq_*}\right),
 \qquad q_*=\min\{q\in[0,1]:q=e^{-w(1-q)}\}.
$$
Indeed $\sum_{|H_i|\le h}d_i^2/(2r)\to v_h$ in probability
by tree-count concentration. It is bounded by $h(K+K')/(2r)$,
so multiplication by $(K+K'-2\mathbb EK)^2/(2r)$ and passage to
expectations gives $v_h v$ using the sixth-moment bounds. Subtract
from (14), use (12), and send $h$ to infinity. This uses no giant
uniqueness hypothesis.

There is an **integrated lower bound without either extra rate**.
Under the assumptions of (11), for every fixed $0<a<b$,
$$
 \liminf\int_a^b\mathbb E Q\,dw
 \ \ge\ \int_a^b \frac{w^4}{(1+w)^2}\,dw . \tag{15}
$$
In fact let $V=\operatorname{Var}K/r$, $Y=Z^2/r$ and
$\mu=\mathbb EK$. Adding a vertex gives
$\lambda\mathbb E[XZ^2]=\mathbb E[K(Z-1)^2]$.
Since $dV/d\log(\lambda D)=\mathbb E Z^3/r$, this yields exactly
$$
 \operatorname{Cov}(S,Y)=w\,dV/dw-2V+\mu/r .
$$
Use $\operatorname{Var} S\ge
 w\operatorname{Cov}(S,Y)-(w^2/4)\operatorname{Var}Y$
and integrate by parts in the derivative term. By (2) and the
moment argument above, $V\to v=w/(1+w)$,
$\mu/r\to w$ and $\operatorname{Var}Y\to2v^2$ pointwise, with
uniform bounds on the interval. Integration therefore replaces the
covariance by $w v'-2v+w=w^3/(1+w)^2$ in the integral. Multiplying
by two proves (15). This bound has order one. The response test for
a leading gain would need order $r$.

## A fixed host passing the test

The [ordered flag construction](flag-link-cuts.md#a-construction-matching-the-three-intersection-scales)
already supplies deterministic $K_4$-free graphs with the three stated
intersection scales, the degree ceilings, and integrated cancellation.
One may also obtain pointwise cancellation from them by deleting
$o(n)$ vertices. Here is the trimming detail, since cut estimates
alone need not rule out eigenvectors supported on small vertex sets.

Before trimming, the construction gives
$\sum_{x,y}|c_{xy}-D^2/n|=o(nD^2)$ by the typical pair scale and the
mean. Discard roots whose row error exceeds $\epsilon_t D^2$ for a
sufficiently slowly vanishing $\epsilon_t>0$. For $f$ on the remaining
vertices with zero sum, extend by zero to the original graph. If
$A'$ is the trimmed adjacency matrix,
$$
 \|A'f\|_2^2\le\|Af\|_2^2=f^\top A^2 f
 \le\epsilon_t D^2\|f\|_2^2 .
$$
The last step uses the original error matrix restricted to the good
roots, which is symmetric with small absolute row sums. The mean
degree stays asymptotic to $D$ by the degree ceiling. Thus the previous
projection argument gives $\tau'=o(D)$.

The typical edge and pair scales survive. Removing $o(n)$ vertices
loses at most $o(n)DP$ ordered triangle incidences and $o(n)D^2$
ordered two-edge paths with a removed middle vertex. For the edge
and third-vertex scale, each removed common neighbor is counted at
most $D^2P$ times, by choosing an ordered edge in its neighborhood
and a third neighbor. Dividing by the $\Theta(n^2D)$ choices of
ordered edge and third vertex gives mean loss $o(DP/n)=o(L)$.
The remaining coordinate classes still give $\alpha\gg t$.
Finally $\operatorname{tr}(A')^4=o(nD^3)$ because all but the first
eigenvalue are $o(D)$ in modulus and the sum of squares is at most
$nD$. The upper estimate therefore gives $\mathbb E Q=o(r)$
uniformly on compact positive intervals for actual repeated samples
of one fixed host at each order.

This example disproves a lower bound from those three scales,
macroscopic edge uniformity, $K_4$ exclusion and repeated use of the
same rows alone. It has no claim to the full Ramsey profile.

## Remaining target

A fixed positive swap lower bound under the full Ramsey hypotheses
remains open. The two-sided estimate locates the obstruction in this
approach. The cap already bounds all mixed contacts on the
$\operatorname{tr}A^4$ scale by (9), and a fixed mean degree loss
would itself contradict equality. An argument using the signed
coefficients must therefore use another consequence of the cap that
conflicts with these static estimates.

For the next-scale prediction (14), the open fourth-moment test is
now confined to [intermediate codegrees](#where-a-large-fourth-moment-could-remain).
One sufficient estimate is uniform integrability of $(c_{xy}/t)^2$
for uniform pairs. The evident bound from triangle-free independence
inside a common neighborhood of size $ut$ for $u\to\infty$ supplies
a logarithm of $u$. To charge these pairs using just the total edge
budget there would require a logarithm comparable to $L$, or a
corresponding rate on their share of this budget. Even settling that
test would leave the degree-deficit rate in (14) and the leading
coefficient problem separate.

A more discriminating question on this branch is whether a typical
triangle-free link can have the uniform independent-contact property
simultaneously for the near-maximum independent sets supplied by
all its incident edges **and** for large independent subsets obtained
by deleting a positive fraction of those pages and refilling them.
For an independent $P$ and $R\subset P$ in the link, refill vertices
must avoid $P\setminus R$. The restriction to a common host matters
when several such refill families intersect. To exclude equality by
[contact rigidity](discard-contacts.md#rigidity-if-the-coefficient-reaches-one-half)
one sufficient target is a single independent set in the parent of
order $\Omega(t)$ with $\Omega(nL)$ total absolute contact deviation.
The deterministic weights in (10) give no control of refills chosen
adaptively after inspecting the samples.
