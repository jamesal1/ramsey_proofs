# Uniform control of terminal degrees, edge links and triangles

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Degree finish](../lemmas/degree-finish.md) · [Two hits](../lemmas/two-hit.md#two-random-hits) · Terminal split

**Mathematical draft outside Lean.** Ten independent size-biased
hits give simultaneous control of all original vertex and edge
marks in the last thinning interval. This part needs no change of
law for a surviving vertex. We follow each mark even after the
vertex or edge defining it is gone.

## Claim

Write $L=\log t$, $t^{-1}\le Q\le t^{-1/2}$ and $D=QN$.
Suppose $10L\le\log D\le K L^9$ on a graph $G$ of order $N$,
with $K\ge 2$ fixed. Assume

* $\alpha(G)\le K L^9/Q$ and every closed degree is at most $D$.
* Every edge has at most $D t^{-1/5}$ common neighbors.
* At every $x$, the graph induced by its open neighborhood
  has at most $K Q D^2$ unordered edges.

The last hypothesis is a uniform triangle bound. A global
triangle average alone is insufficient for the initialization
below. At the end of the shared clock it follows from the
weighted upper test. Indeed for a neighborhood of order
$s\ge Nt^{-2}$ use the uniform law there. The internal ordered
edge count is at most $Q(1+e)s^2+t^{-40}Ns=O(QD^2)$ if $s\le D$.
For smaller neighborhoods use $s^2\le t^{-4}N^2\le QD^2$.
This verification uses the test on the graph entering this lemma.

Set $\eta=t^{-1/500}$ and $Q'=Q(1+10\eta)$. One can select an
independent set $I$ and a disjoint induced graph $G'$ with no
edges to $I$, of order $N'$ and scale $D'=Q'N'$, satisfying
$$
 \begin{aligned}
 \log D' &=10L+O(\eta),\\
 \max_x (1+\deg_{G'}x)&\le D',\\
 \max_{xy\in E(G')} |N_{G'}(x)\cap N_{G'}(y)|
   &\le D't^{-3/20},\\
 \max_x e\big(G'[N_{G'}(x)]\big)&\le(K+1)Q'(D')^2,\\
 Q|I|&=\log D-10L+O_K(\eta L^9).
 \end{aligned}                                               \tag{1}
$$
In particular
$$
 Q'\alpha(G')\le Q\alpha(G)-\log(D/D')+o(1).                 \tag{2}
$$
One may keep $Q$ as the lower-bound conversion factor throughout,
since $(Q'-Q)\alpha(G)=o(1)$.

**Proof flow.** Select at the slightly increased rate, stop at
the first failure of the order, degree, edge-link or triangle
caps, and use the edge-link cap up to the stop to control a
weighted ten-hit experiment. Apply the resulting single-step
variance estimate to neighborhoods and edge links, then to the
endpoint incidence weights of each triangle mark. Only the order
also needs a lower tail. Finally sum over the original marks.

## Experiment and stopping

Write $r=Q'$, $B_s=N(1-r)^s$, $D_s=Q B_s$ and take
$$
 m=\left\lfloor\frac{\log D-10L}{-\log(1-r)}\right\rfloor .
$$
Then $D_s\ge t^{10}$ for $0\le s\le m$ and $mr=O_K(L^9)$.
Write $W_s$ for the surviving set and $n=|W_s|$ at a current
step. The marks are fixed initially. At step $s$ test

1. $\left|n/B_s-1\right|\le\eta$.
2. For every original closed neighborhood $S$,
   $|S\cap W_s|/D_s\le1+\eta$.
3. For every original edge link $S$,
   $|S\cap W_s|/(D_s t^{-1/6})\le1$.
4. For each original open neighborhood $S$,
   $e(G[S\cap W_s])/(QD_s^2)\le K+1$.

Stop at the first failed test or at $m$, checking also at $m$.
All initial tests hold for large $t$. Before stopping,
$(1+\eta)D_s\le rn$, so select a uniform pivot in $W_s$ and
remove its closed neighborhood. For a vertex $x$ of current
closed fraction $a_x$, additionally remove it if still present
with independent probability $(r-a_x)/(1-a_x)$. Thus each
vertex has deletion probability exactly $r$. Each extra flag
probability is at most $r$.

Let $P$ denote the random set deleted in one step, conditional on
the current history. For each surviving edge $xy$,
$$
 \Pr(x,y\in P)
 \le (D_s t^{-1/6}+2)/n+3r^2
 \le 4r t^{-1/6}.                                             \tag{3}
$$
Indeed a pivot hitting both is one of the common neighbors or
one of $x,y$. A single pivot hit combined with a flag costs at
most $2r^2$, and two flags cost at most $r^2$.

## Weighted ten-hit estimate

For any probability weights $\nu$ on $W_s$ with largest atom at
most $t^{-7}$ take $F=\nu(P)$ and $\theta=\mathbb E F^2/r$.
Then $\mathbb EF=r$. Draw ten independent copies of the deletion
set from the law biased by $F/r$, all in this same pre-move graph.
If $\pi_x$ is the chance of hitting $x$ in one biased draw, then
$\sum\nu_x\pi_x=\theta$. Let $Z$ be the $\nu$-mass of their
intersection. Jensen gives $\mathbb EZ\ge\theta^{10}$.
Every edge is hit in full by one biased draw with probability
at most $4t^{-1/6}$ by (3) and $F\le1$.

For nonnegative weights $a_x$ on a graph of independence number
$\alpha$, one has
$$
  (\textstyle\sum a_x)^2
     \le\alpha\left(\textstyle\sum a_x^2+
                      2\sum_{xy\in E}a_xa_y\right).
$$
Use independent exponential clocks of rates $a_x$ on the positive
support. The local minima form an independent set, and their
expected number is at least the ratio of the left side to the
parenthesis by Cauchy-Schwarz. Apply the inequality on the
intersection with weights $\nu_x$ and take expectations. This gives
$$
 \theta^{20}\le(\mathbb E Z)^2
 \le K t L^9\left(t^{-7}+(4t^{-1/6})^{10}\right)
 =O_K(t^{-2/3}L^9).
$$
In particular $\mathbb E F^2\le r t^{-1/40}$ eventually. This
also gives
$$
 \mathbb E\Big(\sum_{x\in P}a_x\Big)^2\ll_K r t^{-1/40}      \tag{4}
$$
whenever $\sum a_x\le2(K+1)$ and $\max a_x\le t^{-8}$.
Divide by $2(K+1)$ and complete to a probability distribution
by adding uniform mass. There are at least $(1-\eta)t^{10}$
vertices, so the atom condition still holds.

## Tracking all marks

Freeze each normalized statistic after the stopping step. For
tests 2 and 3 take $Z_s=|S\cap W_s|/b_s$ for the corresponding
denominator $b_s$. Then
$$
 Z_{s+1}-Z_s=\frac{r Z_s-|P\cap S|/b_s}{1-r}.
$$
The conditional mean is zero and the increment is bounded above
by $O(r)$. Its conditional variance is $O_K(r t^{-1/40})$ by
(4), since $b_s\ge t^{10-1/6}$. A large sudden loss does not
harm this upper-tail estimate.

For test 4 let $H_s=G[S\cap W_s]$, $b_s=QD_s^2$ and
$Z_s=e(H_s)/b_s$. If $J_s$ counts the lost edges of $H_s$, then
$$
 Z_{s+1}-Z_s=\frac{(2r-r^2)Z_s-J_s/b_s}{(1-r)^2}.
$$
The expectation of this increment is between $-O_K(r^2)$ and
$O_K(r t^{-1/6})$ by (3) and the two exact marginal probabilities.
The increment is bounded above by $O_K(r)$. For the variance use
$$
  J_s/b_s\le\sum_{x\in P}\deg_{H_s}(x)/b_s.
$$
Extend degrees by zero outside $H_s$. The weights sum to
$2Z_s\le2(K+1)$ and each is at most
$(1+\eta)/(Q D_s)\le 2t^{-9}$ by test 2. Thus (4) gives the
same variance estimate as before. The total upward drift is
$O_K(L^9 t^{-1/6})=o(\eta)$.

For test 1 the normalized order $Z_s=n/B_s$ is a martingale.
The random deletion fraction is at most $3r$ except with
conditional probability $\exp(-\Omega(r n))$. The pivot costs
at most $rn$ vertices and the independent extra flags are
dominated by a binomial of mean $rn$. To apply a two-sided
bound, truncate the deletion count at $3rn$ in the increment
formula, subtract its conditional mean and sum these centered
increments until the true stop. The omitted drift is negligible
since $rn\ge t^{10}/2$ and $m\le O_K(tL^9)$. The truncated,
centered increments are bounded in absolute value by $O(r)$
with variance $O(r^2)$. The actual path agrees up to the
negligible bias unless a truncation occurred, an event of
probability $o(1)$ over all steps.

For each upper test let $X_s$ be the centered increment, taking
both signs for test 1. Then $X_s\le O_K(r)$ and the sum of
conditional variances is $O_K(L^9 t^{-1/40})$.
Use $\lambda=t^{1/100}$. For $\lambda X_s\le1$ the inequality
$e^{\lambda X_s}\le1+\lambda X_s+2\lambda^2 X_s^2$ applies.
The exponential moment of the centered sum is at most
$\exp(O_K(\lambda^2 L^9t^{-1/40}))=\exp(o(1))$ by iterating
conditional expectations. Thus the probability of an increase
of at least $\eta/2$ is at most $\exp(-\Omega(t^{1/125}))$.
This covers a failed upper test at stopping because all normalized
statistics are frozen then, the initial slack is at least $\eta$
and all accumulated biases are $o(\eta)$. The initial edge-link
ratio is at most $t^{-1/30}$.

There are at most $1+2N+N^2=\exp(O_K(L^9))$ tests. The union
bound and the order truncation estimate give a realization with
no failure. It makes $m$ independent selections and retains a
common nonneighbor graph $G'$ with
$D'/D_m=(1+10\eta)|W_m|/B_m=1+O(\eta)$ and $D'\ge D_m$.
Hence all final caps in (1) follow, including the relaxed
edge-link exponent $3/20$. The floor in $m$ costs at most $O(Q)$
in $Qm$ and the rate and log corrections cost $O_K((\eta+r)L^9)$.
This proves (1). Equation (2) follows from
$\alpha(G')+m\le\alpha(G)$ and the original independence cap.

No claim about the steps below $10L$ is used in this argument.
