# A joint avoidance estimate for a split iid list

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Target](../targets/growing-flags.md#beyond-the-full-first-moment).
Mathematical draft. Use the [nonbinary construction and notation](nonbinary-threshold.md).
Fix a prime power $q>2$, put $n=k-1$, $Q=(q^n-1)/(q-1)$,
$\alpha=1-1/q$, $\lambda=-\log_q\alpha$, $u=1/\lambda$ and
$\rho=\alpha/(1-q^{-n})$. Logs below use base $q$.

Suppose $t/k\to r\in[1,2u)$. For every fixed $\epsilon>0$ the iid
nonincident list contains an independent $t$-set with high probability if
$$
 N\ge (1+\epsilon)\frac{t}{e}\alpha^{-(t-1)/2}. \tag{1}
$$
The reverse with $1-\epsilon$ gives absence with high probability if
$(t-uk)_+=o(\sqrt k)$. Thus below saturation even the leading
factor agrees with the ordinary random graph prediction. Above saturation
(1) is only an upper bound on the iid threshold. At $r\ge2u$ the
elementary $N>(t-1)Q$ suffices by repeating a form. None of these
existence arguments gives an upper bound on general Ramsey numbers.

## A small exceptional set of frequencies

Choose $a/k$ tending to a fixed number strictly between $r/2$ and
$\min(r,u)$ and put $m=t-a$. Both $m$ and $a-m$ are linear in $k$.
Generate the regular prefix
of length $a$ as in [§1](nonbinary-threshold.md#1-prefixes-below-saturation).
First take iid uniform projective points conditioned on the successive
domain sizes $M_i=(1+O(k^{-3}))Q\rho^i$ for $i\le a$, an event of
probability $1-o(1)$. Then take the prefix forms independently, each
uniform on its own domain. Let $P$ be uniform on all nonzero vector
representatives of the final domain. Choose $\gamma>0$ small enough that
$M_a,Q\alpha^a\ge q^{3\gamma k}$ for all large $k$.

For any fixed $\delta>0$, with high probability
$$
 |\widehat P(x)|\le q^{-\eta k}
 \quad\text{outside a set } B\text{ of size at most }q^{\delta k},
 \qquad \widehat P(x)=\mathbb E_{Y\sim P}\chi(x\cdot Y), \tag{2}
$$
for some $\eta>0$ and a nontrivial additive character $\chi$.
The exceptional set includes zero and is invariant under nonzero scaling.

To prove this, choose a constant integer $D$ with $3\gamma D>2$,
then a sufficiently large fixed even integer $H$. By orthogonality
and symmetry under negation,
$$
 \mathbb E\sum_x|\widehat P(x)|^H
 =q^n\Pr(Y_1+\cdots+Y_H=0)
$$
where the $Y_i$ are conditionally iid from $P$. The chance of nullity
at least $D$ is $O_H((q^H/M_a)^D)$ using the deterministic lower
bound on $M_a$, since each rank failure falls in the preceding span.
At smaller nullity $d$, a full-support relation implies a circuit of
size at least $H/d$. Indeed choose a basis among the columns. The $d$
fundamental circuits cover all columns because their relations span
the relation space. For each prescribed $w$-subset the probability
of a circuit is at most
$$
 O_{q,H}(Q^{-1})\big(1+(q-1)^{1-w}\big)^a
$$
by [the circuit count (5)](nonbinary-threshold.md#2-controlling-all-suffix-dependencies),
which averages over the prefix. For $w\ge H/D$ choose $H$ so large
that the power is at most $q^{\delta k/4}$. The union bound thus
gives an expected Fourier sum at most $q^{\delta k/3}$ for large $k$.
Markov's inequality proves (2) with $\eta=\delta/(3H)$.

## Testing many sets against the suffix

Fix a prefix satisfying (2) with $\delta<\gamma$. Draw $m$ suffix
forms independently from $P$, projecting to form classes. For a set
$S$ of points write $S_J$ for those avoiding every suffix form in
positions $J$. For any family of at most $2^a$ sets $S$ fixed given
the prefix, with high probability simultaneously for all $S,J$,
$$
 |S_J|\le C\max\{q^{2\gamma k},|S|\alpha^{|J|}\}. \tag{3}
$$
Here and below constants may depend on $q,r$. Call an ordered tuple
of $h=\lfloor c k\rfloor$ points good if no nontrivial combination
of their representatives lies in $B$. Take $0<c<\min(\gamma,\eta/2)$.
In any set of size $R\ge q^{2\gamma k}$ at least half its $R^h$
tuples are good. Each nontrivial coefficient choice forbids at most
$|B|$ choices of one point given the others, so the lost fraction
is at most $q^h|B|/R$.

For a good tuple the chance one form from $P$ avoids it is
$\alpha^h(1+O(2^h q^{-\eta k}))$. Indeed expand each nonzero test as
$\alpha(1-\sum_{b\ne0}\chi(b x\cdot Y)/(q-1))$.
The sum of absolute coefficient weights inside the product is $2^h$.
Thus the expected number of good tuples in $S_J$ is at most
$(1+o(1))(|S|\alpha^{|J|})^h$. Markov bounds each violation
of (3) by $3C^{-h}$, which suffices after choosing $C$ large.

We also need concentration for the $m$ terminal segments $J$ with
$S$ the whole point space. For each such $J$,
$$
 |S_J|=(1+O(k^{-3}))Q\alpha^{|J|} \tag{4}
$$
simultaneously with high probability. Count only points outside $B$.
Each survives with probability $(1+q^{-\Omega(k)})\alpha^{|J|}$
by the one-point expansion. Good pairs give the corresponding squared
estimate. At most $q^2 Q|B|$ other ordered pairs occur, each with
survival probability at most twice the one-point main term. The relative
variance is exponentially small since $Q\alpha^m\ge q^{3\gamma k}$.
The excluded points in $B$ contribute at most $q^{\delta k}$.
Chebyshev and a union bound prove (4).

Apply (3) to the domains of all subsets of the prefix forms. By
[the proof of (3) for the prefix](nonbinary-threshold.md#1-prefixes-below-saturation)
each such domain for $b$ forms has size $O(Q\alpha^b)$ simultaneously
with high probability. Consequently **every subset of at most $a$
forms from either half together** leaves at most
$$
 C_1 Q\alpha^j \qquad (j\text{ forms}). \tag{5}
$$
For $j\le c_0 k$ with $c_0>0$ sufficiently small we may replace $C_1$
by $(1-q^{-n})^{-1}$. Given prefix points the forms are independent
on domains of size at least $q^{3\gamma k}$. A union bound on rank
failure over these subsets costs at most
$\sum_{j\le c_0 k}\binom tj j q^j q^{-3\gamma k}=o(1)$.
Independent forms give exactly the stated fraction on nonzero vectors.

Condition jointly on these high probability properties, then generate
each suffix point independently and uniformly from the domain of
its own and all later forms. This defines a law $\nu$ on independent
sequences.

## Marginal bounds with slack

Fix $p$ prefix and $z$ suffix positions, $\ell=p+z>0$. Set
$A=a-p$, $M=m-z$ and $b=\min(z,A)$. Relative to the iid nonincident
law, the marginal density on these positions is at most
$$
 (1+o(1))C_1^A\alpha^{-F},\qquad
 F=\binom p2+az+mz-\binom{z+1}2-Ab. \tag{6}
$$
For $\ell\le c_0k$ omit $C_1^A$. All errors are uniform.
Indeed, as in [the projection calculation](nonbinary-threshold.md#3-two-bounds-on-projection-densities),
against independent uniform coordinates each selected prefix form
at $i$ costs $\alpha^{-i}$, each selected suffix form $\alpha^{-a}$
and the selected suffix points at most
$\alpha^{-(mz-\binom z2)}$ together by (4), up to total $1+o(1)$.
Converting to nonincident pairs multiplies by $\rho^\ell$.
Drop global conditioning at cost $1+o(1)$ and integrate out unselected
forms and suffix points. For each unselected prefix point retain the
constraints from all selected prefix forms at later indices and from
$b$ fixed selected suffix forms. There are at most $p+b\le a$ of
these. By (5) the resulting fractions multiply to at most $C_1^A$
times $\alpha$ raised to the sum of selected prefix indices minus
$p(p+1)/2$, plus $Ab$ in that exponent. The fixed selected forms
must themselves satisfy the applicable subset estimates for positive
density. This proves (6).

Put $D_*=\ell(t-1)/2-F$. If $z\ge A$ then
$$
 2D_*=A^2+M^2+(a-m)(A+M)\ge (t-\ell)^2/2 .
$$
If $z\le A$ then
$$
 2D_*=p(t-\ell-z)+z(a-m+z)\ge p(m-z)+z^2.
$$
In this second case $D_*=\Omega(k\ell)$, using $z(a-m)$ if
$z\ge m/2$ and $p(m-z)+z(a-m)$ otherwise. In the first case
$D_*=\Omega(k(t-\ell))$.

## Counting arbitrary index sets

Average the density of $\nu$ over all increasing $t$-subsets of
the iid stream. This nonnegative random variable has mean one.
For two index sets meeting in $\ell$ positions the expected product
is the integral of two marginal densities against the iid overlap
law. Their position patterns need not agree. Bound one by (6) and
integrate the other to one. Disjoint pairs contribute at most one
in total.

When $z\le A$, the probability of exactly $\ell$ common positions
is at most $\binom t\ell(t/N)^\ell$. By (1) and (6) the contribution
at this size is at most
$$
 (1+o(1))\binom t\ell e^\ell
 C_1^{a\,\mathbf 1_{\ell>c_0 k}}\alpha^{\Omega(k\ell)}.
$$
These bounds sum to $o(1)$. When $z>A$, put $d=t-\ell$. Use the
exact probability $\binom td\binom{N-t}d/\binom Nt$. Since $A\le d$,
the corresponding contribution is at most
$$
 (1+o(1))\,\frac{t!}{(N\alpha^{(t-1)/2})^t}
 \binom td \frac{(C_1 N\alpha^{(t-1)/2})^d}{d!}
 \alpha^{\Omega(kd)}.
$$
By monotonicity take $N$ equal to the rounded-up right side of (1).
The first fraction is exponentially small by Stirling, and the sum
of the remaining factors is $1+o(1)$. This proves (1) by the second
moment. In fact the proof works whenever
$N\alpha^{(t-1)/2}=O(t)$ and $\binom Nt\alpha^{\binom t2}\to\infty$.

For the matching absence statement apply the
[prefix stall calculation](nonbinary-threshold.md#1-prefixes-below-saturation)
with length $t$. Its pattern bound requires only $t=O(k)$.
Relative to $\rho^{\binom t2}$, the contribution of $b$ stalls
is at most
$$
 (1+o(1))q^{b(\lambda(t-uk)+O(\log k))-\lambda b^2/2}.
$$
Summing gives $q^{o(k)}$ under $(t-uk)_+=o(\sqrt k)$ by completing
the square. Multiplication by $\binom Nt\rho^{\binom t2}$ gives
$o(1)$ below the claimed lower threshold.

## A Poisson window

If $\binom Nt\alpha^{\binom t2}\to\theta\in(0,\infty)$, the count
of index sets whose pairs lie in the support of $\nu$ converges in law
to $\mathrm{Poisson}(\theta)$. If $(uk-t)/\log k\to\infty$, this
holds for the full count of independent $t$-sets.

Indeed on its support the density of $\nu$ is uniformly
$(1+o(1))\alpha^{-\binom t2}$. At full overlap the domain estimates
for the prefix and (4) hold in both directions and there is no
integration over hidden choices. Thus the support count $X=\sum_I X_I$
has mean $\theta+o(1)$, writing $X_I$ for the indicator on a $t$-set
$I$. The preceding overlap bounds with $1\le\ell<t$ still sum to
$o(1)$, since $N\alpha^{(t-1)/2}\sim t/e$ and the $d=0$ term is
excluded. It follows that $\sum_{I\ne J,\ I\cap J\ne\emptyset}
\mathbb E X_I X_J=o(1)$. The sum of products of means over all
intersecting pairs, including equal ones, is $O(t^2/N)=o(1)$.

For $0<s\le1$ put $G(s)=\mathbb E s^X$ and let $W_I$ sum only the
indicators on sets disjoint from $I$. In $G'(s)$ replace $s^{X-1}$
on $X_I=1$ by $s^{W_I}$, with total error bounded by the first
overlap sum. Independence of $X_I$ and $W_I$ now allows replacement
of $\mathbb E s^{W_I}$ by $G(s)$ with total error bounded by the
second sum. Hence $G'(s)=\mathbb E[X]G(s)+o(1)$ uniformly, giving
$G(s)\to e^{\theta(s-1)}$ from $G(1)=1$. Finally under the additional
gap hypothesis the positive-stall terms above sum to $o(1)$ relative
to $\rho^{\binom t2}$. The expected number of independent sets outside
the support is then $o(1)$, proving the last assertion.
