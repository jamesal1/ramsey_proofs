# Sparse rectangles chosen after seeing the samples

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Research draft. The [path calculation](erasure-ranks.md) controls
typical pairs. Here we work on the exponential counting scale.
The central issue is whether a pair can have very few cross edges
between two large pieces chosen **after** both samples are known.
One can treat any fixed number of samples and sparse constraints
at once.

## Complementary sizes

Use $p=\log(a)/a$, $M=a\log a$. Let $H$ be triangle-free with
$\alpha(H)\le(b+o(1))a$, $|H|\le a^{1+b+o(1)}$, $0<b\le1$.
The original graph has $b=1$. A residual after a prefix of size
$(1-b+o(1))a$ has the required cap, and one must also check the
order bound when applying this version. Put $h_b(t)=bt-t^2/2$.
Use directed densities $D(U,V)=\sum_{v\in U}|N(v)\cap V|/(p|U||V|)$.

Fix $0<\theta<1$. The following are equivalent along a sequence.

1. For some $k/a\to t\in(0,b)$ there are
   $\exp((2h_b(t)+o(1))M)$ ordered pairs of independent $k$-sets
   $S,T$ with pieces $X\subseteq S$, $Y\subseteq T$ of fractions
   $\theta+o(1),1-\theta+o(1)$ of their respective samples and
   $e^\to(X,Y)=o(M)$.
2. There exist disjoint sets $U,V$ of sizes $a^{1+b+o(1)}$ with
   $$
   \boxed{D(U,U)\to1/\theta,\quad
     D(V,V)\to1/(1-\theta),\quad D(U,V)\to0.} \tag{1}
   $$
3. For every fixed $t\in(0,b)$ and $k/a\to t$, the count in
   item 1 has full rate even if **both** $X,Y$ and
   $S\setminus X,T\setminus Y$ must be disjoint across the
   indicated pair and have no edges across it. One can require
   $|X|=\lfloor\theta k\rfloor$ and $|Y|=k-|X|$.

Vanishing tolerances in item 1 are uniform over the counted
pairs. No assumption is made about the distribution of their
chosen pieces. In particular, for $b=1,\theta=1/2$, a pair
of half-samples with a sparse quarter-by-quarter rectangle
at full pair rate is equivalent to [equality in the rare
independent-union bound](balanced-growth.md) for every interior
target. This implication allows $o(a\log a)$ edges, possibly
too many to remove by sacrificing $o(a)$ vertices.

## General transfer

Let $q$ be fixed. Each of $q$ independent $k$-sets (independent
in the graph, with arbitrary dependence between samples) is
partitioned into a fixed number of colors. The prescribed
positive proportions in row $i$ are $\theta_{ic}$ summing to one.
Prescribe any fixed list of pairs of colors in **different** rows
that must have $o(M)$ edges between them. The following are
equivalent.

* The number of tuples admitting such markings, with proportions
  up to $o(1)$, has log divided by $M$ tending to $qh_b(t)$.
* There are pairwise disjoint classes $U_{ic}$ in $H$, each of
  order $a^{1+b+o(1)}$, with $D=o(1)$ on every prescribed pair
  and, writing $D_i$ for the matrix within row $i$,
  $$
    \theta_i^T D_i\theta_i=1+o(1)\quad\text{for each }i. \tag{2}
  $$

The second condition gives full rate at every interior $t$,
with **zero** edges on the prescribed pairs. The proportions
can then be any specified integer rounding with the correct
limits. Also $D_i\theta_i=\mathbf1+o(1)$. Indeed all entries are
bounded by (2) and positivity of the proportions. The
[class inequality (6)](residual-contacts.md#an-independence-bound-for-several-order-scales)
gives $z^TD_i z\ge(\sum z_c)^2-o(1)$ for bounded $z\ge0$.
Differentiate in a subsequential limit at the positive vector
$\theta_i$. In particular $D_i(c,c)\le1/\theta_{ic}+o(1)$.

### Entropy near the start of each path

For clarity the [conditioned erasure proof](conditioned-erasure.md)
works with this order and cap. Use $r=b_a-j/a$ with
$b_a=b+o(1)$ an upper bound for $\alpha(H)/a$. In its proof the
initial shifted second moment is at most $b^2+o(1)$ by the
order bound and integration of the probability tail. The class
bound in the residual uses cap $ra$. With the same potential
and $d=b_a-m/a$ at the stopping rank $m$, the initial value
is at most $h_b(m/a)+o(1)$. The coefficient of the score
variance in (6) remains bounded below by a positive constant
on each stopped interval, as does the coefficient of the squared
mean error. Letting the final cutoff shrink gives the upper
entropy rate $h_b(t)$. At equality the entropy of the next
vertex at $j/a\to u\in(0,t)$ is $(1+b-u+o(1))\log a$.
These statements allow arbitrary side information given before
the independent random ordering.

Sample a uniform admissible tuple and fix one valid marking
per tuple. Order the marked entries of each row independently
and uniformly. Denote the ordered marked rows by $R_i$.
Markings cost $O(a)$ entropy. Each unordered row has entropy
$(h_b(t)+o(1))M$ even given all the other marked rows, since
each of those rows without its order has at most that rate,
and the orders supply no information. Also the total correlation
$\sum_i H(R_i)-H((R_i)_i)$ is $o(M)$ since the independent
permutation entropies cancel.

Freeze arbitrary prefix lengths in all rows other than $i$.
At position $l+1$ in row $i$ let $h_{i,l}$ be the expected
entropy of its next **marked** entry given all the prefixes.
At $l/a\to u\in(0,t)$ we have
$$
 h_{i,l}=(1+b-u+o(1))\log a. \tag{3}
$$
For the upper bound forget earlier marks and the other rows,
and add the bounded next color entropy. For the lower bound
the past colors are available. To account for them, use the
entropy of the first $l$ ordered marked entries conditional on
the other prefixes. This differs by at most $O(a)$ from its
unmarked counterpart, whose rate is $h_b(u)+u$ by conditioned
erasure. Its increments are nonincreasing by exchangeability,
so secants prove (3). This proof is uniform in all the other
lengths, since conditioning on the entire other rows already
preserves the rate.

### Two information calculations

Choose prefix lengths independently and uniformly in
$[\delta a,2\delta a]$ for fixed $0<2\delta<t$. Condition on
all prefixes and lengths. Let $\lambda_i(v,c)$ be the posterior
probability of the next marked entry in row $i$ and $\pi_i(v)$
its vertex marginal. For a pair of probability vectors let
$E(\pi,\sigma)=\sum_{v\sim w}\pi(v)\sigma(w)/p$ with directed edges.

First, the mutual information between the next two entries
of row $i$ bounds $pE(\pi_i,\pi_i)$ from above, since an edge
is forbidden. Its mean telescopes in $l$ by exchangeability to
the difference of endpoint entropies divided by the interval
length. Equation (3) gives
$$
 \mathbb E E(\pi_i,\pi_i)\le1+o(1). \tag{4}
$$
Second, hold all other prefix lengths fixed and sum the expected
mutual informations between the next marked entries in two
different rows over their two ranks. On the entire grid this
is the conditional mutual information of the two rows given
the other prefixes, by two chain rules. It is bounded by the
total correlation above, using data processing on the other
rows and the entropy chain rule. The average in our rectangle
is therefore $o(p)$.

For a prescribed color pair let $s$ be the conditional probability
of seeing those two colors and an edge, and $z$ its probability
under the product of the two next marginals. Exchangeability
of the orders gives $\mathbb E s=o(M)/k^2=o(p)$.
The conditional mutual information is at least
$(\sqrt s-\sqrt z)^2$ by data processing to the event and the
Hellinger bound. Equivalently use $-\log y\ge2(1-\sqrt y)$
in relative entropy. Hence $\mathbb E z=o(p)$. This step is
why a sparse requirement works even with nonzero contacts.

### A single simultaneous realization

Take $\delta\downarrow0$ sufficiently slowly. The posterior mass
of each color is $\theta_{ic}+o(1)$ since only $o(a)$ vertices
were exposed. The expected vertex entropies are
$(1+b-o(1))\log a$ by (3). Thus, for a sufficiently slowly
vanishing $\eta>0$, the mass in each row on atoms larger than
$a^{-1-b+\eta}$ tends to zero in mean. Split entropy over
these atoms and their complement to see this. Choose a joint
state with all these masses and all $z/p$ vanishing and
$\sum_i E(\pi_i,\pi_i)\le q+o(1)$, by taking at most the
conditional mean on the high-probability good event in (4).

Discard heavy vertices in each row and normalize each remaining
color separately to obtain laws $\nu_{ic}$. The prescribed
cross densities remain $o(1)$, and the sum of the within-row
mixture densities with weights $\theta_i$ is at most $q+o(1)$
by nonnegativity and the multiplicative $1+o(1)$ change.
Choose $m=a^{1+b-\eta}/C$ for a sufficiently large fixed $C$.
Independently at each vertex $v$ assign it to class $ic$ with
probability $m\nu_{ic}(v)$, leaving it unused otherwise.
The probabilities fit by the atom bound. The class sizes
concentrate at $m$, and independence at distinct endpoints
gives exactly the required expected edge numerators normalized
by $pm^2$. Restrict again to good sizes and small prescribed
cross densities and choose at most the conditional mean of
the total internal mixture density with fixed denominator.
Replacing $m$ by the actual sizes costs $o(1)$. The class
inequality gives each row density at least $1-o(1)$, so all
attain (2) in this same realization.

### Converse by simultaneous growth

On the disjoint classes form a graph $J$ keeping all edges of
$H$ within each row and only the prescribed edges across rows.
It is triangle-free and $\alpha(J)\le(qb+o(1))a$ by the row
caps. At class probabilities $w_{ic}=\theta_{ic}/q$ its normalized
directed density is $1/q+o(1)$ by (2).

Use [growth with several classes](balanced-growth.md#a-growth-lemma-with-several-classes)
with initial order exponent $1+b$. Here are the scale changes
in that proof. Use $r=qb+o(1)-j/a$ with the initial cap chosen
as an upper bound, and retain the target $y_i=r/q$, initial
density $1/q$ and all drift formulas there. For a target
$T<qb$ stop at deviation $(qb-T)/(2q)$ or density $2/q$.
The stopping proof only uses $r$ bounded above and away from
zero, vanishing initial errors, and that the class exponents
before stopping are bounded away from one. Thus the class
orders through the path are $a^{1+b-j/(qa)+o(1)}$ with high
probability. The ordered path count after division by the
factorial has rate at least $bT-T^2/(2q)$. At $T=qt'$ for
$t<t'<b$ this gives rate $qh_b(t')$ with all class sizes
$(\theta_{ic}t'+o(1))a$. Trim each to the prescribed size.
Recovering the deleted vertices costs at most
$O(q(t'-t))+o(1)$ in rate by the order bound. Membership
recovers the row and color. Let $t'\downarrow t$. This proves
the converse, with the universal row entropy bound giving the
matching upper rate.

## The independence cap at the boundary

More generally mark one fraction $\gamma_i>0$ of each sample
in a fixed list, asking for pairwise $o(M)$ edges between all
these marked pieces. Write $s=\sum_i\gamma_i$. The corresponding
disjoint classes $U_i$ have $D(U_i,U_i)\le1/\gamma_i+o(1)$
by (2). Applying the class bound with coefficients $\gamma_i$
on those classes gives
$$
 s^2\le\sum_i\gamma_i^2D(U_i,U_i)+o(1)\le s+o(1). \tag{5}
$$
So $s>1$ is impossible at full rate. For fixed limiting fractions
with $s>1$ there are constants $\epsilon,\eta>0$ such that
requiring at most $\epsilon M$ cross edges on each pair permits
at most $\exp((qh_b(t)-\eta)M)$ tuples for all large $a$.
Otherwise take a diagonal sequence of violations with both
constants tending to zero. At $s=1$ every internal density is
forced to $1/\gamma_i+o(1)$.

For two rows this proves item 1 implies (1). Conversely split
each of $U,V$ randomly into two halves, one per row. Internal
normalized densities in each half have the original limits.
For instance the expected count has the appropriate factor
$1/4$ and the variance is $O((1+\Delta)e)$ for an original
edge count $e$, by counting pairs of overlapping edges.
Here $\Delta=O(a)$ and $e=a^{1+2b+o(1)}$, giving relative
concentration. All cross densities between halves of different
sets are $o(1)$ by nonnegativity. Use proportions
$(\theta,1-\theta)$ in both rows and forbid both opposite pairs.
The converse proves item 3. The same splitting into $q$ parts
works at $s=1$ for more rows, using all $\gamma_i$ as the
proportions in every row and forbidding contacts between
different colors across rows.

## Scope

These statements give an exponential obstruction to sparse
rectangles, including adaptive ones. To improve a Ramsey upper
coefficient by this route one still has to **force** enough
tuples with a forbidden pattern. Disjoint copies of appropriately
scaled hypothetical tight graphs can realize (1) at smaller
ambient order. At the upper order threshold, the
[size restrictions](balanced-growth.md#size-restriction-at-ramsey-order)
for $\theta=1/2$ still allow classes of vanishing relative size.
The proof gives no unconditional improvement of the coefficient.
