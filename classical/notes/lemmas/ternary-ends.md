# Counting ternary end lists with small avoidance loss

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. [Fixed ratios](../targets/growing-flags.md#beyond-the-full-first-moment).
Use base-three logs and the notation of [rank and avoidance](post-saturation.md).
Here $q=3$, $\lambda=\log_3(3/2)<.37$, $u=1/\lambda$ and
$c_3=\log_3(6/5)>.165$.

Let $s\le .528$ and take an iid stream of $\lfloor 3^{sk}\rfloor$
nonincident pairs. Suppose we expose the first $D$ points and
last $D$ forms of a prospective independent subsequence with
$D\le .168k$, taking the latter in reverse order. For either end
list write $h$ for its rank, $b=D-h$ (unnormalized), and
$\alpha^h3^{-T}$ for its avoidance probability on uniform vectors.
Only positive avoidance probabilities matter. The following estimates
allow **any** $L\ge2.279k$ regular steps in the middle.

## A uniform property of the stream

With probability $1-o(1)$ the following two assertions hold both for
the points and for the forms.

* Every $j\le .168k$ positions have rank at least $.43j$. Indeed
  there are at most $3^{a(k-1-a)+O(1)}$ subspaces of dimension
  $a=\lfloor .43j\rfloor$, by counting ordered bases. For $a>0$
  the cost of membership of all $j$ labels after summing over
  spaces is at least $(j-a)(k-1-a)-O(j)$, larger than $sjk$ by
  $\Omega(jk)$ since $.57(1-.43\cdot.168)>.528$. Rank zero
  is impossible for nonempty lists.
* Choose $\ell\le2m$ stream positions for any integer $m$ with
  $1\le m\le .0067k$. Let $W$ be spanned by the labels at those
  positions and at most $m$ other arbitrary vectors. Take any
  disjoint groups of **other** positions of sizes $n_i\ge3$,
  each group spanning at most one dimension modulo $W$. Then
  $$
     \sum_i(n_i-2)\le (m+.528\ell)/.374.
  $$
  Indeed, after fixing the first $\ell$ labels and the extra vectors,
  $w=\dim W\le3m\le .0201k$. The probability per group is at most
  $3^{-(n_i-1)(k-w)+O(n_i)}$ by choosing which entry provides
  the projected direction. This also covers all entries projecting
  to zero. After counting positions, the cost in units of $k$
  before the $O(n_i)$ errors is at least
  $$
    .9799(n_i-1)-.528 n_i\ge.375(n_i-2).
  $$
  For total excess $E=\sum_i(n_i-2)$ the number of ordered
  size patterns is at most $2^E$ and $\sum_i n_i\le3E$.
  Choosing initial indices and extra vectors costs at most
  $3^{k(m+.528\ell)}$ choices, taking zero vectors for padding.
  Thus summing over $E>(m+.528\ell)/.374$ and all $m,\ell$
  gives $o(1)$. For $m=0$ the assertion holds as well by the
  same union bound with $W=0$.

We only enforce consequences of these assertions on the two end
lists. The unexposed variables in a probability bound retain their
original sampling law.

## Chronological bases and projected directions

For one end list take its basis in order by retaining exactly the
rank increases. Write $R_j$ for the rank after $j$ entries. Use
the maximal two-minor matrix $A$ of size $m$ by $h$ and column
sets $I,J$ from the [disjoint minors estimate](post-saturation.md#two-disjoint-minors),
so $T\ge c_3 m$. The number of ways to specify the coefficients
once the basis is given is at most
$$
  3^{m(h+2b)+O(D\log(D+1))}.                                  \tag{1}
$$
In fact the chosen rows cost $mh$ symbols. For any remaining
dependent row, clear its coordinates on $I$ with a combination
of the chosen rows and separately clear $J$. If both remainders
have a nonzero coordinate outside $I\cup J$, they must each have
a singleton support there, with the same index. Otherwise the
two minors extend by distinct columns. Hence at least one choice
of clearing leaves at most one nonzero coordinate outside
$I\cup J$. Encode that choice, the combination of $m$ rows, the
$m$ coordinates on the other minor and at most one extra coordinate
and its index. This proves (1), including the cost of the basis
and index choices. In particular every row is in
$$
  W_0+\{c e_i: c\in\mathbb F_3,\ 1\le i\le h\},\qquad
  W_0=\operatorname{span}(A,\{e_i:i\in I\cup J\}).
$$

Project the coefficient space onto its first $R_j$ coordinates,
setting the others to zero, and transport the image of $W_0$ back
to the ambient space by the basis. Call this subspace $W_j$.
The chronological basis ensures the projection fixes **all** first
$j$ rows. Let $\ell$ be the number of axes in $I\cup J$ among
the first $R_j$ basis vectors. Then $W_j$ is spanned by these
$\ell$ actual stream labels and at most $m$ projected rows of $A$.
The other $j-\ell$ entries have at most $R_j-\ell$ directions
modulo $W_j$, plus a single zero class. If $m\le .0067k$ the
second uniform assertion gives
$$
 j-\ell\le 2(R_j-\ell+1)+(m+.528\ell)/.374.
$$
Consequently $j/2-R_j\le 1+1.76m$ by $\ell\le2m$. For larger
$m$, the first uniform assertion gives $j/2-R_j\le .07D\le1.76m$.
In either case
$$
 R_j\ge\max\{j-b,\ j/2-1.76m-1\}.
$$
Put $a=1.76m+1$. Integrating the bound gives
$$
  \sum_{j=1}^D R_j \ \ge\ (h^2+b^2)/2-Da.                    \tag{2}
$$
Indeed the integral of $\max(x-b,x/2)$ up to $D$ is
$(h^2+b^2)/2$ if $b\le D/2$. If $b>D/2$, then
$0<b-D/2\le a$ by the rank bound at $D$.
The integral of $\max(0,x/2-a)$ is $D^2/4-Da+a^2$ when
$a\le D/2$, sufficient for (2) since $(h^2+b^2)/2=D^2/4+(b-D/2)^2$.
When $a>D/2$ the right side of (2) is nonpositive.

## End cost

Write subscripts $1,2$ for the parameters of the two ends.
For fixed positions, bound the probability of the end constraints
and the two rank conditions (2). We may fix the ranks, $m_i$,
basis indices and avoidance probabilities by a factor $3^{o(k^2)}$,
since avoidance probabilities count vectors in an ambient set of
size $3^{k-1}$. Exactly as in the [two-end count](post-saturation.md#counting-both-ends-with-the-middle),
each dependent entry costs $k-O(1)$ after specifying its coefficients
and the cross tests between bases cost $\lambda h_1h_2-O(k)$.
Within each end, avoidance of the successive prefix bases at the
remaining coordinates costs at least $\lambda\sum_j(R_j-1)$.
Hence the total negative log probability is at least
$$
 k(b_1+b_2)+\frac{\lambda}{2}
  \left[(h_1+h_2)^2+b_1^2+b_2^2\right]
 -\sum_{i=1}^2 m_i(D+b_i+1.76\lambda D)-o(k^2).
$$
Since $b_i\le .57D$ and $L\ge2.279k$, each last loss satisfies
$$
 m_i(D+b_i+1.76\lambda D)
 \le .168(1.57+1.76\cdot.37)km_i
 \le 2.279\cdot.165\,km_i\le L T_i.
$$
Consequently $L$ regular middle steps paying $T_1+T_2$ each
absorb **all** the losses at the $k^2$ scale. This estimate
uses no hypothesis on the sizes of the middle stall sets.

## Other fixed fields

For any fixed prime power $q\ge4$, use base-$q$ logs and
$\lambda=\log_q(q/(q-1))$, $u=1/\lambda$. The same end estimate
holds for $s\le .528$, $D\le .168k$ and $L\ge (u-.43)k$.
Indeed both uniform assertions and both counting arguments carry
over by replacing three as the field size by $q$, with $O_q$
errors. The loss coefficient only decreases since $\lambda<.37$.
For the absorption use (1) of the [disjoint minors estimate](post-saturation.md#two-disjoint-minors).
In natural logarithms,
$$
 \frac{c_q}{\lambda}
 =1-\frac{\ln(1+(q-1)^{-2})}{\ln(q/(q-1))}
 \ge 1-\frac{q}{(q-1)^2}\ge\frac59 .
$$
Thus $(u-.43)c_q\ge(1-.43\lambda)5/9>.46$, more than required.
