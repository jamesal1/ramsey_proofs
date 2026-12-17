# A sharp binary threshold and isolated overlaps near the diagonal

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Exact count and deletion](binary-ratio-prefactor.md) ·
[All ratios](binary-threshold-window.md). Mathematical draft.

Let $m=k-1$ and $t=k+o(k)$ with $t\ge k\to\infty$. Use the ordered
binary graph on $N$ iid pairs $(x,y)$ with $x\cdot y=1$ in dimension
$m$, joining $i<j$ when $x_i\cdot y_j=0$. Write $P_t$ for the
[exact probability](binary-ratio-prefactor.md#the-probability-for-a-prescribed-subsequence)
of an independent $t$-set at prescribed positions. Put
$$
 A=(t!/P_t)^{1/t},\qquad \mu=\binom Nt P_t.
$$
Logs are binary. The following also holds for a uniform list subject
to distinct points and distinct forms, or to distinct pairs alone.

* At $N=O(A)$, if $\mu\to\lambda<\infty$, the number of independent
  $t$-sets tends in law to $\operatorname{Poisson}(\lambda)$.
  If $\mu\to\infty$, their number is $(1+o_p(1))\mu$.
  In particular the threshold before deletions is sharp at $A$.
  At $N=\lfloor A\exp(c/t)\rfloor$ the limiting probability of
  existence is $1-\exp(-e^c)$ for each fixed real $c$.
* For fixed $\epsilon>0$ and $N\le 2^{1-\epsilon}A$ with $\mu\to\infty$,
  with high probability one can discard a vanishing fraction of the
  independent $t$-sets so that any two remaining sets intersect in at
  most one position.

The deletion scale $((t-1)!/P_t)^{1/(t-1)}$ is $(\sqrt2+o(1))A$,
since $\log A=k/2+o(k)$ by the exact count. Thus even above that
scale almost all witnesses can be retained in a family with no
two-position overlaps. This limits the savings available from grouping
close witnesses. A single vertex could still hit many sets in this
family. These results give no upper bound on the optimum after deletions.

## Typical witnesses

Condition on independence of a prescribed $t$-set, called a witness.
With probability $1-o(1)$, **every** subset of $s$ positions has
both point rank and form rank at least $(1-\eta)s$, for some deterministic
$\eta=o(1)$.

Indeed the point rank is at least $m-O(\log m)$ with high probability
by the summand ratio $O(1)m^u2^{-u(u+1)/2}$ at rank $m-u$
relative to full rank. Given the rank, the $d$ stalls (positions with
no increase) are uniform among positions $2,\ldots,t$, since the
successful transition probabilities depend only on rank. We may
restrict to $d\le D=t-m+\lceil 5\log m\rceil=o(t)$.
With $\rho=\sqrt{D/(t-1)}$, the probability of some prefix of
length $j$ containing at least $\rho j$ stalls is $o(1)$.
In fact if the $b$-th stall is at or before $b/\rho$, the union bound
over choices of $b$ positions costs at most
$(eD/(\rho(t-1)))^b$, summable over $b\ge1$ with sum $o(1)$.

Given the full rank history and all previous pairs, a stall at $j$
chooses its point uniformly from the $2^{i-1}$ vectors in the
current rank-$i$ span on which the common functional takes value one.
This follows from the equal number of successful forms at each such
point and the dependence of future transition probabilities only on
the rank. For histories passing the prefix test, $i\ge j-1-\rho j$.
The probability this point is the sum of at most $j/8$ previous
points is at most
$$
 2^{1-i}\sum_{b\le j/8}\binom{j-1}{b}
 \le 2^{2-(1-\rho-H_2(1/8))j},
$$
where $H_2$ denotes binary entropy. The sum over stalls is $o(1)$
since the first stall has index at least $1/\rho$.

In a subset of size $s$, each rank loss must therefore occur at a
stall of index below $8s$. This costs at most $8\rho s$ losses.
Reversing order and interchanging forms and points gives the same
conclusion for forms. Take $\eta=8\rho$ and call a witness satisfying
both rank conditions good. Write $p=(1-o(1))P_t$ for its iid probability.

## Two overlap bounds

Fix a good witness $S$ and its labels. Consider another $t$-set $T$
with $\ell$ common positions and $h=t-\ell$ new positions. First
work with iid labels.

For $1\le\ell\le t/16$, the conditional probability that $T$ is
good is at most
$$
 p\,2^{\ell^2+2\eta m\ell+O(1)}. \tag{1}
$$
To see this, act simultaneously by $g$ on points and $g^{-\mathsf T}$
on forms for $g\in\mathrm{GL}_m(2)$. Let $a,b$ be the two ranks on
the overlap. A stabilizer element has $g-I$ vanishing on the point
span and mapping into the common kernel of the forms. Hence the
stabilizer has size at most $2^{(m-a)(m-b)}$. The orbit has size
at least $c_0 2^{m(a+b)-ab}$ for an absolute $c_0>0$, by counting
ordered bases. Under goodness of $T$ all overlap assignments in this
orbit have equal probability. Under the unconditioned law a specific
assignment has probability at least $2^{-2m\ell}$. Bayes' formula
gives (1).

For $1\le h\le15t/16$, the conditional probability is at most
$$
 2^{-(1-\eta)(h(t-1)-\binom h2)+2h}. \tag{2}
$$
Expose new positions in order. At each step the new form must be one
on all earlier points of $T$, and the new point must be one on all
later shared forms. If either rank is below $(1-\eta)$ times the
corresponding count, goodness is impossible. Otherwise the two
linear systems on separate variables cost at least the sum of the
two ranks in bits under independent uniform vectors. Conditioning on
pairing one costs at most two bits per step. Each pair in $T$ touching
a new position is counted once, giving (2).

## Summation and sampling rules

For the distinct-points and distinct-forms model, the law on any
$s\le2t$ specified positions has density $1+o(1)$ relative to iid
on every admissible assignment, uniformly, and zero elsewhere.
Indeed, fix an admissible assignment there and first condition the
other $N-s$ positions on their own distinctness. Each remaining
point and form is marginally uniform by symmetry. The probability
of hitting a fixed assigned point or form anywhere is in total at
most $2sN/(2^m-1)=o(1)$. Also $s$ iid pairs are admissible with
probability $1-o(1)$. Normalizing proves the assertion. The same
proof works for distinct pairs. Every good witness is admissible
since $\eta<1/2$. Thus the marginal good probability $p_*$ is
$(1+o(1))p$ in all models, and the two conditional upper bounds
hold up to factors $1+o(1)$. Disjoint sets have joint good
probability at most $(1+o(1))p_*^2$.

Suppose $A/2\le N=O(A)$. Given a good $S$, the expected number
of other good sets with $\ell\ge t/16$ is $o(1)$, by (2) and
at most $(tN)^h$ choices. Indeed the exponent per new position
is at most $-t/32+o(t)$. For $1\le\ell\le t/16$, by (1) the
corresponding expectation at overlap $\ell$ is at most
$$
 O(\mu)(t^2/N)^\ell 2^{\ell^2+2\eta m\ell}
 \le O(\mu)2^{-(7/16-o(1))t\ell}. \tag{3}
$$
Here a random $T$ contains any fixed $\ell$ positions with probability
at most $(t/N)^\ell$. For bounded $\mu$ the sum is $o(1)$.
For $\mu\to\infty$ it is $o(\mu)$, so the second moment of the
good count gives concentration. The expected number of other
witnesses failing goodness is $o(\mu)$ by the marginal law
(unconditionally, counting all $t$-sets). This proves the count
claim in the divergent case.

When $N\le2^{1-\epsilon}A$, we have $\mu\le2^{(1-\epsilon)t}$.
The sum of (3) over $\ell\ge3$ is $o(1)$, and for $\ell=2$ the
first expression in (3) gives $O(\mu)2^{-t+o(t)}=o(1)$.
Hence the expected number of ordered intersecting pairs of good
witnesses sharing at least two positions is $o(\mu)$. Discard
all bad witnesses and both endpoints of every such pair to obtain
the stated family.

## The Poisson window

Let $W$ count good witnesses and assume $\mu\to\lambda>0$ finite.
Fix $S$ and let $W_0$ count good witnesses disjoint from $S$.
Unconditionally $W=W_0$ with probability $1-o(1)$ by the first
moment on sets meeting $S$. Given goodness of $S$, we have
$W=1+W_0$ with probability $1-o(1)$ by (2) and (3).
The law of $W_0$ changes by $o(1)$ in total variation under this
conditioning. Indeed for any admissible assignment on $S$ the rest
of the list has its own sampling law conditioned to avoid those
labels, an event of probability $1-o(1)$ as above. For iid sampling
there is no change at all.

Summing over $S$ now gives for each fixed $j\ge1$
$$
 j\Pr(W=j)=\binom Nt p_*\big(\Pr(W=j-1)+o(1)\big).
$$
Tightness follows from bounded mean, and the recursion determines
every subsequential limit as Poisson. The expected count of witnesses
failing goodness is $o(1)$. For $\mu\to0$ the conclusion follows
directly by the first moment, including $N<A/2$. Finally
$\mu=(1+o(1))(N/A)^t$ for $N\asymp A$, giving the window claimed.

## A finite improvement by random priorities

There is a small saving from grouping sets at a **single** position.
For every $t\ge k\ge2$ let $B=((t-1)!/P_t)^{1/(t-1)}$. Then
$$
 R(k,t)-1\ge \Gamma(1+1/(t-1))B.
$$
The multiplier is $1-\gamma/t+O(t^{-2})$ with Euler's constant
$\gamma$, improving the elementary multiplier $1-1/t$ while
preserving its leading constant.

Use the random-order hypergraph bound as follows. On any realization
of the iid list, assign independent uniform priorities in $[0,1]$.
Delete the highest priority vertex of every independent $t$-set,
with ties a null event. Conditional on a vertex having priority $x$,
its survival requires, for each of its $d$ sets, some other priority
in that set to exceed $x$. These are increasing events in independent
bits, so survival has probability at least $(1-x^{t-1})^d$.
Indeed two increasing functions have nonnegative covariance by
induction, conditioning on the last bit and using that both conditional
means increase. Iterate this fact on indicators.

Average over the list and use convexity in $d$. Since the expected
degree is $\binom{N-1}{t-1}P_t\le(N/B)^{t-1}$, the expected retained
size is at least
$$
 N\int_0^1(1-x^{t-1})^{(N/B)^{t-1}}\,dx
 \longrightarrow B\int_0^\infty e^{-u^{t-1}}\,du
 = B\Gamma(1+1/(t-1))
$$
as $N\to\infty$ with $k,t$ fixed. Substitute $x=Bu/N$ and dominate
by the limiting integrand. Every retained graph has clique number
below $k$ by triangularity and independence number below $t$ by
deletion. This proves the bound without any typicality hypothesis.
