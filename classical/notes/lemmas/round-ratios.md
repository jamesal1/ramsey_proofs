# Counting from both ends of the available domains

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Fixed ratios](../../README.md) · [Previous suffix bound](integrated-suffix.md) · [Ternary prefix argument](cross-suffix.md)

**Mathematical draft outside Lean.** Fix a prime power $q>2$ and
write $\lambda=\log_q(q/(q-1))$, $u=1/\lambda$. Use base-$q$ logs
throughout. For $t/k\to r$ fixed, take any applicable row.
$$
 \boxed{\liminf_{k\to\infty} k^{-1}\log_q R(k,t)
          \ \ge\ 1-\frac{u}{2r}+\frac{E}{r}.}                 \tag{1}
$$

| Minimum $r$ | Maximum $u/r$ | $E$ | $A$ | $B$ | $\eta$ | $C$ |
|---|---|---|---|---|---|---|
| $3.27$ | $.83$ | $.004$ | $.038$ | $.031$ | $.018$ | $2.008$ |
| $3.5$ | $.775$ | $.0064$ | $.049$ | $.040$ | $.020$ | $2.010$ |
| $4$ | $.68$ | $.011$ | $.067$ | $.058$ | $.022$ | $2.017$ |
| $5$ | $.55$ | $.0186$ | $.105$ | $.092$ | $.030$ | $2.029$ |
| $10$ | $.55$ | $.024$ | $.113$ | $.103$ | $.023$ | $2.037$ |
| $100$ | $.55$ | $.036$ | $.128$ | $.126$ | $.006$ | $2.055$ |
| $100$ | $.10$ | $.052$ | $.198$ | $.197$ | $.006$ | $2.081$ |

For example, at $r=4,5$ the ternary gains over the product rate
are $.00275,.00372$, respectively, up from $.00075,.00092$ in
the previous suffix bound. For the large fixed ratios in the last
two rows the gain now varies as $1/r$. Each estimate takes the
limit in $k$ with field and ratio fixed.

**Proof flow.** Charge the loss of available forms from the left
and the loss of available points from the right. A prefix count on
all subsequences prevents either loss from growing too slowly.
At a cut near exhaustion of forms, count the suffix backwards while
keeping the entire form domain at the cut. The forward pattern
has a positive quadratic correction that absorbs all cheap reverse
steps. A similar correction in the interior pays the entire
preceding regular-step deficit in the additive quadruple estimate.

## Two scans of an independent subsequence

Take $0<s<1-u/(2r)+E/r$, $N=\lfloor q^{sk}\rfloor$ and sample the
[iid ordered nonincident list](fixed-ratio-overlap.md#statement)
in projective dimension $k-2$. Recall the
[pattern estimate](fixed-ratio-overlap.md#1-the-cost-of-a-prescribed-pattern).
On prescribed positions maintain the set of forms avoiding all
preceding points. Let $y=k^{-1}\log_q(Q/M)$ where $M$ counts
currently available forms and $Q=(q^{k-1}-1)/(q-1)$. A regular
step increases $y$ by at least $(\lambda-O_q(1/k))/k$ and a
stall does not decrease it. A successful step requires the new
form to survive, costing $yk-O_q(1)$ in negative log probability
uniformly given the point. A stall has total cost at least
$k-O_q(\log k)$, since its candidate point set has size at most
$q^{yk+O_q(\log k)}$. Reverse order and interchange points and
forms to get the second scan. Its success criterion on the same
positions is identical.

Work up to $o(1)$ in negative log probability divided by $k^2$.
For any fixed pattern on $xk$ positions with $gk$ regular steps
the total cost is at least
$$
 x-g+\lambda g^2/2=x-u/2+\lambda(u-g)^2/2.                    \tag{2}
$$
Masks, cuts, and a bounded number of marked domain sizes have
$q^{o(k^2)}$ choices. With high probability every independent
subsequence of length $xk\le t$, in either scan, has
$$
 g\ge (1-s)x-o(1).
$$
Indeed even the stall cost alone excludes a violation with
error $k^{-1/3}$ by a union bound over $N^{xk}$ positions and
$2^{xk}$ masks, since the total unscaled errors are $O_q(k\log k)$.
In particular the loss after any such subsequence is at least
$\kappa x-o(1)$ where $\kappa=\lambda(1-s)$. We will count only
patterns satisfying these bounds on their own prefixes, using
original sampling laws throughout.

## The interior gain

Let $\nu=-\log_q((q^2-3q+3)/q^2)$, so $\nu\le1$ and
$\nu u>2.70$ by [the middle calculation](ternary-middle.md).
Whenever $A\le y\le1-B$ in the forward scan, a stall costs
at least $(1+\eta)k-O_q(1)$ apart from paths that can be
excluded at once. Here the cost refers to a joint probability
bound for successful steps with their prescribed masks.

In fact let $gk$ be the number of regular steps before this
position, and $(u-e)k$ their total number on the full subsequence.
Write $d=uy-g$. Up to $o(1)$ both $e,d$ are nonnegative. The
[quadruple test](ternary-improvement.md#an-energy-witness-for-any-fixed-field)
at a stall set of size at least $q^{(y-\eta)k}$ saves
$l(\nu g-2y-\eta)$ beyond the usual pattern cost for any fixed
$2l<1-y-\eta$. Retain also the excess $y-\lambda g=\lambda d$
on all remaining regular steps. These costs add since the
quadruple witness tests preceding points and the excess charges
later form probabilities. Beyond the baseline $r-u/2$ the
ordinary correction in (2) and this excess alone contribute
$$
 \lambda e^2/2+\lambda d(u-e-g)
   =d(1-y)+\lambda\big((e-d)^2+d^2\big)/2.
$$
As $\nu l<1-y$, this pays all of $l\nu d$. Consequently a large
stall set saves at least $l(.70y-\eta)$ in total. It suffices that
$$
 \tfrac12(1-y-\eta)(.70y-\eta)>E
       \quad\text{at both } y=A,\ 1-B.                        \tag{3}
$$
The expression is concave, so choose $l$ slightly below
$(1-y-\eta)/2$ with uniform slack, using the recorded integer
domain size. Union over the entire forward patterns excludes
all such paths since $sr<r-u/2+E$. For the remaining patterns
verify the small stall set from the preceding history at each
charged step, as in the original quadruple test.

## The reverse scan at the cut

Cut immediately before the first position with $y\ge1-B$,
or after the subsequence if there is none. Write $xk$ for the
remaining length and $1-b$ for the loss at the cut. For a
nonempty suffix $0\le b\le B$. With an empty suffix take
$b=0$, using the trivial upper bound one on the final loss.

The prefix has at most $(u(1-b)+o(1))k$ regular steps.
By (2) its cost is at least
$$
 r-x-u/2+u b^2/2
$$
before surpluses. At most $(s u A/(1-s)+o(1))k$ stalls occur
before the loss reaches $A$. Indeed that initial segment contains
at most $(uA+o(1))k$ regular steps and the prefix bound applies.
Hence the additional charge on the prefix is at least
$$
 \eta\left(r-x-u(1-b)-\frac{suA}{1-s}\right).                \tag{4}
$$
This is valid also when the expression is negative.

Given the prefix labels, process the suffix in reverse, revealing
each form first. It must lie in the fixed domain at the cut,
costing $(1-b)k$ before scaling. At reverse loss $z$, its own
point must avoid all later forms, costing $zk-O_q(1)$ uniformly
given this form. On a reverse stall the ordinary stall bound is
available as well, by ignoring the cut domain. Thus above one
unit per step in units of $k$, charge
$$
 (z-b)_+\quad\text{on stalls},\qquad
 (z-b)_+-(b-z)_+\quad\text{on regular steps}.
$$
The sum of the negative terms divided by $k$ is at most
$\int_0^{ub}(b-\lambda a)\,da+o(1)=ub^2/2+o(1)$, since each
regular step raises the reverse loss. This cancels the prefix
correction exactly. For the positive terms the reverse prefix
bound gives, after $ak$ reverse positions, $z\ge\kappa a-o(1)$.
Their sum divided by $k$ is therefore at least
$$
 \int_0^x(\kappa a-b)_+\,da
   =\frac{\kappa}{2}(x-b/\kappa)_+^2.
$$
Only the cross requirement of membership in the initial form
domain links the two scans. Neither the reverse scan nor the
prefix probabilities condition on any unexposed pattern event.

Adding this integral to (4), and minimizing over $x$, gives
a saving beyond $r-u/2$ of at least
$$
 \eta\left[r-u-(1/\kappa-u)(A+B)-\frac{\eta}{2\kappa}\right],   \tag{5}
$$
using $su/(1-s)=1/\kappa-u$ and $b\le B$.

## Numeric margins

Write $r_0$ for the first column of the table and $p$ for
the second. Since $\lambda<.37$, each row has
$1/(r\kappa)<1/(.5-.37E)<C$. Thus (5) is at least
$$
 r_0\eta[1-p-(C-p)(A+B)-C\eta/2].
$$
All comparisons use $A+B<1$ and the positive bracket.
For the seven rows in order, conservative strict lower bounds
for (3) at its two endpoints and for this last expression are

| $r_0$ | At $A$ | At $1-B$ | In (5) |
|---|---|---|---|
| $3.27$ | $.00405$ | $.00429$ | $.0041$ |
| $3.5$ | $.0066$ | $.0065$ | $.0066$ |
| $4$ | $.0113$ | $.0114$ | $.0114$ |
| $5$ | $.0188$ | $.0187$ | $.0191$ |
| $10$ | $.0242$ | $.0241$ | $.0241$ |
| $100$ | $.0361$ | $.0363$ | $.0368$ |
| $100$ | $.0527$ | $.0530$ | $.066$ |

These are direct substitutions in quadratics. All exceed $E$.
Thus the union bound over the $N^t$ position choices excludes
an independent $t$-set with high probability. Triangularity
excludes $K_k$, proving (1).

## Integrating the initial stalls

For a further improvement at moderate ratios, give each stall
before loss $A$ the surplus $\eta(y)=(\eta-.70(A-y))_+$.
Where positive, the same large-set argument works since
$.70y-\eta(y)=.70A-\eta$ and $1-y-\eta(y)\ge1-A-\eta$.
Every loss threshold $0\le a\le A$ has at most
$(su a/(1-s)+o(1))k$ stalls before it, by the same prefix
bound used in (4), uniformly in $a$. Therefore the missed
surplus in this part of the count is at most
$$
 \int_0^\eta\frac{su}{1-s}(A-z/.70)\,dz+o(1)
 =\frac{su}{1-s}\eta(A-\eta/1.4)+o(1).
$$
This integrates the count of stalls with shortfall greater than
$z$. The interval of integration has nonnegative thresholds since
$.70A>\eta$. The same counting argument now needs (3) and
$$
 r_0\eta[1-p-(C-p)(A+B-\eta/1.4)-C\eta/2]>E.
$$
Here are three additional rows of (1). The last three columns
are strict lower bounds for (3) at both endpoints and the
last displayed expression, respectively.

| $r_0$ | $p$ | $E$ | $A$ | $B$ | $\eta$ | $C$ | At $A$ | At $1-B$ | Integrated |
|---|---|---|---|---|---|---|---|---|---|
| $4$ | $.68$ | $.0126$ | $.087$ | $.073$ | $.032$ | $2.020$ | $.0127$ | $.01264$ | $.0132$ |
| $5$ | $.55$ | $.020$ | $.125$ | $.110$ | $.039$ | $2.031$ | $.0202$ | $.0207$ | $.0201$ |
| $10$ | $.55$ | $.025$ | $.121$ | $.112$ | $.026$ | $2.039$ | $.02503$ | $.0255$ | $.0270$ |

In particular at $t=4k,5k$ these give respective gains
$.00315,.004$ in base-three log rate.
