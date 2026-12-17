# A growing divisor from the factorial induction and sparse deletion

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Exact survivors](sparse-survivors.md) · [Center sampling](sparse-clique-moment.md) · [Product seed](renewed-marks.md)

**Mathematical draft for review.** All logs are natural. Put
$$
 Q(j,t)=\binom{t+j-2}{j-1},\quad
 X=\frac{t}{k^{3/2}\log t},\quad P=\frac15\log X .
$$
Whenever $k\to\infty$, $X\to\infty$ and $t\le k^3$,
$$
 \boxed{\displaystyle R(k,t)\le
 \left\lceil Q(k,t)\,P^{-(k-1)}\right\rceil .} \tag{1}
$$
In particular, for fixed $\beta>3/2$ and $t\sim k^\beta$ this gives
$$
 \log(R(k,t)/Q(k,t))
 \le -(k-1)\left(\log\log k+\log((\beta-3/2)/5)+o(1)\right).
$$
At $t\sim k^{1.88}$ the divisor is $(.076+o(1))\log k$.
The earlier [square-root application](square-root-ramsey.md) allowed
every fixed exponential rate with a starting threshold depending on the
rate. Here the rate grows explicitly. For $t$ in the original product
range use the stronger product as well. This is not a claim of the
sharp fixed-$k$ coefficient in the new range.

## Starting the induction

For $t\ge k^3$, the [half product](uniform-sparse.md#inductive-estimate)
gives a ratio before rounding at most $(k-1)(3/\log t)^{k-2}$.
This is at most $P^{-(k-2)}$ eventually. Hence a single consequence
for **all** $X\to\infty$ and $k\to\infty$ is (1) with the exponent
$k-2$. For each fixed polynomial $t\sim k^\beta$ one can keep $k-1$
even above the cutoff, since $(k-1)P(3/5)^{k-2}=o(1)$ then.

Fix a final pair with $t\le k^3$. Freeze **the same $P$** at every
intermediate row $j_0=\lfloor t^{1/3}\rfloor\le j\le k$. The product
at $j_0$ implies (1) with $j_0$ in place of $k$ and $P$ unchanged.
Indeed $P\le(\log t)/5$, $\log t=O(\log j_0)$, and the ratio of the
two unrounded bounds is at most
$(j_0-1)P(3P/\log t)^{j_0-2}=o(1)$. In the following steps $j>j_0$,
so $t<j^3$. Write
$$
 h=j/t,\quad q=Ph,\quad L=\log(t/j),\quad C=\exp(4.9P).
$$
Uniformly we have $P\to\infty$, $P\le.15L$ since
$\log X\le\log(t/j^{3/2})\le.75L$, $Cq=o(1)$ and
$j^{-3}\le q=o(1)$. In particular $C$ and $1/q$ are polynomial in $j$.

Suppose there is an avoiding graph at
$n=\lceil Q(j,t)P^{-(j-1)}\rceil$. Every open neighborhood has
order strictly less than $Q(j-1,t)P^{-(j-2)}$ by induction. Its
relative size is at most $P(j-1)/(t+j-2)\le q$. Thus the initial
looped density is at most $q+1/n$. This use of the preceding row
prevents the initial degree estimate from costing an exponential in $P$.

## A diffuse bound that grows with the divisor

Put $M=(et/j)^j\exp(j^2/t+\sqrt j)$. The elementary binomial
bound gives at most $M h^i$ common open neighbors of each $i$-clique
for $i\le.42j$. Indeed use
$(e(t+j-i)/(j-i))^{j-i}$ and the tangent to $u\log(et/u)$ at
$u=j$. Furthermore $\log(M/n)\le j\log P+o(j)$ by Stirling.

For arbitrary sets $U,V$ each of size at least $M\exp(-Dj)$, where
$D=1.01P$, the open cross density $p$ satisfies
$$
 p\le h\exp(4.85P). \tag{2}
$$
For a proof we can assume $p\ge h$. Apply the
[center sampling inequality](sparse-clique-moment.md#sampling-centers)
with centers in $U$, uniform weights on $V$ and
$r=l=\lfloor.42j\rfloor$. The atom loss $D_r(t)/|V|$ is at most
$p^l/2$ eventually, since $\log D_r(t)\le rL+O(j)$ and
$.84+1.01\cdot.15<1$. Successive exposure gives
$C_r\le e^{Dj(r-1)} h^{\binom r2}$. The lower clique constant there
satisfies $\log(h^{\binom r2}/c_r(t))=O(j^2)$ by summing
$i\log(3h(t+r)/i)$ for $i<r$. Using $H_r/|U|\le e^{Dj}h^r$,
taking logs and dividing by $rl$ gives
$$
 \log(p/h)\le Dj(1/r+1/l)+O(1)
 \le (2\cdot1.01/.42+o(1))P<4.85P .
$$

We will maintain $\sum_x\mu(x)^2\le e^{(12+1.004P)j}/n$. Then
every probability law $\rho\le e^{10j}\mu$ has
$$
 \mu\{i:\mathbb E_{x\sim\rho}A_{ix}>Cq\}\le e^{-j}. \tag{3}
$$
Here $A$ includes loops. If the exceptional set is larger, condition
$\mu$ on it. Both resulting laws (this conditional law and $\rho$)
have squared mass at most $e^{(32+1.004P)j}/n$. Discard atoms above
$e^{(40+1.004P)j}/n$ for each and renormalize, losing mass at most
$e^{-8j}$ per side. The resulting laws have maximal atom at most
$1/\lceil M e^{-Dj}\rceil$, because $.006P-\log P-40\to\infty$.
They are mixtures of uniform laws on sets of this size by the
extreme points of the capped simplex. Thus (2) applies, and the
diagonal and discarded mass together cost $o(q)$. This contradicts
the defining lower bound $Cq$.

## Paying only for large observations

We need the [two-table square-root proof](square-root-information.md)
uniformly in this growing $C$. The following argument uses the
[average-cost idea](sparse-entropy.md) in a bounded setting. For
any two tables between zero and $A/q$ entrywise, with row means
at most 2, take $H=j$, feature bound $1/q$, identical column
matching and test $\mu(x)\mu(y)A_{xy}/(2q)$, after trimming to
degrees at most $2q$. This test has dominated marginals and
$R=\log(1/(2q))$. The positive residual bound needed in place of
(2) of the square-root proof is
$$
 O(C\log j/\sqrt j) \tag{4}
$$
with an absolute constant, for the same deterministic averaged clipped
predictions chosen separately for every table.

Here are all changes to that proof. The energy of a channel of
cost at most $j$ is at most $2C+1$ by (3), since on the good part
$A_z^2\le C A_z$ and every posterior profile $A_z$ has mean at most 2.
Use penalty $16(2C+1)l/j$ instead. The refinement gain is now at most
$O(C(1+d)/j)$ for added cost $d$. No alphabet reduction is needed.
As before, restrict the labeled pairs to positive residual inner product
$K$ and remove pairs with raw inner product above $2C+1$.
The latter have exponentially small cost by (3) applied to the
second row law conditioned on the offending rows for fixed first
row. Indeed their mean inner product would otherwise be at most
$2C+q^{-2} e^{-j}$. The retained pairs have $K\le10C^2$
using $|r-a|,|s-b|\le2C$ for the two residuals and raw rows.

Use the same fixed tilt $\epsilon=1/(4C)$ and take
$N=\lceil C\sqrt j\rceil$ observations. The information identity
and telescoping in (6) of the earlier proof, with retained mass $m$,
give
$$
 m\mathbb E_* K
 \lesssim \frac{C^2(1+R)}{N}+m(G_X+G_Y)+e^{-\Omega(j)} . \tag{5}
$$
The factor $C^2$ comes from dividing the information term by
$\epsilon^2$. The predicted-mean term already has that same factor
$\epsilon^2$ before division. All polynomial factors in the clipping
errors are absorbed by the exponential. As before one can discard
$m<e^{-j/4}$ outright.

To charge the transcript cheaply, split each factor
$1+\epsilon r=(1-\epsilon r_-)+\epsilon r_+$ and likewise for $s$.
For a fixed retained pair, the product of the first pieces, divided
by $1+\epsilon^2 K$, has density at most one relative to the column
law. Call this component light. The complementary component has
density at most $4/q^2$ and mass at most $4/C$. Indeed
$r_+\le a+2$, $s_+\le b+2$ and
$\int(a+2)(b+2)\le 2C+13$. Thus the complementary mass is at most
$8\epsilon+(2C+13)\epsilon^2\le4/C$. The component flags can be
sampled independently across observations conditional on the pair.

In the proposed refinements report the transcript only if at most
$\lceil20\sqrt j\rceil$ components are non-light. The omitted
probability is $e^{-\Omega(\sqrt j)}$ uniformly by the binomial
tail bound, since the mean is at most $5\sqrt j$ eventually.
The **subprobability** of reported transcripts has density bounded
by
$$
 \sum_{a=0}^{\lceil20\sqrt j\rceil}
 \binom Na (4/q^2)^a=\exp(O(\sqrt j\log j))
$$
relative to the original product column law. Thus the additional
cost including the success flag and partner label is
$d=O(\sqrt j\log j)=o(j)$ just as in the
[refinement argument](square-root-information.md#the-pairing-argument).
For the prediction gain, first imagine retaining all transcripts and
the good/bad flag. Conditioning on this extra flag can only increase
the gain by Jensen. Dropping the bad branch loses at most
$4q^{-2}e^{-\Omega(\sqrt j)}$ in the unnormalized gain on each side.
The information identity itself used the **full** transcript.
This proves $m(G_X+G_Y)\lesssim C\log j/\sqrt j$, as needed in (5).
Apply Jensen to average the clipped predictions over the label
conditional on the row. This proves (4).

## Selection and closure

Use the [exact geometric correction](sparse-survivors.md#exact-normalization)
with $s=Cq=o(1)$ and (4) for every pair of tables it produces.
Thus $\mathbb E A_{xy}(K_{xy})_+\lesssim q^3 C\log j/\sqrt j$
where now $K_{xy}$ denotes the inner product of the two centered
survivor factors. The second moment needs a uniform estimate.
Each uncentered prediction there has column average at most 2.
Consequently $\sum_{a\ge1}h_a$ has supremum at most $s/(1-s)$
and row mean at most $2q/(1-s)$. The row normalizer is $1+O(q)$.
On surviving entries the integrated squared deviation from one
is therefore $O(Cq^2)=o(q)$ uniformly. Deleted entries contribute
exactly the degree $d_x$.

Use the [squared-mass potential](compensated-drift.md#paying-for-the-concentration-of-weights)
with coefficient $n\exp(-10j-1.004q b)$ after $b$ pivots.
Maintain potential at most $1.001q$, and trim vertices above
degree $1.002q$. The coefficient is greater than one throughout,
since $\log n\ge j(L-\log P+o(1))$ and $P\le.15L$.
The same trimming inequality applies. The potential implies the
squared-mass bound used in (3) because $qt=Pj$.
After trimming, the survivor second moment is at most $1+1.003q$,
which is paid for by the decay of the coefficient. The cumulative
increase relative to $q$ over $t$ steps is at most an absolute
constant times
$$
 \frac{t q^2 C\log j}{\sqrt j}
 \le \frac{P^2 C}{X}
 =P^2 X^{-.02}=o(1).
$$
Since the initial potential is at most $q+1/n+e^{-10j}$, the
induction closes. The $t$ selected vertices are independent, a
contradiction. This completes the row induction.

## Keeping all the earlier divisors, including for books

A stronger form retains the [repeated-doubling product](renewed-marks.md)
and carries forward its book multiplier. Use the notation there,
$M_0=\lfloor a\sqrt{t/(\log t)^3}\rfloor$, $D_0=2M_0\log t/5$,
$J=M_0+2$ and $V_{M_0}$ its unrounded product. For $j>J$ put
$$
 P_j=\tfrac15\log(t/(j^{3/2}\log t)),\qquad
 d_j=\max\left\{D_0,\frac{t(j-1)P_j}{t+j-2}\right\},\qquad
 Z_k=V_{M_0}\prod_{j=J+1}^k\frac{t}{d_j}.
$$
For $k\ge J$ with $X\to\infty$, the draft gives
$$
 R(k,t)\le\lceil Z_k\rceil,\qquad
 R(B_{k-2,s},K_t)\le\left\lceil(3/4+o(1)) Z_k\right\rceil,\qquad
 s=\lfloor t/\sqrt{2\log t}\rfloor .
$$
Here $B_{m,s}$ is a clique of size $m$ joined to $s$ pages. Edges
among pages are unrestricted in a copy. The factor is a comparison
to the common product envelope.

For a proof use $\theta=1$ for cliques and the same $\theta(t)\to3/4$
as in the [book induction](renewed-marks.md#holding-the-divisor-fixed).
The expression $t(j-1)P_j/(t+j-2)$ increases up to the final row.
Indeed the logarithmic derivative times $j$ is
$j/(j-1)-j/(t+j-2)-.3/P_j>0$ eventually. So the old continuation
with constant divisor $D_0$ supplies all rows through the last
one where that term wins, including the initial product.
For each subsequent row run the proof above with $P=P_j$ and
$n=\lceil\theta Z_j\rceil$. The preceding unrounded order divided
by $\theta Z_j$ is $d_j/t\le P_j j/t$. In the book case adjoining
a vertex to the spine proves the required link exclusion.

Only two size estimates need checking.

* For $i\le .42j$, the book remaining in a clique link has spine
  $b=j-2-i$. The elementary two-color recursion bounds its Ramsey
  number by $s\binom{t+b-1}{b}$, starting with $s$ at spine zero
  and one at red target one. This is at most $s$ times the binomial
  bound for the clique on $j-i$ vertices. Thus multiply the old
  link envelope $M$ by $t$, at log cost $o(j)$.
* The order satisfies $\log n\ge jL-o(jP_j)$. Indeed each divisor
  through $J$ is at most $O(j\log t)$, and each later one through
  $j$ is at most $O(jP_j)$ by monotonicity on the active portion
  and $D_0\le jP_j$. The initial $O(J\log\log t)$ log loss is
  $o(jP_j)$ uniformly. For $j\le t^{.55}$ use $P_j\gg\log t$,
  and for $j>t^{.55}$ use $J/j=O(t^{-.05})$. Also
  $j\log P_j=o(jP_j)$. Consequently
  $\log(tM/n)\le o(jP_j)$, and the squared-mass coefficient
  remains greater than one. In the atom cutoff use
  $.006P_j-40-o(P_j)\to\infty$.

All other bounds apply verbatim with $X_j=t/(j^{3/2}\log t)\ge X$.
In particular $P_j^2 X_j^{-.02}=o(1)$ uniformly. This proves the two
product claims. The gain relative to the frozen continuation is the
product of $D_0/d_j$ on the active rows. At $k\asymp\sqrt t$ the
new divisor on late rows is of order $\sqrt t\log t$ whereas the
frozen one is of order $\sqrt{t/\log t}$.

The [rational checks](../../experiments/exchanges/ratio_hybrid/cross_checks.py)
cover the scalar margins. They do not verify the asymptotic argument.
