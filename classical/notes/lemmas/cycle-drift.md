# Following triangles and four-cycles together

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Proof flow · [Triangle argument](inverse-drift.md) · [First common column](first-common-column.md)

**Proposed two-color bound.** Use natural logarithms. For a sufficiently
large absolute constant $C_0$ put
$$
 Y_j=\frac{t}{j^{3/2}\sqrt{\log t}},\qquad B_j=\log Y_j,\qquad
 P_j=\frac{B_j-C_0}{2}.
$$
If $k,Y_k\to\infty$, the draft gives
$$
 \boxed{R(k,t)\le
 \left\lceil\binom{t+k-2}{k-1}P_k^{-(k-2)}\right\rceil .} \tag{1}
$$
Use $k-1$ in place of $k-2$ for $t\le k^3$ and any fixed
polynomial power above the cutoff. At $t\sim k^{1.88}$ this gives
$.19\log k-\tfrac14\log\log k+O(1)$ as divisor. At
$t\sim k^{3/2}(\log k)^\gamma$ with fixed $\gamma>1/2$ the divisor
is $(\gamma-1/2)(\log\log k)/2+O_\gamma(1)$. The threshold
$Y_k\to\infty$ is unchanged. Relative to the [common column divisor](common-column-divisor.md)
at the same exponent the ratio of unrounded orders is
$\exp[-(1+o(1))k\log B_k/B_k]$. This comparison is asymptotic.

The [triangle-only proof](inverse-drift.md) leaves a loss
$\tfrac12\log B_j$ inside $2P_j$. Its marked test spends
$O(\log C)$ nats of pair information. Observing a common neighbor
first would reduce that cost, but the reference distribution now
counts four-cycles. The remedy is to monitor the two statistics with
**one denominator**. Closing the four-cycle estimate requires a
five-step walk in the reference. A degree bound controls it by
the same fourth moment.

## Statistics and predictors

Use the [trimmed state](inverse-drift.md#one-trimmed-state) with
law $\mu$, looped adjacency $A$, $T=A/q$, degrees at most $2q$,
diffuse constant $C\ge2$, $Cq=o(1)$, $1/q,C$ polynomial in $j$.
Products $T^a$ denote operator powers on $L^2(\mu)$, with kernels
relative to $\mu$. Set
$$
 \tau_x=(T^3)_{xx},\quad \sigma_x=(T^4)_{xx},\quad
 \tau=\operatorname{tr}T^3,\quad \sigma=\operatorname{tr}T^4,
 \qquad S=1+\tau+\sigma,\qquad \epsilon=\sqrt{\log j/j}.
$$
All densities count ordered walks with possible repeated vertices.
They are nonnegative. We have $\|T\|_{\rm op}\le2$ by the two degree
bounds. The diffuse overlap estimate gives $(T^2)_{xy}\le2C+1$
except on mass $e^{-10j}$ in $y$ for each $x$. Since
$\int(T^2)_{xy}\,d\mu(y)\le4$, this gives $\sigma_x=O(C)$,
and the same argument gives $\tau_x=O(C)$.

Use [biased prediction](inverse-drift.md#biasing-the-energy-without-changing-posterior-means)
with $b_x$ the upward dyadic rounding of $1+(\tau_x+\sigma_x)/S$.
Again $\mathbb E b_x\le4$. Include $b_x$ and the row mean bin in
each private label. The original posterior given its own label is
unchanged by this bias. Thus the refinement and clipping bounds
there hold without alteration. In particular the averaged clipped
prediction $p(x,i)$ of any table $0\le a\le T$ is dominated by
$(K_a T)(x,i)$ for a nonnegative Markov operator $K_a$ of norm
at most one. Indeed $K_a$ sends a row to its label and draws
another row from the original posterior at that label. It is
the product of a conditional expectation with its adjoint.
The mean-bin identity (2) of that proof holds as well.

## Tests on pairs in a cycle

Take an ordered cycle of length $h=3$ or $4$ and two distinguished
vertices $x,y$. Denote the remaining one or two vertices by $z$.
Test by its product of $T$ entries divided by $S$, against independent
draws from $\mu$ on all vertices, with independent private labels
$Z,W$ given the distinguished vertices. Denote this sublaw by $\pi$.
Its mass is at most one and its endpoint marginals are dominated
by $b_x\mu(x),b_y\mu(y)$, including the same conditional labels.

Let $a,a'$ be two feature tables dominated by $T$. Write
$p_Z,r_W$ for their clipped label predictions, $R=a_x-p_Z$,
$R'=a'_y-r_W$. For any fixed mark functions $0\le l_z(i)\le4$,
$$
 \int\left(\mathbb E_i l_z(i)R(i)R'(i)\right)_+\,d\pi
 \le O(C\epsilon). \tag{2}
$$
The bound includes $l_z=1$. It holds for deterministic averaged
predictions by Jensen. All mark functions may be chosen after
the channels are constructed.

### Adjacent distinguished vertices

Write the cycle product as $T_{xy}D(x,y,z)$, where $D$ is the
remaining path of length $h-1$. Given the marks its factors
separate on $x,y$. Under the column weight $l_z$ let $H,L,N,G$
be respectively the raw-raw, raw-predicted, predicted-raw and
predicted-predicted inner products. Then the tested quantity before
the positive part is $K=H-L-N+G$. As in the triangle argument,
discard an exponentially small contribution with raw overlap
above $4(2C+1)$, since the cycle density is polynomially bounded.
Keep $K>0$ and split dyadically into
$$
 U\le V=1+H+L+N+G<2U,\qquad U\le 50C .
$$
The other three overlaps are each at most $8C$. Work in a part of
mass $m\ge e^{-j/8}$ normalized to a probability law. The smaller
parts cost exponentially little in total.

Sample a first outcome $J$ from the column measure and a separate
unit atom, with masses $l_z(i)(a_x(i)+p_Z(i))(a'_y(i)+r_W(i))$
and one, divided by $V$. The reference takes the original labeled
rows and marks independently and weights their product and the
outcome measure by $D$ times the same unnormalized masses.
Its total mass $Z_*$ satisfies
$$
 Z_*\le 2^{h-1}+
 4\left\langle T^{h-1},(I+K_a)T^2(I+K_{a'})^*\right\rangle_{\rm HS}
 \le 8+32\sigma\le40S. \tag{3}
$$
Indeed the first term bounds the dummy atom. Average over labels
independently before applying the pointwise domination above, and
integrate out the marks for the second term. The Hilbert–Schmidt
norms of $T^2,T^3$ are at most $\sqrt\sigma,2\sqrt\sigma$
respectively, and both Markov operators contract. The comparison
law after normalization has conditionally independent endpoints
given $F_0=(Z,W,z,J)$. The likelihood ratio of the experiment
to that law is at most $Z_* T_{xy}/(mSV)$. Thus
$$
 I(X;Y\mid F_0)\le \mathbb E\log T_{xy}+\log(40/(mU)).
$$
This is where the $S$ in the denominator cancels the cost in (3).

Now use $n=\lceil1/\epsilon\rceil$ further observations, with
column mass $l_z a_x a'_y$ and three atoms $2U-L,2U-N,G$,
normalized by $4U+K$. Positivity after recombination holds since
$L,N$ each involve a single unknown endpoint and are below $2U$ on
the respective conditional supports. As in the
[marked information proof](inverse-drift.md#a-test-with-a-marked-third-vertex),
all outcome densities cost $O(\log j)$ relative to fixed references.
The two label costs are at most $j/8$ each, and the marks and test
density cost only $O(\log j)$. Thus the posterior comparison at the
last history gives
$$
 I(X;Y\mid F_n)\ge \mathbb E\log T_{xy}-\log(2C+o(1)).
$$
For clarity, the joint density relative to independent endpoints and
the history reference is at most $m^{-1}e^{j/4+O((n+1)\log j)}$.
Discard histories of reference-relative density below $e^{-j/8}$
when estimating the posterior product integral. They have probability
at most $e^{-j/8}$ and $T$ has polynomial height. Elsewhere the two
posterior likelihoods are at most $e^{3j/4}$ and diffuseness applies.

The one-observation identity and telescoping now give a contribution
at most a constant times $mU\log(100 C/(mU))/n$ plus the two
integrated squared posterior gains. The product of posterior means
is integrated against $l_z\mu$, so Cauchy–Schwarz costs at most twice
the sum of the original squared norms. As in the
[common column summation](first-common-column.md#terminal-law-and-summation)
the sum of the information numerators is $O(C)$, by writing
$U=50Cs$ and using $\sum s\le2$, $\sum m\le1$ and
$x\log(1/x)\le1/e$. Report all successful parts in one refinement
by including their scale, partner label, marks and outcomes. The
cost is $O((1+n)\log j)$ using the unnormalized sublaw and biased
prior as in the triangle argument. The integrated squared gains
are $O(C(1+n)\epsilon^2)$. This proves (2) for adjacent pairs.

### Opposite distinguished vertices

Given the other two vertices of the four-cycle, the unselected
endpoint law already factors. More explicitly use the **whole**
four-cycle test as the reference after normalization by its mass
$\sigma/S$. Restricting to positive overlap of retained mass $m$
can give initial conditional information at most
$\log((\sigma/S)/m)\le\log(1/m)$ by divergence. No conditioning
on a first common column is needed. Use the same $n$ observations
with the two dummy subtractions now from $16C$, total $32C+K$.
The information drop is at most the initial information by
nonnegativity. Since $m\log(1/m)\le1/e$, this again costs
$O(C/n)$ and the same refinement bound proves (2).

## Growth and stopping

Use exactly the survivor factors of the
[triangle deletion process](inverse-drift.md#one-pivot-of-the-two-statistics)
with our biased channels. The signed first-table estimate (5) there
continues to hold. Its proof uses the edge sublaw dominated by
the original marginals, the bias bounds, and the exact raw edge
integral $\tau/2$. The remaining edge terms use the previous
unmarked bound. Thus, with $p=\mathbb E T$, $s=Cq$,
$P\to\infty$, $\log C=O(P)$, up to exponentially small errors,
$$
 \begin{aligned}
 \mathbb E p'-p &\lesssim q^2\epsilon
    [C/P^6+(1+\tau+C\epsilon)P^7+sC\sqrt P],\\
 \mathbb E S' &\le S(1+O(q^2 C\epsilon)).
 \end{aligned} \tag{4}
$$
For the second line expand the product of $f_i=1+h_i$ on the
vertices of either cycle in a fixed order. The exact remainder after
the constant and linear terms is
$$
 \sum_{a<b}h_a h_b\prod_{c>b} f_c.
$$
Each monomial is grouped by its first two indices. The linear
terms vanish by row normalization. The remaining factors are mark
functions bounded by four, so (2) bounds each term after summing
the nonnegative geometric series coefficients in the two differences.
Errors in restoring row and column normalization are exponentially
small by the mandatory bins, also for four factors since all are
bounded and the test weight has polynomial height.

Apply [the same stopped process](inverse-drift.md#stopping-and-trimming)
with $P=P_k\le P_j$ on active rows $t\le j^3$.
Use the unchanged squared-mass coefficient and credit, now stopping
at $S>e^P$ instead of the triangle stop. With $D$ the product of the
retained masses from trims, $D^4 S$ cannot increase on trimming.
As before $C_v=C_2(1+w_v)e^{2u_v}$, $u_v=Pv/t$, $w_v=P-u_v$.
Here $Pe^{2P}/Y_j$ need not be bounded. Instead
$$
 e^{2P}/Y_j\le e^{-C_0},\qquad
 \max C_vq=O(P/\sqrt{j\log t})=o(1/P).
$$
Thus the second moment is still paid, and the expected loss of
credit is at most
$$
 O\left(\frac{Pe^{2P}}{Y_j}
 [P^{-6}+P^7\epsilon+\sqrt P\max C_vq]
 +\frac{P^9(1+e^P)}{Y_j}\right)=o(1/P).
$$
This uses $\sum C_v=O(te^{2P}/P)$ as before. The initial
$S=O(P)$ by the overlap bounds. At termination
$$
 \mathbb E[D^4 S]\le O(P)\exp[O(P e^{2P}/Y_j)]\le e^{P/2}
$$
for $C_0$ large. Consequently paths stopped for large $S$ with
$D\ge P^{-2}$ have probability at most $P^8e^{-P/2}$. Those with
smaller $D$ contribute $O(P^{-2})$ credit. Failure of the edge
potential leaves no credit, whereas its expected terminal value
is at least $.09/P$. This proves existence of a successful path.

The [frozen induction and half-product seed](common-column-divisor.md#two-uses-of-deletion)
apply unchanged because $P_j$ decreases and $P_j\le.375\log(t/j)$
on active rows. This proves (1). The same argument carries the
book and join multipliers where the corresponding link caps hold.
The calculation uses the earlier clique supersaturation estimate,
which already follows from the weaker deletion argument. There is
no recursion through the present conclusion.

The exact local diagnostic
passed in job `cycleinfo17a`. Three looped six-vertex
examples with two private channels tested six path reference
normalizers, the opposite endpoint product identity and 27,216
survivor expansions. This does not check the stopping argument,
the information estimates or the Ramsey induction.

All probabilistic and graph implications are mathematical drafts.
The fourth moment controls the reference normalizer in (3).
A further gain in the leading constant would require controlling
the actual growth of the cycle densities more accurately than (4)
or obtaining a stronger density bound.
