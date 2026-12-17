# Shore imbalance on a single host

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

17 December 2026 · Mathematical draft, outside Lean · Factorial gap · Disagreement trees

**Outcome.** For the compact-activity tests there is a converse. Uniform
edge counts on linear sets already imply the integrated vanishing of the
activity square. Under a stronger two-step mixing
condition and a local four-walk bound, a fixed host forces the Gaussian
law at **every** fixed positive activity. Above one, a unique giant carries
the entire missing variance and has the required folded normal limit.
The hypotheses hold after deleting $o(n)$ vertices from a putative
four-clique equality sequence, using the [uniform links draft](uniform-links.md).
They also hold on [actual ordered flag hosts](#an-actual-four-clique-free-example)
with the required edge codegrees and large independent sets.
Thus these tests are compatible with one deterministic host and repeated
independent samples. The argument yields **no strict gain**. The existence
of a host satisfying all the Ramsey hypotheses remains open.

**Proof flow.** First turn uniform cuts into a law of large numbers by
revealing a sample in random order. For the pointwise question, control
the error of an equation for the mean occupancy at a precision finer than
one standard deviation. Next count fixed trees after thinning. Connect
the large retained pieces by exposing the two hidden samples. Finally
bound the contribution of intermediate components by a uniform
partition-function estimate. This last step matters because even a
vanishing fraction of the vertices could in principle carry positive
variance.

## Uniform cuts force a vanishing integral

Let $D\to\infty$, $r=n/D\to\infty$, $\Delta\le D$ and suppose, uniformly
over vertex sets $A,B$, that
$$
 e_{\rm ord}(A,B)=D|A||B|/n+o(nD).
 \tag{1}
$$
There are no clique or independence hypotheses in this section. Use
$\lambda=z/D$, $z=w e^w$ and write $I$ for a hard-core sample, $K=|I|$,
$U=V\setminus N[I]$, $X=|U|$, $Y=2e(U)$ and $B_0=K-\lambda X$.

Give each member an independent uniform time in $[0,1]$. Let
$\mathcal F_s$ be the history through time $s$, $V_s$ the indicator
vector of the vertices still available and $h_s=\mathbb E[V_1\mid
\mathcal F_s]$. The **arrival intensity** at vertex $x$ is
$$
                   \lambda h_s(x).
 \tag{2}
$$
Indeed, given the history the hidden set has activity $(1-s)\lambda$
on the available graph. Its inclusion probability at $x$ is
$(1-s)\lambda h_s(x)$ by deleting $x$, and a hidden time has density
$1/(1-s)$ at $s$. In intensity integrals use left limits.

For any available set $W$, summing positive and negative discrepancies
separately gives $\sum_{x\in W}\big|d_W(x)-(D/n)|W|\big|=o(nD)$.
By (2) the sum over all arrivals of
the absolute errors in replacing $1+d_W(x)$ by $|W|/r$ has expectation
$o(n)$. Iterating the contraction $u\mapsto(1-1/r)u$ gives
$$
                 X/n=e^{-K/r}+o_{L^1}(1).
$$
Here $\mathbb E K\le zr$. The exact identities
$\mathbb E B_0=0$, $\mathbb E B_0^2=(1+\lambda)\mathbb E K+
\lambda^2\mathbb E Y=O(r)$ imply $K/r\to w$ in probability and mean,
by the unique solution of $a=z e^{-a}$. By (1), $Y/(nD)\to e^{-2w}$
in mean. All these estimates are uniform for $w$ in a fixed compact
positive interval, by applying the argument along every convergent
sequence of parameters in the interval.

Put $a=\mathbb E K/r$ and $E_t(w)=r^{-1}\mathbb E(K-\mathbb E K-
B_0/(1+w))^2$. Differentiating in $\log z$ and using
$\operatorname{Cov}(K,B_0)=\mathbb E K$ gives
$$
 E_t(w)=\frac{d a}{d\log z}-\frac{w}{1+w}+o(1).
$$
Since $dw/d\log z=w/(1+w)$, the integral of this nonnegative square
over every compact positive interval vanishes. This proof only uses
(1), the degree bound and the two diverging scales. In particular it
applies directly to the **untrimmed** hosts in the uniform links draft.
A lower bound for the integral from any family of Ramsey assumptions
would also have to rule out (1) together with those assumptions.

## Stronger hypotheses and the single-host theorem

Write $A$ for adjacency, $C=A+\mathrm{Id}$ for closed neighborhoods,
$P=C/D$, $\Pi=\mathbf1\mathbf1^\top/n$, and use the maximum absolute
row sum for $\|\cdot\|_\infty$ on matrices. Assume
$$
 \|P\mathbf1-\mathbf1\|_\infty+\|P^2-\Pi\|_\infty=o(1),\qquad
 r/D=o(1).
 \tag{3}
$$
With $c_{xy}=(C^2)_{xy}$ define
$$
 \gamma=\max_x\frac{\sum_y c_{xy}^2}{D^3},\qquad
 \rho=\max_x\frac{(C^3)_{xx}}{D^2},\qquad
             \gamma+\rho=o(r^{-1/2}).
 \tag{4}
$$
Keep $D,r\to\infty$ and $\Delta\le D$. All assertions below concern
a deterministic sequence of such hosts. For any fixed $w>0$ we obtain

1. $(K-\mathbb E K)/\sqrt r$ tends in law and moments to
   $N(0,w/(1+w))$, and $E_t(w)\to0$.
2. For two iid samples, if $w>1$, with $q$ the smaller solution of
   $q=e^{-w(1-q)}$ in $[0,1]$, the largest disagreement component
   $H_*$ has $|H_*|/(2r)\to w(1-q)$ in probability. The second largest
   has size $o_P(r)$.
3. Write $d(H)=|I\cap H|-|I'\cap H|$ and
   $v_* = w(1-q)/((1+w)(1+wq))$. Then for $w>1$,
   $$
     \frac{d(H_*)}{\sqrt{2r}}\ \Longrightarrow\ N(0,v_*),\qquad
     \frac{\mathbb E d(H_*)^2}{2r}\longrightarrow v_*.
     \tag{5}
   $$
   Ties are resolved without seeing orientations. In particular the
   absolute imbalance has the folded normal limit. For $w\le1$ there
   is no positive limiting vertex or variance mass at diverging orders.

### Why these hypotheses apply at four

Suppose $n\sim t^3/(2L^2)$, $D\sim t^2/L$, $L=\log t$, $\alpha<t$,
$G$ is $K_4$-free and $D$ is a degree ceiling. Use (1) and the uniform
pair codegree conclusion of [uniform links](uniform-links.md). Together
with near-regularity they give $\sum_{x,y}|(P^2)_{xy}-1/n|=o(n)$,
since the normalized codegrees tend to one in probability and their
mean tends to one. The diagonal terms and the switch to closed
neighborhoods cost $O(n/D)$ in this sum.

Discard an initial $o(n)$ vertices to make the row errors and degree
deficits outside them uniformly $o(1)$ in normalized units. Starting
with this discarded set, repeatedly discard any vertex having more
than $\epsilon D$ neighbors already discarded. Choose $\epsilon=o(1)$
sufficiently slowly that the initial count is $o(\epsilon n)$, the
cut error in (1) is $o(\epsilon^2 nD)$, and $\epsilon n\to\infty$.
The procedure cannot reach $\lfloor\epsilon n\rfloor$ vertices. At
that size the ordered internal count would be at least
$(2-o(1))\epsilon^2 nD$, violating (1). On the remaining graph each
retained row loses $O(\epsilon)$ in two-step mass, by counting the
first or second step into the discarded set. Changing $n$ by $o(n)$
therefore gives (3) with the same $D$.

For every vertex $x$ the open codegrees $a_{xy}=(A^2)_{xy}$ satisfy
$$
 \sum_y a_{xy}^2\le t(D^2+Dt^2).
$$
Indeed the greedy independence bound gives $a_{xy}^2\le
t(a_{xy}+2e(N(x)\cap N(y)))$. Summing the edge term counts, per edge
of $N(x)$, at most $t$ possible $y$, and $2e(N(x))\le Dt$. Passing
to closed neighborhoods adds $O(D^2)$ in the bound up to constant
factors. Also $(C^3)_{xx}=O(Dt)$. Thus $\gamma=O(L/r)$ and
$\rho=O(1/r)$, sufficient for (4). These estimates hold on all
induced subgraphs with the original degree ceiling. The pruning
keeps the putative factorial coefficient and both Ramsey exclusions.

### An actual four-clique-free example

The [ordered flag and word construction](flag-link-cuts.md#a-construction-matching-the-three-intersection-scales)
can meet (3)–(4) simultaneously with its original conclusions.
In particular it realizes all the single-host limits in this note
while every edge has an independent common neighborhood of size
$(1+o(1))t$. This assertion needs two extra uniformity checks because
the construction only states the generic pair estimate in probability.

Use its field order $Q$, word length $m=\lfloor(\log 2)Q^2\rfloor$,
$B=(1-1/Q)^m$, $B/Q\sim 2L/t$ and $L\sim Q\log 2$. Conditional on
the flag and word at $x$, independently for each $y\ne x$ the flags
are generic and the number $R$ of equal coordinates obeys
$|R/Q-\log 2|\le Q^{-1/4}$ with probability $1-o(1)$ uniformly in
$x$. Indeed a forbidden incidence costs $O(1/Q)$ and
$R\sim\operatorname{Bin}(m,1/Q)$. Binomial concentration and a union
bound show that each $x$ has only $o(n)$ exceptional $y$. On all
generic pairs with this word estimate the conditional common-neighbor
means are $(1+o(1))n(B/Q)^2$ uniformly. Conditional independence of
the remaining positions and $n(B/Q)^2\sim2t\gg\log n$ give the same
estimate for all these counts simultaneously. Together with uniform
degrees $(1+o(1))D$, $D=t^2/L$, this gives the absolute row error in
(3) by summing the negative part first and then using the row total.

For all distinct pairs, including the exceptional ones, we can
also ensure $R\le C_0 Q$ simultaneously for a large fixed $C_0$.
The binomial bound $(em/(C_0 Q^2))^{C_0 Q}$ beats $n^{-2}$ since
$\log n=(3\log 2+o(1))Q$. The word avoidance formula in the same
construction now bounds the common-neighbor probability by $O(B^2)$
even on ignoring the flags. Another conditional concentration and
union bound gives $c_{xy}=O(nB^2)=O(Q^2t)$ for all $x\ne y$.
The row sum of $c$ is $O(D^2)$ and the diagonal is $O(D)$, giving
$\gamma=O(Q^2/r)$. The edge codegree bound gives $\rho=O(1/r)$.
Thus (4) holds, and one may choose deterministic realizations for
all these estimates together. A coordinate class is independent
of size at least $n/Q\gg t$, so these hosts violate the decisive
global cap.

## The mean size to within a standard deviation

This section proves the stronger estimate
$$
 \mathbb E K=\lambda\sum_x f_x+O(r(\gamma+\rho)),\qquad
              f=\exp(-zPf),\quad \|f-e^{-w}\mathbf1\|_\infty=o(1).
 \tag{6}
$$
The exponential acts coordinatewise. All bounds are uniform on compact
positive parameter intervals. In particular the error in (6) is
$o(\sqrt r)$. The estimate is relative to the deterministic solution
$f$. Approximate regularity alone supplies no such rate for its
distance from the constant vector.

**Linear algebra.** Set $R=P-\Pi$. By (3),
$\|R^2\|_\infty=o(1)$, so $\|R\|_2=o(1)$ in spectral norm by symmetry.
This implies (1) and $P\ge-o(1)\mathrm{Id}$ in quadratic forms.
The inverse of $\mathrm{Id}+wP$ is bounded in maximum row sum and
column sum. For instance
$(\mathrm{Id}+w\Pi)(\mathrm{Id}+wR)$ differs from it by $o(1)$
in both norms, and use
$(\mathrm{Id}-wR)(\mathrm{Id}-w^2R^2)^{-1}$ for the second inverse.
At $p\mathbf1$, $p=e^{-w}$, the map $g\mapsto g-\exp(-zPg)$
has residual $o(1)$ and derivative within $o(1)$ of
$\mathrm{Id}+wP$. Its second derivative is bounded in the maximum
norm on a fixed small ball. Subtracting the map multiplied by
$(\mathrm{Id}+wP)^{-1}$ from the identity therefore gives a
contraction mapping a sufficiently small ball about $p\mathbf1$
into itself. This specifies a unique nearby smooth branch $f$.
The inverse of $\mathrm{Id}+z\operatorname{diag}(f)P$ has the same
two uniform bounds.

**Fluctuations of all available degrees.** Write $q_s=\exp(-szPf)$,
$e_s=V_s-q_s$, $\widehat e_s=\mathbb E[e_1\mid\mathcal F_s]$.
Using (2), a jump at $x$ removes $\operatorname{diag}(V_{s-})C_{\cdot x}$.
Thus for the compensated vector martingale $M$ we have
$$
 dV_s=-z\operatorname{diag}(V_s)P h_s\,ds+dM_s.
$$
Here the drift at $y$ uses all arriving $x$ in $N[y]$. Variation
of constants gives $e_s=N_s+u_s$, where
$$
 \begin{aligned}
 N_s&=\int_0^s\operatorname{diag}(q_{s-a})\,dM_a,\\
 u_s&=-z\int_0^s\operatorname{diag}(q_{s-a}V_a)P\widehat e_a\,da .
 \end{aligned}
 \tag{7}
$$
Products inside a diagonal are coordinatewise. For any deterministic
diagonal $T$ with entries bounded by one,
$$
      \mathbb E\|PTN_s\|_2^2\le z n\gamma .
 \tag{8}
$$
Indeed each projected jump in coordinate $y$ has absolute size at
most $c_{yx}/D$. Square, sum against intensities at most $z/D$
and integrate, using the second-moment identity for compensated jumps.

Put $J=\mathbb E\int_0^1\sum_y V_s(y)(P\widehat e_s)_y^2\,ds$.
Then $\mathbb E\|u_s\|_2^2=O(J)$ by Cauchy. Pair $u_1$ in (7) with
$P e_1$, take expectation and condition at time $s$. Since
$q_{1-s}$ is bounded below by a fixed positive constant, this gives
$$
 cJ\le-\mathbb E\langle u_1,P e_1\rangle
     \le o(1)\mathbb E\|u_1\|_2^2+
       (\mathbb E\|u_1\|_2^2\,\mathbb E\|PN_1\|_2^2)^{1/2}
$$
for some fixed $c>0$. The last step uses the lower spectral bound on
$P$. Absorb the first term and use (8) to conclude
$$
 J=O(n\gamma),\qquad
 \sup_s\mathbb E\|u_s\|_2^2+\mathbb E\|P e_1\|_2^2=O(n\gamma).
 \tag{9}
$$

**The aggregate bias.** In (7) at time one replace $V_s$ by
$q_s+e_s$ and take expectations. Since $q_{1-s}q_s=f$,
$$
 (\mathrm{Id}+z\operatorname{diag}(f)P)\mathbb E e_1
 =-z\int_0^1\mathbb E[\operatorname{diag}(q_{1-s}e_s)P e_1]\,ds.
$$
Each integrand has $\ell^1$ norm $O(n(\gamma+\rho))$. To see this,
test against any deterministic vector bounded by one. This gives
$\mathbb E\langle T e_s,P e_1\rangle$ with $T$ as in (8).
Expand $e=N+u$. Terms containing $u_s$ cost $O(n\gamma)$ by (9).
For the $N_s,u_1$ term move $P$ onto $TN_s$ and apply (8).
For the $N_s,N_1$ term take the cross variation of the two
deterministically weighted martingale integrals up to $s$.
A shared jump at $x$ contributes at most
$C_{\cdot x}^{\top} P C_{\cdot x}=(C^3)_{xx}/D$ in absolute value.
Its intensity is at most $z/D$, giving $O(n\rho)$ in total.
Apply the column-sum inverse bound and
$\mathbb E K=\lambda\mathbb E X$ to obtain (6).

**Gaussian law.** Let $m(z)=(z/D)\sum_x f_x$. Differentiating the
fixed point in $\log z$ gives
$$
 \frac{d m}{d\log z}=\frac zD\mathbf1^\top
       (\mathrm{Id}+z\operatorname{diag}(f)P)^{-1}f
       =r\left(\frac{w}{1+w}+o(1)\right).
$$
For fixed real $b$, integrate the mean at $ze^a$ minus the mean at
$z$ over $0\le a\le b/\sqrt r$, with the usual oriented integral for
negative $b$. This is exactly the log moment generating function of
$(K-\mathbb E K)/\sqrt r$ at $b$. By (6) the replacement by $m$
costs $o(1)$ and the integral tends to $b^2w/(2(1+w))$. Exponential
moments in both directions also give moment convergence. Substitution
into the activity square proves the pointwise assertion.

## Thinned trees and the giant

Take two iid samples with their independent reveal times. Their
intersection is empty with high probability, since
$n\lambda^2=O(r/D)=o(1)$. For all intermediate arguments one may
use the following bipartite graph even on the exceptional event. Its
two sides are the samples with time at most $s$, using separate copies
of a shared vertex, and an edge indicates a host edge or equality of
the two labels. On disjoint samples it is the disagreement graph at
time $s$. Denote it by $H_s$.

### Fixed components

For each fixed tree $T$ of order $j$ let $N_T(s)$ count components
of type $T$. Then
$$
 \frac{N_T(s)}{2r}\ \longrightarrow\
     \frac{(sw e^{-sw})^j}{|\operatorname{Aut}T|}
 \quad\text{in probability},\qquad 0<s\le1.
 \tag{10}
$$
Here are details of the thinning factor. For an induced bipartite
image $S=S_+\cup S_-$ of the tree, the probability of the prescribed
orientation as a component is
$$
 (s\lambda)^j\,g_s(S,S_+)\,g_s(S,S_-),\qquad
 g_s(S,F)=\mathbb E\big[\mathbf1_{\{F\subset U\}}
             (1-s)^{|N[S]\cap I|}\big].
$$
This follows by deleting the retained vertices of the image and
requiring that the other contacts all arrive later. The same identity
holds for the union of two disjoint nonadjacent images.

Over a uniform embedding, or two independent such embeddings with
disjoint nonadjacent images, we have for $0\le s\le1$ in mean absolute error
$$
          g_s(S,F)=\exp(-w|F|-sw|S\setminus F|)+o(1).
 \tag{11}
$$
To verify this, first note that $|\operatorname{Emb}(T,G)|\sim
nD^{j-1}$ by (3). The bounds on extra edges, neighborhood overlaps
and edges in $N[S]$ from the uniform embedding argument
apply since $\operatorname{tr}A^4\le nD^3\gamma$ and
$\operatorname{tr}A^3\le nD^2\rho$. For two independent images use
their $O_j(1/n)$ vertex marginals. Thus almost all images are induced,
all pair overlaps are $o(D)$ and $e(N[S])=o(D^2)$. Now condition on
the sample outside $N[S]$ and let $W$ be the available vertices
inside $N[S]$ before filling it. For almost all images and outside
configurations, $|W\cap N[x]|=(p+o(1))D$ for every $x\in S$.
Indeed this holds for the final available set by (9) and the vertex
marginal bound. The expected difference for each image vertex is
at most $\lambda(|N[S]|+2e(N[S]))=o(D)$ on good images by charging
contacts inside $N[S]$.

Conditional on the outside, the independent Bernoulli law on $W$ at
probability $\lambda/(1+\lambda)$ has probability $1-o(1)$ of
containing no edge. Its conditioning on that event is the required
hard-core law. Since the overlaps cost $o(D)$, the contact counts
at the image vertices are asymptotically independent Poisson variables
with mean $w$. This proves (11), including $s=1$ with $0^0=1$.

Multiplying the two factors in (11) gives $e^{-jw(1+s)}$, which
explains the parameter $sw$ in (10). The first and second factorial
moments follow by summing over embeddings and pairs of embeddings.
Noninduced copies or pairs with cross edges cost $o(1)$ of the
normalized sums by the embedding bounds and the upper bound
$(s\lambda)^j$ per prescribed orientation. Copies using the same
vertex on both sides only give the isolated pair of its two copies
and may be omitted throughout. Components of fixed order containing
cycles contribute $o_P(r)$ by the same spanning-tree argument.

For $u=sw$ let $y(u)$ be the smaller solution of
$y e^{-y}=u e^{-u}$, so $y(u)=u$ for $u\le1$. The tree sums give
vertex mass $y(u)$ and squared-imbalance mass $y(u)/(1+y(u))$ in
units $2r$. In particular the limiting vertex mass beyond fixed
orders tending to infinity is
$$
                         g(u)=u-y(u).
$$
The sums in disagreement trees
need the alternating path series only below its radius. At $u=1$
one takes the monotone limit of the coefficients weighted by squared
imbalance. Likewise the Gaussian division in that note takes $t$ to
infinity at fixed cutoff before sending the cutoff to infinity.
Both steps are valid in that order.

### Connecting retained components

Assume $w>1$. Fix $s<1$ with $sw>1$. We show that for each sufficiently
small constant $\epsilon>0$ and all sufficiently large fixed $h$, with
high probability one final component contains all but $\epsilon r$
of the vertices of $H_s$ in components of order at least $h$.

We give the contact and connection estimates explicitly. For each
sampled vertex $x$, in either sample, the number of available vertices
of the **opposite** final sample in $N[x]$ is at least $pD/2$ except
for an expected $O(r\gamma)$ exceptions by (9), independence and
$\Pr(x\in I)\le\lambda$. The retained opposite available set is larger.
For the full union $W_0=I\cup I'$ we also have
$$
                  \sum_{x,y\in W_0}c_{xy}=O_P(rD)
$$
by the first and second inclusion upper bounds $2\lambda,4\lambda^2$
for distinct labels and $\sum_{x,y}c_{xy}=O(nD^2)$.
These two facts imply, by Cauchy applied to contact multiplicities,
that every set of at least $\epsilon r/2$ retained vertices of a single
side has a neighborhood of order at least $a n$ in the opposite
available set at time $s$. Here $a>0$ can be chosen for any prescribed
small failure probability. Below we strengthen the contact bound so
$a$ can be fixed with failure probability $o(1)$.

For this strengthening, put
$$
 b_{xy}=c_{xy}/D,\qquad
 b'_{xy}=(C^3)_{xy}/D^2 .
$$
For either kernel $b$, and with the same conclusions for $b'$, (3)
gives uniformly in $x$
$$
 \sum_y(b_{xy}-1/r)_+=o(D),\qquad
 \sum_y b_{xy}^2=O(D\gamma).
 \tag{12}
$$
For $b'$ use $P^3-\Pi=P(P^2-\Pi)+(P\Pi-\Pi)$ and the spectral bound
on $P$ for the squared row norm. Conditional on $x$ belonging to one
sample, the other vertices of the two samples are dominated by two
independent Bernoulli fields of parameter $\lambda/(1+\lambda)$.
Indeed conditioning on inclusion deletes the closed neighborhood
in that sample, and sequential conditional inclusion probabilities
are at most this parameter. Therefore for any fixed $\eta>0$, apart
from an expected $O_\eta(r\gamma)$ sampled labels $x$,
$$
              \sum_{y\in W_0\setminus\{x\}}(b_{xy}-1/r)_+\le\eta
 \tag{13}
$$
simultaneously for both kernels. Apply Chebyshev to the dominating
sum whose mean is $o(1)$ and variance $O(\gamma)$. Ignore the
exceptional rows when applying Cauchy above. Since $|W_0|\le 3wr$
with high probability, (13) now bounds the summed overlaps of the
remaining rows by a fixed multiple of $rD$. This proves the claim
with some fixed $a>0$ and probability $1-o(1)$. The resulting
neighborhood assertion concerns only the time-$s$ history.

We use the following elementary observation about a fresh hidden
sample of activity $\beta/D=(1-s)\lambda$ on an available graph.
For any two sets $A_0,B_0$ of order at least $a n$, with $B_0$ in
the available graph, its points in $B_0$ cover at least $a' n$
vertices of $A_0$ by their closed neighborhoods, except with
probability $e^{-\Omega(r)}$. The same assertion holds conditionally
in a later time interval of fixed length for sets chosen at its
start, provided $B_0$ is still available. To prove it, reveal the
hidden sample with fresh uniform times. While $x$ is available its
intensity lies between $c_\beta/D$ and $\beta/D$. For the lower bound
use (2) and the chance of no hidden point in $N[x]$, at least
$(1+\beta/D)^{-(D+1)}$. On a sufficiently short fixed interval the
total arrivals are at most $a r/8$ except with exponentially small
probability by the upper intensity bound. Hence at least $a n/2$
of $B_0$ remain. Until half of $A_0$ is covered, (1) implies that
a fixed positive fraction of all vertices in the remaining $B_0$
each cover at least $aD/4$ new vertices there, by summing negative
discrepancies. Such arrivals have total intensity at least $c r$.
Except with exponentially small probability either the stopping
threshold is reached or a fixed positive multiple of $r$ such
arrivals occur. These counting bounds follow by thinning or adding
points to compare bounded intensities up to the stopping times with
constant-rate Poisson clocks. This proves the observation. Also any
fixed available set of linear order is hit with the same exponential
confidence, by the same argument with a short interval.

Partition the retained components of size at least $h$ into two groups,
each with at least $\epsilon r$ vertices. In each group take a side
with at least $\epsilon r/2$ vertices. They have two linear-sized
neighborhoods in the appropriate opposite available sets. If these
are on different sides, first use one hidden sample in the first
neighborhood to cover a linear subset of the second, then use the
other hidden sample to hit it. If they are on the same side, use
two successive intervals of the same hidden sample. In the first,
cover a linear subset of the other available graph from the first
neighborhood. In the second, cover a linear subset of that new set
from the second neighborhood. Use the other hidden sample to hit
the intersection. Choose the first interval short enough to leave
at least half the second neighborhood available, using the same
upper arrival bound. The other available graph is linear in order
with high probability since it contains the final available graph.
Each construction gives a connecting path with conditional failure
probability at most $e^{-c r}$, uniformly in the partition. The
conditional hidden samples are independent.

There are at most $2^{3wr/h}$ partitions on the retained order bound.
Choose $h$ large enough for the union bound. If the retained large
components have total order above $3\epsilon r$, the absence of any
disconnected such partition means one final component contains all
but $\epsilon r$ of this order. Otherwise group the components by
their final component and accumulate groups up to $\epsilon r$,
or take a single group between $\epsilon r$ and the total minus
$\epsilon r$. By (10), the retained mass in units $2r$ tends, in the
iterated limit, to $g(sw)$. The final mass above a large fixed cutoff
tends to $g(w)$. Let $s\uparrow1$ and $\epsilon\downarrow0$. Continuity
of $g$ proves the asserted giant order and uniqueness on the linear
scale.

## Intermediate components carry vanishing variance

Work at fixed $w>1$. We show for some fixed $\delta>0$ and every
$\xi>0$ that
$$
 \lim_{h\to\infty}\limsup_{t\to\infty}
 \Pr\left(\sum_{h<|H|\le\delta r}|H|^2>\xi r\right)=0 .
 \tag{14}
$$
Here and below $H$ ranges over final disagreement components.

Call a sampled vertex bad if (13) fails for either kernel, or if
its closed neighborhood contains fewer than $(p-\eta)D$ available
vertices in either sample after removing the vertex itself from that
sample. There are $o_P(\sqrt r)$ bad vertices. For the last assertion
use (9) on the other sample as before. For the sample containing $x$
use the exact identity
$$
 \mathbb E[\mathbf1_{\{x\in I\}}F(I\setminus\{x\})]
       =\lambda\mathbb E[\mathbf1_{\{x\in U\}}F(I)]
$$
for any nonnegative $F$, and then (9). The expected count is
$O_\eta(r\gamma)=o(\sqrt r)$. Components with more than an $\eta$
fraction bad have total order $o_P(\sqrt r)$, hence contribute
$o_P(r)$ to the sum in (14).

Consider any remaining component with vertex set $S$, $j=|S|\le
\delta r$. Delete $S$ from both samples. In either resulting sample
write $W$ for the available set and $S_0$ for the good vertices in
$S$. Then $S\subset W$ and $A_0=W\cap N[S_0]$ obeys
$$
 |A_0|\ge jD(p-O(\eta+\delta)),\qquad
              2e(A_0)\le jD^2 O(\rho+\eta+\delta).
 \tag{15}
$$
The first inequality sums the available counts over $S_0$ and
subtracts pair overlaps using (13). For the second, count ordered
edges between the closed neighborhoods. For a diagonal pair use
$\rho D^2$ and for distinct pairs use (13) for $b'$. These estimates
hold simultaneously for the two outside configurations, even though
the set of bad vertices was defined using the full samples.

For any such outside configuration, filling inside $N[S]$ has
partition function at least
$$
 Z(G[A_0],\lambda)\ge (1+\lambda)^{|A_0|}
       (1-(\lambda/(1+\lambda))^2)^{e(A_0)}
       \ge e^{j(w-\tau)}
$$
for arbitrarily small fixed $\tau>0$ by choosing $\eta,\delta$ small
and then taking $t$ large. The first bound follows from positive
association of edge-absence events in an independent Bernoulli
sample, or by conditioning one coordinate at a time. For each
specified $S$, the two outside configurations are empty on $N[S]$
and are recovered uniquely by erasing that neighborhood after any
fillings. Thus the probability of the component with the good
fraction is at most $2\lambda^j e^{-2j(w-\tau)}$. There is no union
cost over the choices of $S_0$, since the lower bound is on the
number of fillings for each original outside pair.

Using labeled spanning trees as an upper bound, the expected number
of these components of order $j\ge2$ is at most
$$
 \frac{n D^{j-1} j^{j-2}}{j!}\,2\lambda^j e^{-2j(w-\tau)}
 \le \frac{2r}{j^2}(w e^{1-w+2\tau})^j .
$$
Here the $j!$ accounts for labelings even if there are several
spanning trees. Since $\log w+1-w<0$, take $\tau$ small enough to
make the ratio less than one. This proves (14). The proof controls
probability. For the expected squared **imbalance** below one also
needs a moment argument.

### The signed limit and its second moment

For fixed $h$ the finite-component contribution to the signed
difference, divided by $\sqrt{2r}$, has conditional characteristic
function tending in probability to that of a centered normal of
variance
$$
 V_h=\sum_{|T|\le h}
   \frac{d(T)^2(w e^{-w})^{|T|}}{|\operatorname{Aut}T|}.
$$
Here $d(T)^2$ is the squared shore difference of the tree.
This follows by multiplying the cosines for independent fair signs
and using (10) at $s=1$. Given the unoriented components the
remaining signs are independent of these. The normalized total
difference is Gaussian in the limit by (6) and independence. Dividing
its characteristic function by the nonzero limiting finite factor
and then sending $h\to\infty$ gives variance
$w/(1+w)-y(w)/(1+y(w))=v_*$. By (14), conditional Chebyshev and
uniqueness on the linear scale, the remaining signed sum differs
from the signed giant by $o_P(1)$ on this normalized scale in the
same iterated limit. This proves the distributional part of (5).

For uniform integrability put $Q=\sum_H d(H)^2$. It is exactly the
conditional second moment of $K-K'$ given the intersection and
unoriented components. Jensen and the fourth moment from (6) give
$\mathbb E Q^2\le\mathbb E(K-K')^4=O(r^2)$. In particular (5)
holds in second moment as well, and the nongiant contribution above
cutoff $h$ tends to zero in expectation after division by $r$ and
the two limits. For $w\le1$ the finite tree sums already exhaust the
total vertex and variance mass, by (10) and the same second moments.

## Several pairs in the same host

There is a stronger test with three or more samples. Under (3)–(4)
take any fixed number $\ell\ge2$ of iid replicas $I_i$ at the same
$w>1$. Write $v=w/(1+w)$, $Z_i=(K_i-\mathbb E K)/\sqrt r$ and
$G_{ij}=d(H_*^{ij})/\sqrt r$, with the sign positive toward $i$.
Then jointly
$$
 \boxed{\quad
 (Z_i,G_{ij})\ \Longrightarrow\
 \left(Z_i^\infty,\ \frac{v_*}{v}(Z_i^\infty-Z_j^\infty)+W_{ij}\right)
 \quad}
 \tag{16}
$$
where the $Z_i^\infty$ are iid $N(0,v)$ and the $W_{ij}$ for $i<j$
are iid $N(0,2v_*(1-v_*/v))$, independent of all the $Z_i^\infty$.
Use $W_{ji}=-W_{ij}$. In particular the giant imbalances cannot all
be represented by differences of functions of one sample, even to
leading order in mean square. The sum around a triangle satisfies
$$
      G_{12}+G_{23}+G_{31}\ \Longrightarrow\
                  N(0,6v_*(1-v_*/v)).
 \tag{17}
$$
The normalizations here have $\sqrt r$ in the denominator, in contrast
with $\sqrt{2r}$ in (5).

### Local law needed for the proof

Look at the graph of sampled vertices with their colors $1,\ldots,\ell$.
Since overlaps have probability $o(1)$, use a separate vertex for each
membership and join equal labels of different colors as well as
adjacent labels. A uniform sampled root of specified color has the
following limiting neighborhood at each fixed radius. Independently
at every vertex, for each color other than its own, give it a
Poisson$(w)$ number of children of that color, all these counts
independent. The empirical sum of a fixed-radius function over roots
of one color, divided by $r$, converges in $L^1$ to $w$ times this
expectation. Polynomial growth in the number of vertices in the ball
is allowed. Two independent roots have independent limiting balls.

Here is a counting proof. For a prescribed finite colored tree ball
with $j$ vertices of which $a$ are at depth less than the radius,
count induced embeddings of its tree. For each color $i$, prescribe
all its image vertices in $I_i$, delete those vertices from that
sample and require availability of the set consisting of them and all
interior vertices of the other colors. This last condition enforces
the absence of further neighbors. The probability is $\lambda^j$
times the product of the availability probabilities, with a total of
$j+(\ell-1)a$ marked vertices counted with multiplicities across the
colors. By (11) at $s=0$ applied to each marked subset, the product
is $p^{j+(\ell-1)a}+o(1)$ in mean over embeddings. Dividing the
expected count by $wr$ and the number of
rooted color-preserving automorphisms gives
$w^{j-1}e^{-w(\ell-1)a}$ divided by that same automorphism count.
These are the branching probabilities, which sum to one.
Unwanted additional colors at a boundary vertex cost $O_j(\lambda)$
in normalized counts by prescribing an additional membership.
Two disjoint nonadjacent rooted images give the product by exactly
the same argument on the union. These probabilities exhaust the
normalized pair mass, since $\mathbb E K_i K_j/(wr)^2\to1$ also
for equal colors. Hence bounded functions satisfy the empirical
assertion by the second moment.

For the polynomial extension, fixed moments of the ball size at a
marked root are bounded uniformly. Expand into finitely many patterns
of tuples of walks of bounded length. For $b$ distinct host labels
other than the root, a connected pattern has at most $O(D^b)$ choices
per specified root and requires at least $b$ additional memberships,
each costing a factor at most $\lambda$ in the joint inclusion
bound. This proves uniform integrability for every fixed polynomial
by using a higher moment.

The same empirical statement holds for a root $x$ summed over
$x\in U_i$ with weight $\lambda$, after inserting $x$ in color $i$
to evaluate the local function. For a bounded function the first
moment agrees exactly by deletion. For the second moment, delete
two distinct nonadjacent roots from the same color. This compares
two separate insertions with inserting both roots together. The local
function at either root is unchanged if the two roots in the joint
configuration are farther apart than its fixed observation radius.
By the ball-size moment bound the expected number of closer ordered
pairs of occupied roots is $O(r)$, so the normalized difference is
$O(1/r)$. Diagonal and adjacent pairs in the insertion sum have normalized mass
$O(\lambda^2 n(D+1)/r^2)=o(1)$, and the diagonal in the deletion
sum costs $O(1/r)$. Truncate polynomial functions by the first-moment
identity to get $L^1$ convergence.

### Finite-tree scores and their covariances

For each fixed uncolored tree $T$ put
$$
 D_T^{ij}=\sum_{H\simeq T}d(H),\qquad
 v_T=\frac{d(T)^2(w e^{-w})^{|T|}}{|\operatorname{Aut}T|},
$$
where the components and signs are for pair $i,j$. Write
$L_{ij}=K_i-K_j$ and orient all pairs by $i<j$ for the vector,
extending by antisymmetry when convenient. By independent component
orientations,
$$
 \mathbb E D_T^{ij}D_R^{ij}/r\to 2v_T\mathbf1_{\{T=R\}},
 \qquad
 \mathbb E D_T^{ij}(K_i-\mathbb E K)/r\to v_T .
 \tag{18}
$$
Indeed the covariance with $L_{ij}$ equals the second moment of
$D_T^{ij}$ and interchange of the replicas gives the factor two.
Scores on disjoint pairs are independent.

Let $a_T$ be the limiting expected change in $D_T^{ij}$ from adding
an available vertex to $i$, using the weighted insertion law above.
This is a local function. From the occupied root, delete it to
measure the reverse change. Only components meeting a neighbor of
the root or the root itself can change, and for fixed $T$ one can
stop each exploration upon finding $|T|+1$ vertices. The absolute
cost is bounded by a constant times one plus the number of adjacent
sampled vertices in the other color, including a possible coincident
label. By deletion,
$$
 \mathbb E[B_i D_T^{ij}]
   =\lambda\mathbb E\sum_{x\in U_i}
       \big(D_T^{ij}(I_i+x)-D_T^{ij}(I_i)\big),
 \qquad B_i=K_i-\lambda X_i.
$$
Divide by $r$. The right side tends to $w a_T$. The left tends to
$(1+w)v_T$ by the vanishing activity square and (18). Hence
$a_T=v_T/v$.

For a component $H$ of type $T$ in pair $i,j$, write $F^H$ for a
statistic evaluated after flipping $H$. This is a measure-preserving
involution, and
$$
 \mathbb E[D_T^{ij}F]=
       \frac12\mathbb E\sum_{H\simeq T}d(H)(F-F^H).
 \tag{19}
$$
The identity holds with other samples present. For distinct $i,j,k$
take $F=D_R^{ik}$. The sum on the right divided by $2r$ tends in
$L^1$ to $v_T a_R$. To see this, count each marked component once
by averaging over its $|T|$ roots. The summand is local, of
polynomial growth. In the limiting colored tree condition on its
whole $i,j$ component being the prescribed oriented tree $T$.
At every vertex of $T$ the branches first going to color $k$ and
then alternating $i,k$ have the same independent law as at a fresh
root of color $i$ in the two-color local law. This remains true at
a vertex originally of color $j$, since the flip inserts it into
$i$ and the unseen color-$k$ children there have the same law.
Different vertices of $T$ use disjoint branches. Edges within $T$
never join two vertices of color $i$ before or after the flip.
Consequently the mean of $F-F^H$ conditional on this oriented tree
is $d(H)a_R$. Multiplication by $d(H)$ and (10) give the stated
limit. Thus
$$
            \mathbb E[D_T^{ij}D_R^{ik}]/r\to v_Tv_R/v .
 \tag{20}
$$
Reversing a pair changes the sign. The argument uses the local
law at a uniform root, so it covers all bounded component types
in the same realization.

### Joint normality

For completeness, let $Y$ be the vector of all $Z_i$ and any fixed
list of $D_T^{ij}/\sqrt r$. Its covariance tends to the matrix
$\Sigma$ from (18), (20) and the independent size variances. For
smooth $g$ with bounded value and first two derivatives,
$$
 \mathbb E[Y_a g(Y)]=\sum_b\Sigma_{ab}\mathbb E[\partial_b g(Y)]+o(1).
 \tag{21}
$$
For a tree coordinate use (19) with $F=g(Y)$ and Taylor expand
at $Y$. The coefficient multiplying $\partial_b g(Y)$ is the
random sum
$$
           \frac1{2r}\sum_{H\simeq T}d(H)
                    \big(\sqrt r\,Y_b-\sqrt r\,Y_b^H\big).
$$
It converges in $L^1$ to $\Sigma_{ab}$ by the local argument for
(20), the tree counts for the same pair, or zero change on a
disjoint pair. For a size coordinate replace $Z_i$ by
$B_i/((1+w)\sqrt r)$ in $L^2$ and Taylor expand the deletion identity
with $g(Y)$ in place of the tree score. The coefficients converge
by the weighted insertion law and $a_T=v_T/v$. For instance the
size-size diagonal gives $w/(1+w)$ and the size-tree coefficient
toward $i$ gives $w a_T/(1+w)=v_T$. In both expansions the expected
sum of squared unnormalized changes is $O(r)$ by the local moment
bound, giving $O(r^{-1/2})$ Taylor error. Rare overlaps of samples
are covered by the same polynomial moment bound, using the colored
graph with coincident labels to decide the symmetric differences.

Tightness follows from the second moments. Apply (21) to complex
exponentials and restrict the characteristic function to each line.
The Gaussian differential equation identifies every subsequential
limit, including singular covariance matrices.

Finally subtract the finite-tree scores through size $h$ from each
$L_{ij}$. Fixed-size cyclic components are negligible by the counting
argument and uniform integrability of $Q/r$. Sending $h$ to infinity
gives the signed giant simultaneously in mean square on the indicated
scale by (14) and (5). Since $\sum_T v_T=v-v_*$, the limiting
covariance with $Z_i$ is $v_*$, the variance is $2v_*$, and the
covariance of two different pairs directed out of the same sample
is $v_*^2/v$. Disjoint pairs have covariance zero. Joint Gaussianity
now gives (16) and (17).

### Which obstruction remains?

A possible three-sample exclusion would be a Ramsey proof that the
giant imbalances approximately telescope around a triangle, with
mean square $o(r)$ before normalization, or any incompatible value
on the scale in (17). For instance, making the giant contribution a
difference of one statistic of each independent set would force this.
The single-host result shows exactly why independent exchanges and
tree geometry cannot establish such an assertion under (3)–(4).
The leading failure of telescoping is forced even when all replicas
come from the same graph.

A separate way to proceed is to seek a restriction on the host
itself beyond mixing and the four-walk bound. At four, for example,
every host edge has an independent common neighborhood, typically of
size asymptotic to $t$ at equality, and the global independence cap
applies simultaneously to all those sets. The proofs here use the
Ramsey assumptions only to obtain (1), (3) and (4). A contradiction
still needs information discarded in that reduction. No statement
above applies uniformly as the number of replicas or the activity
tends to infinity.
