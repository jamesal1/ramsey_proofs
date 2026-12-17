# A strict gain over the iid first moment at fixed ratios

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Target](../targets/growing-flags.md#a-field-choice-for-fixed-ratios).
Mathematical draft for review. **Logs in this note use base $q$** unless marked $\ln$.

## Statement

Fix a prime power $q=p^h>2$ with $p$ prime. Put
$$
 \alpha=1-1/q,\qquad \lambda=-\log_q\alpha,\qquad u=1/\lambda.
$$
Suppose $t/k\to r$ with $u<r<\infty$ and set $s=1-u/(2r)$.
For some $\epsilon=\epsilon(q,r)>0$, the iid nonincident construction
on $N=\lfloor q^{(s+\epsilon)k}\rfloor$ vertices has no independent
$t$-set with probability tending to one. In particular
$$
 \boxed{\displaystyle R(k,t)> \lfloor q^{(s+\epsilon)k}\rfloor .}
$$
This improves the exponent $s\ln q$ in the second branch of the
[available hyperplane estimate](flag-ratio-profile.md#fixed-ratios).
For example it applies at the tie $r_{23}$ by taking $q=3$.
Section 6 gives a concrete improvement extending $10^{-10}$ to
the left of that tie.
There is no claim here of uniformity in $q$ or of priority.
For $q=2$, §7 proves a matching upper threshold for the iid law.

Use [Bradač's construction, §2.4](https://arxiv.org/pdf/2605.28793).
In $\mathrm{PG}(d,q)$ for $d=k-2$ take independent uniform pairs
$(x_i,y_i)$ of a point and a form subject to $x_i\cdot y_i\ne0$.
Join $i<j$ if $x_i\cdot y_j=0$. Each new clique form separates
its point from the preceding points, so every clique has size at most
$d+1$. Let $Q=(q^{k-1}-1)/(q-1)$.

We first work at $N_0=\lfloor q^{sk}\rfloor$. We will show that the
probability of an independent $t$-set is at most $q^{-\Omega_{q,r}(k^2)}$.
The proof counts short prefixes and low-rank suffixes separately.
In the remaining case many steps must preserve an unusually large
fraction of the available forms. We use the additive-energy method
of [binary flag compression](binary-flag-compression.md) to locate
a large affine piece and then count the cost of preserving that piece
throughout the preceding steps.

## 1. The cost of a prescribed pattern

Fix $t$ positions and relabel them in increasing order. At step $i$
let $\mathcal M_i$ be the set of forms nonzero on all preceding points.
Write $M_i=|\mathcal M_i|$ and $z_i=\log_q(Q/M_i)$. Initially $M_1=Q$.
The point $x_i$ determines $\mathcal M_{i+1}$ by deleting forms that
vanish on it. Success means $y_i\in\mathcal M_{i+1}$, of conditional
probability $M_{i+1}/q^d$ given the point. On successful paths all
$M_i\ge1$ including $M_{t+1}$.

Call step $i$ regular if $M_{i+1}\le(\alpha+1/k)M_i$ and a stall
otherwise. Let $B_i$ denote the set of points that would cause a stall,
determined before step $i$. By the [incidence variance identity](flag-ratio-profile.md#product-estimate),
for a fresh point the mean of $M_{i+1}$ is $(\alpha+1/(qQ))M_i$
and the variance is at most $M_i/q$. Therefore
$$
 |B_i|\le C_q k^2 Q/M_i .
$$
For $g_i$ preceding regular steps put $\lambda_k=-\log_q(\alpha+1/k)$.
Then $z_i\ge\lambda_k g_i$. Uniformly in the history, the probabilities
of successful steps of the specified type are bounded by
$$
 \begin{array}{ll}
 \text{regular}& C_q q^{-\lambda_k g_i},\\
 \text{stall}& C_q k^2 q^{-k}.
 \end{array} \tag{1}
$$
Indeed, for **every** point the conditional success probability is at
most $C_q q^{-z_i}$, which for stalls we multiply by $|B_i|/Q$.

A prescribed pattern with $G$ regular steps requires
$\lambda_k G\le\log_q Q\le k$. Its cost in the negative logarithm
of probability, up to $O_{q,r}(k\log k)$, is at least
$$
 A(G)=k(t-G)+\lambda_k\binom G2
     = sr k^2+\tfrac12\lambda_k(G-uk)^2+o(k^2). \tag{2}
$$
There are at most $N_0^t 2^t=q^{srk^2+o(k^2)}$ choices of positions
and patterns. Thus for any fixed $\eta>0$ we can discard paths with
$G<uk-\eta k$ at total probability $q^{-\Omega(k^2)}$. The constants
in this proof may depend on the fixed tolerances we choose.

## 2. The two ends

Put $c=(r-u)/8$ and $m=\lceil ck\rceil$. Select a small constant
$0<\theta<c(1-s)/(1+c)$, then $0<\delta<1/2$ so small that
$$
 s(c+\delta u)<c,\qquad c\delta<\lambda\theta^2/4 .
$$

**Early stalls.** If at least $m$ stalls occur at $z_i\le\delta k$,
stop the prefix at the $m$-th stall. Its length is at most
$m+\delta k/\lambda_k$ by monotonicity. Counting only positions and
patterns for this prefix and using (1) on the stalls gives total
probability at most
$$
 q^{[s(c+\delta u)-c]k^2+o(k^2)} .
$$

**Late stalls.** First discard the event that some $m$ positions in
the entire stream have forms of rank less than $\ell=\lceil\theta k\rceil$
over $\mathbb F_q$. There are at most $q^{(k-1)\ell}$ candidate
$\ell$-spaces by listing generators. Each uniform form lies in one
fixed such space with probability at most $q^{-(1-\theta)k+O(1)}$.
The union bound over spaces and positions is
$q^{[\theta+sc-c(1-\theta)]k^2+o(k^2)}$, exponentially small in $k^2$.

If at least $m$ stalls occur at $z_i\ge(1-\delta)k$, the last $m$
positions all lie in this range. For a prescribed pattern, use (1)
until this suffix starts. The current domain has size at most
$q^{\delta k}$. All $m$ remaining forms have to belong to it,
at probability at most $q^{-m(1-\delta)k+O(k)}$. Among suffixes
of rank at least $\ell$, choose deterministically from the forms an
independent sublist of length $\ell$. Conditional on all suffix forms,
the points at its positions are independent. Normalize each point
to have value one under its own form. Its values under the later
forms in the independent sublist are uniform and independent in
$\mathbb F_q$. The extra probability of the required nonzero values
is $\alpha^{\binom\ell2}$. We imposed the rank condition on the
suffix alone in this count, without conditioning the stream on a
global good event.

The suffix contribution to $A(G)$ was at most $km$. Hence we have
gained at least $(\lambda\theta^2/2-c\delta)k^2+o(k^2)$ in the cost.
By (2) this case too has total probability $q^{-\Omega(k^2)}$.

## 3. An interior stall forces additive structure

Since $G\le uk+O_q(1)$, there remain at least $m$ stalls with
$\delta k<z_i<(1-\delta)k$ outside the preceding exceptions. If each
of these stalls has $|B_i|< q^{z_i-\eta k}$, the stall bound in (1)
improves to $C_q q^{-k-\eta k}$ on at least $m$ steps. Mark any $m$
of them with a mask of at most $2^t$ choices. The conditions on $B_i$
and $z_i$ can be checked from the past, so (2) again gives total
probability $q^{-\Omega(k^2)}$.

Thus consider a marked interior step $i$ with $|B_i|\ge q^{z_i-\eta k}$.
Write $\beta=1-z_i/k$, so $\delta<\beta<1-\delta$ and
$M_i=q^{\beta k+O_q(1)}$. Fix once and for all a vector representative
for each projective form, and let $Y$ represent $\mathcal M_i$.
There is an affine $\mathbb F_p$-space $V$ in the dual vector space with
$$
 q^{\beta k-O_q(\eta k+\log k)}
 \le |V\cap Y|\le |V|\le |Y| . \tag{3}
$$

To see this, use the additive character
$\chi(a)=\exp(2\pi\mathrm i\,\mathrm{Tr}_{q/p}(a)/p)$.
For each point $x\in B_i$, fewer than $1/q-1/k$ of the forms in $Y$
vanish on $x$. Thus
$$
 \sum_{a\in\mathbb F_q^\times}\mathbb E_{y\in Y}\chi(a x\cdot y)
 = q\Pr_{y\in Y}(x\cdot y=0)-1<-q/k .
$$
Some frequency $ax$ has average of magnitude at least $1/k$.
Distinct projective points yield distinct frequencies. By orthogonality
the additive energy of $Y$ satisfies
$$
 E(Y)=q^{-(k-1)}\sum_\xi\left|\sum_{y\in Y}\chi(\xi\cdot y)\right|^4
 \ge q^{-(k-1)} |B_i| |Y|^4/k^4
 \ge q^{-\eta k-O_q(\log k)} |Y|^3 .
$$
Apply the polynomial [Balog–Szemerédi–Gowers theorem](https://arxiv.org/abs/2308.10245)
with $K=q^{\eta k+O_q(\log k)}$. It gives a subset of size at least
$K^{-O(1)}|Y|$ with difference set at most $K^{O(1)}$ times its size.
Plünnecke's inequality gives polynomial doubling as well.
By [Gowers–Green–Manners–Tao, Theorem 1.1](https://arxiv.org/pdf/2404.02244)
(take torsion parameter $4$ if $p=2$)
this subset is covered by $K^{O_p(1)}$ cosets of an additive subgroup
of size at most that of the subset. The largest intersection proves (3).

## 4. Paying for the flat with the preceding regular steps

Fix the pattern, the position $i$, the integer $M_i$ and a candidate
flat $V$ as in (3). Guessing $M_i$ takes only $Q=q^{O(k)}$ choices.
For dimension $a=\dim_{\mathbb F_p}V$ and $n=h(k-1)$ there are at most
$p^{a(n-a)+O(n)}$ affine flats, by counting ordered bases and translates.
By (3), $a=h\beta k+O_q(\eta k+\log k)$. Hence the total number to
consider for the guessed $M_i$ is at most
$$
 q^{h\beta(1-\beta)k^2+O_q(\eta k^2+k\log k)} . \tag{4}
$$

For $j\le i$ track the number $H_j$ of forms in $\mathcal M_j$ whose
fixed representatives lie in $V$. This decreases from at most
$q^{\beta k+O_q(1)}$ to at least $q^{\beta k-O_q(\eta k+\log k)}$.
Consequently only $O_q(\eta k+\log k)$ steps before $i$ can have
$H_{j+1}\le(1-1/(2q))H_j$. On every other regular step before $i$,
the point must preserve more than this fraction of the current
restricted set. The same variance bound as in §1 gives probability
at most $C_q/H_j$, hence at most
$$
 q^{-\beta k+O_q(\eta k+\log k)} .
$$
This factor multiplies the regular bound in (1), since the latter
bounds success conditional on **any** point. For this sequential
count, guess a mask of the indicated regular steps, at cost at most
$2^t$, and enforce the lower bound on $H_j$ from the history at each
marked step. The guessed flat is fixed throughout the count.

There are at least $(u(1-\beta)-\eta)k-O_q(1)$ preceding regular
steps, because $G\ge uk-\eta k$ and
$z_i+\lambda_k(G-g_i)\le\log_q Q$. The extra cost is therefore at least
$$
 u\beta(1-\beta)k^2-O_{q,r}(\eta k^2+k\log k).
$$
Subtract (4) and sum over patterns and positions using (2). The
net gain in the exponent is at least
$$
 (u-h)\delta(1-\delta)k^2-O_{q,r}(\eta k^2)-o(k^2).
$$
Here $u>h$ follows from $\ln(q/(q-1))<\ln p$ for $q>2$. Choosing
$\eta>0$ sufficiently small after $\delta$ proves the desired
$q^{-b k^2}$ bound at $N_0$ for some $b=b(q,r)>0$ and all large $k$.

## 5. Enlarging the stream

In a stream of size $N=\lfloor q^{(s+\epsilon)k}\rfloor$ take a
uniform $N_0$-subset, preserving order. Its distribution is the
original iid stream of length $N_0$. Given any stream with an
independent $t$-set, one fixed witness survives with probability
$\binom{N_0}t/\binom Nt=q^{-\epsilon r k^2+o(k^2)}$. Hence the
probability at size $N$ is at most $q^{-(b-\epsilon r)k^2+o(k^2)}$.
Take $0<\epsilon<b/r$.

At $q=2$ the flat count cancels the gain in §4. At $r=u$ the proof
no longer forces linearly many stalls. These are limitations of this
argument. The improvement above concerns existence of a witness in
the random stream and is compatible with the sharp exponential rate
of the expected number of witnesses.

## 6. An explicit ternary interval

For $q=3$ and $2.815\le r\le2.82$ one may take
$\epsilon=1.5\cdot10^{-11}$ in the statement. We give slack in
the estimates so the constants implicit in lower-order terms need
no numerical evaluation.

Use $2.70<u<2.71$, $\lambda>0.36$ and $s<0.53$.
In §1 discard $G<uk-\gamma k$ with $\gamma=10^{-4}$, independently
of the tolerance $\eta$ in §3. This saves at least
$0.18\gamma^2 k^2+o(k^2)$ in the exponent by (2).
In §2 take
$$
 c=0.04,\quad \theta=0.017,\quad \delta=0.001 .
$$
For these choices use just the required inequality
$c\delta<\lambda\theta^2/2$ in place of the stronger sufficient
condition with divisor four. The early, rank and late savings,
respectively, divided by $k^2$ and up to $o(1)$, exceed
$$
 0.04-0.53(0.04+0.00271)>0.01,\qquad
 0.04(0.47)-1.04(0.017)>0.001,\qquad
 0.18(0.017)^2-0.04(0.001)>10^{-5}.
$$
At least $0.02k$ interior stalls remain for large $k$, since
$2.815-2.71-0.08>0.02$. Use $\eta=3\cdot10^{-9}$ in §3.
If all their stall sets are small the saving is at least
$6\cdot10^{-11}k^2+o(k^2)$.

For the large stall set case, the
[Reiher–Schoen bound](https://arxiv.org/abs/2308.10245)
gives size at least $|Y|/(2\sqrt K)$ and difference constant
$O(K^4)$, hence doubling constant $O(K^8)$ by Plünnecke.
The [explicit bounded-torsion theorem in the PFR project](https://github.com/teorth/pfr/blob/master/PFRPalomar/Solution.lean)
uses at most $p L^{256p^3+1}$ cosets for doubling constant $L$.
Thus $\log_3 |V\cap Y|\ge (\beta-D)k-o(k)$ with
$$
 D=56000\eta=0.000168,\qquad
 \tfrac12+8(256\cdot 3^3+1)<56000 .
$$
The flat count in (4) now costs at most
$(\beta(1-\beta)+D)k^2+o(k^2)$ since $x(1-x)$ is 1-Lipschitz
on $[0,1]$. At most $7Dk+o(k)$ steps can lose a factor $5/6$
from $H_j$, since $\ln3/\ln(6/5)<7$. The additional cost in §4
divided by $k^2$ is at least
$$
 u(1-\beta)-\gamma-7D-o(1)
 \ \ge\ u\beta(1-\beta)-\gamma-7D-o(1)
$$
by $u(1-\beta)+7\beta\le 7$. Both factors in the product are positive
throughout the interval. The net saving after (4) exceeds
$1.70\delta(1-\delta)-\gamma-8D>10^{-4}$ up to $o(1)$.
We can therefore use $b=5\cdot10^{-11}$ in §5. This proves
the claimed $\epsilon$ because $2.82\epsilon<b$.

On this interval the old natural-log rates satisfy
$f_3(r)-f_2(r)=\ln(3/2)(1-r_{23}/r)$, increasing in $r$.
Even at $r=r_{23}-10^{-10}$ the deficit is at most
$10^{-10}\ln(3/2)/2.815<\epsilon\ln3$.
Consequently this ternary lower bound beats both old rates for
$r_{23}-10^{-10}\le r\le2.82$, including the left endpoint.
The extension gives a certified interval without identifying the
true crossover.

## 7. The binary iid threshold is sharp

For $q=2$ and $t/k\to r\in[1,\infty)$, $t\ge k$, the same iid
construction on $\lfloor 2^{(s+\epsilon)k}\rfloor$ vertices with
$s=1-1/(2r)$ and any fixed $\epsilon>0$ **has** an independent
$t$-set with probability tending to one. Together with the
[product estimate](flag-ratio-profile.md#fixed-ratios) this determines
its threshold on the exponential scale. This statement concerns
only the iid law.

**Witnesses.** Put $n=k-2$ and split the ambient vector space as
$\mathbb F_2 e_0\oplus U$ with $\dim U=n$. Use all complete flags
$0=W_0<W_1<\cdots<W_n=U$, where $\dim W_j=j$.
At level $1\le j<n$ allow pairs
$$
 x=e_0+v,\quad v\in W_j\setminus W_{j-1},\qquad
 y=e_0^*+w,\quad w\in W_j^\perp\setminus W_{j+1}^\perp .
$$
Here $w$ is a form on $U$. Each allowed pair is nonincident.
An earlier point and a later form in nondecreasing levels have
pairing one, so such a sequence is independent. At each level the
number of pairs is $2^{n-2}$ out of $(2^{n+1}-1)2^n$. Write $P$
for this one-position probability.

Put $R=t/(n-1)$, and assign $m_j\in\{\lfloor R\rfloor,\lceil R\rceil\}$
positions to each level, totalling $t$, in nondecreasing level order.
Partition the random stream into $t$ successive blocks of equal size
$L$ up to discarded leftovers, so $\log_2 L=(s+\epsilon)n+o(n)$.
Let $Z$ count witnesses consisting of one flag and one sample index
from each block, all chosen pairs allowed at their assigned levels.

**Overlap of two flags.** Take two independent uniform witnesses
before imposing the pair restrictions. For two flags $W,W'$ let
$P_j(W,W')$ be the probability a single fresh pair is allowed for
both flags at level $j$. The ratio $\mathbb E Z^2/(\mathbb E Z)^2$
is the average over flags and index choices of the product of
$P_j(W,W')/P^2$ over blocks where the indices coincide. The term
with no coincidences contributes at most one.

Fix $W$ by symmetry. Choose a basis $e_1,\ldots,e_n$ adapted to
$W$ in which the order for $W'$ is given by a permutation $\pi$,
so $e_a$ enters $W'$ at position $\pi(a)$. The weight of $\pi$
is proportional to $2^{-D(\pi)}$, with
$$
 D(\pi)=|\{(a,b):a<b,\ \pi(a)<\pi(b)\}| .
$$
Indeed in reference coordinates adapted to $W$, add vectors of
$W'$ in order, eliminating previous pivot coordinates, using the
largest remaining nonzero index as the new pivot. The vector with
pivot $a$ has free entries precisely at $b<a$ with
$\pi(b)>\pi(a)$. This gives unique representatives since the field
is binary and each quotient has dimension one. These pivot vectors
are the desired simultaneous basis and the number of flags is
$2^{\binom n2-D(\pi)}$ for the given permutation.

Put $d_j=j-\dim(W_j\cap W'_j)$ and $B_j=n-2d_j$. The common choices
of $v,w$ number at most $2^{j-d_j}2^{n-j-d_j}$ by the intersection
and sum dimensions. Hence
$$
 P_j(W,W')/P^2\le 2^{B_j+5}.
$$
Moreover a common choice forces $\pi(j)\le j$ from the nonzero
coordinate of $v$ at $e_j$, and $\pi(j+1)>j$ since $w(e_{j+1})=1$.

Fix a nonempty pattern of coincident blocks, with $\ell_j$ coincidences
at level $j$, support $J$, $a=|J|$, and $\ell=\sum_j\ell_j$.
For each $j\in J$ the preceding pivot conditions force the following
pairs into $D(\pi)$.

* The $n-j-d_j$ pairs $(j,b)$ with $b>j$ and $\pi(b)>j$.
* The $j-d_j$ pairs $(b,j+1)$ with $b\le j$ and $\pi(b)\le j$.

Pairs in a single family are distinct over all levels. A pair
from the first family at $j$ and the second at $j'$ can coincide
only for $j\le j'$, with at most one coincidence for each such
choice. Thus at least $\sum_{j\in J}B_j-\binom{a+1}2$ counted
pairs touch the set $I=J\cup(J+1)$.

We can sum the permutation weights while paying at most $n^{2a}$
choices for the values on $I$. For each fixed choice the remaining
pairs disjoint from $I$ contribute the noninversion number of a
permutation on $n-|I|$ letters. Its partition sum with weight
$2^{-D}$ is at most that on $n$ letters, by prepending new largest
letters in decreasing order. In this summation the $B_j$ need not
be determined by the fixed values on $I$. Indeed, pointwise,
$$
 \sum_{j\in J}\ell_j B_j-\sum_{j\in J} B_j
 \le (\ell-a)n .
$$
Using also the index coincidence probability at most $L^{-\ell}$,
the contribution of this pattern to the second moment ratio is
at most
$$
 n^{2a} 2^{5\ell} L^{-\ell}
 2^{(\ell-a)n+\binom{a+1}2}. \tag{5}
$$

**Balancing the multiplicities.** For $x=a/(n-1)$, $b=\lfloor R\rfloor$
and $\tau=R-b$,
$$
 \frac{\ell}{n-1}\le\min\{(b+1)x,bx+\tau\}\le R(2x-x^2).
$$
The first linear bound suffices for $x\le 2-(b+1)/R$, and the
second for $x\ge\tau/R$. These intervals cover $[0,1]$ since $R\ge1$.
In particular
$$
 \frac{\ell}{2R}\le a-\frac{a^2}{2(n-1)} .
$$
Since $R\to r$, taking binary logarithms in (5) gives at most
$-\epsilon n\ell+o(n\ell)$ uniformly in the pattern. There are at
most $t^\ell$ choices of $\ell$ coincident blocks. Summing over
$\ell\ge1$ gives $o(1)$, proving $\mathbb E Z^2/(\mathbb E Z)^2=1+o(1)$.
Thus $Z>0$ with probability tending to one.

**Other fixed fields.** The same upper threshold holds on replacing
$2^{(s+\epsilon)k}$ by $q^{(s+\epsilon)k}$, still with
$s=1-1/(2r)$ in this paragraph. Normalize the $e_0$ and $e_0^*$
coordinates to one in the witness definition. There are now
$(q-1)^2q^{n-2}$ allowed pairs out of $q^n(q^{n+1}-1)/(q-1)$.
Normalize each pivot to one, giving weight proportional to
$q^{-D(\pi)}$. The condition $w(e_{j+1})\ne0$ still forces
$\pi(j+1)>j$. The overlap ratio is at most $q^{B_j+5}$, and (5)
and its summation hold with powers of $q$ and logarithms to base $q$.
This leaves a gap for $q>2$.
