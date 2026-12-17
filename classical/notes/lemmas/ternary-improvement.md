# Counting additive quadruples before a stall

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. [Setup and notation](fixed-ratio-overlap.md).
All logs use base $q$ except $\ln$.

For $q=3$, $t/k\to r\in[2.815,2.82]$, put $u=\log 3/(-\log(2/3))$
and $s=1-u/(2r)$. Then
$$
 \boxed{R(k,t)>\lfloor 3^{(s+0.000025)k}\rfloor}
$$
for all sufficiently large $k$. This beats both old rates throughout
$[r_{23}-0.00018,2.82]$. The estimate concerns existence in an iid
list, leaving the first moment of the full witness count unchanged.

The proof uses the [pattern estimate](fixed-ratio-overlap.md#1-the-cost-of-a-prescribed-pattern)
and the elementary Fourier energy bound at the beginning of
[the interior analysis](fixed-ratio-overlap.md#3-an-interior-stall-forces-additive-structure).
We count many additive quadruples sharing one anchor directly. This
removes the losses from extracting and counting an affine flat.

## An energy witness for any fixed field

Keep the notation $\lambda=-\log(1-1/q)$, $u=1/\lambda$,
$z_i=\log(Q/M_i)$ and $g_i$ for the number of preceding regular steps.
Fix $i$ and $M_i$, put $y=z_i/k$, $\beta=1-y$, and write $Y$ for
fixed vector representatives of the $M_i=q^{\beta k+O(1)}$ available
forms. If $|B_i|\ge q^{z_i-\eta k}$, the energy estimate gives
$$
 \#\{(a,b,c)\in Y^3:b+c-a\in Y\}\ge q^{-\eta k-O(\log k)}|Y|^3.
$$
Hence some anchor $a\in Y$ admits at least
$q^{-\eta k-O(\log k)} |Y|^2$ ordered pairs $(b,c)$ with $b+c-a\in Y$.
For $L=\lfloor l k\rfloor$ with $2l<\beta-\eta$ by a fixed margin,
we can select $L$ such pairs so that $a,b_1,c_1,\ldots,b_L,c_L$ are
linearly independent over $\mathbb F_q$. At each selection at most
$2q^{2L+1}|Y|$ pairs violate independence, by first testing $b$ against
the current span, then $c$ against the enlarged span. Thus each path
under consideration has at least
$$
 q^{(2\beta-\eta)kL-O(k\log k)}
$$
ordered witnesses. The number of unrestricted candidate witnesses is at
most $q^{(k-1)(2L+1)}$.

For a **fixed** witness all earlier points must be nonzero under all
$a,b_j,c_j,b_j+c_j-a$. A uniform projective point conditional on being
nonzero under $a$ can be normalized to have value one there. The other
$2L$ evaluations are independent uniform field elements. For each pair,
the two evaluations must be nonzero and have sum different from one.
This leaves $(q-1)^2-(q-2)=q^2-3q+3$ possibilities. Put
$$
 \nu=-\log((q^2-3q+3)/q^2).
$$
On each preceding regular step, the extra probability factor
$q^{-\nu L}$ multiplies the pattern bound, since that bound on form
success is uniform in the point. Ignore this extra test on stalls.
Summing over candidate witnesses and dividing by the pathwise lower
bound on their number gives a **net saving**, in units of $k^2$, of
$$
 l\left(\nu\,g_i/k-2y-\eta\right)-o(1). \tag{1}
$$
The division is valid by counting the expected number of witnesses
together with the prescribed path. All choices of $i$ and $M_i$ cost
$q^{O(k)}$ overall. The witness is fixed before the sequential count.

For every fixed $q>2$, $\nu>2\lambda$, so $\nu u>2$.
In the qualitative argument with $\delta\le y\le1-\delta$ and
$G\ge(u-\gamma)k$, one has $g_i/k\ge uy-\gamma-o(1)$ by the remaining
regular steps. Taking $l=\delta/4$ and $\eta,\gamma$ sufficiently small
therefore gives a strict saving. This replaces the structural extraction
and flat count for all fixed $q>2$. At $q=2$ the inequality is equality.

## Two refinements to the pattern bound

Work now at $q=3$, so $\nu=1$. Write $N_0=\lfloor3^{sk}\rfloor$.
As in the pattern estimate, a regular step has success probability at
most $C_q q^{-z_i}$, a stall at most $C_q k^2 q^{-k}$. With
$\lambda_k=-\log(1-1/q+1/k)$ and $G$ regular steps, the total cost
up to $O(k\log k)$ is at least
$$
 A(G)=k(t-G)+\lambda_k\binom G2
 =srk^2+\tfrac12\lambda(G-uk)^2+o(k^2).
$$
There are only $q^{srk^2+o(k^2)}$ choices of indices and patterns.

**Excess decay.** The quantity $z_i-\lambda_k g_i$ is nondecreasing.
If it reaches $E k$ at $i$, all $G-g_i$ remaining regular steps cost
at least $E k$ more per step than their contribution to $A(G)$.
Thus early in a near-minimum pattern, $g_i/k$ is close to $uy$
even if the total deficit $u-G/k$ is larger.

**Terminal ranks.** Suppose the last $m$ forms all belong to a set
of size at most $q^{\delta k}$ available just before these positions.
This requirement costs at least $m(1-\delta)k-O(k)$ conditional on
that history. Given those forms, let $R_j$ be the rank of the final
$j$ forms, $1\le j<m$. The point immediately preceding those $j$ forms
must have nonzero evaluations on a basis of them. Conditional on its
own form it is a uniform point conditioned on one nonzero evaluation.
Its probability of passing the basis test is at most
$(1-1/q)^{R_j-1}$, by sampling an unconditioned uniform vector and
dividing by the own-form probability. These points are conditionally
independent. Thus the terminal cost on any prescribed lower bounds
for these ranks gains at least
$$
 \lambda\sum_{j=1}^{m-1}(R_j-1)
$$
beyond the form membership cost, using the lower bounds in the sum.
We use rank restrictions on this suffix alone when conditioning.

## Explicit estimates

We prove a saving $b=0.000072$ in units of $k^2$ at $N_0$.
All estimates below allow $o(1)$ errors in these units.
Use $2.70<u<2.71$, $\lambda>0.36$, $s<0.53$.

1. Discard $G<(u-0.03)k$ by $A(G)$, saving at least
   $0.18(0.03)^2>b$. For $y=z_i/k\le0.5$ there remain at least
   $(u/2-0.03-o(1))k$ regular steps because $g_i\le z_i/\lambda_k$.
   Discard $z_i-\lambda_k g_i\ge0.0001 k$ anywhere in this range
   by excess decay, saving at least $0.0001(1.35-0.03)>b$.
2. If $0.0115 k$ stalls occur at $y\le0.0035$, stop at the last
   required stall. The prefix has at most
   $(0.0115+0.0035u+o(1))k$ positions. Counting just the prefix
   and using only the stall costs saves at least
   $0.0115-0.53(0.0115+0.0035\cdot2.71)>b$.
3. Put $m=\lceil0.056k\rceil$. Discard the event that any
   $j=xk$ positions of the stream have rank below $0.45j$ for
   $0.0075k\le j\le m$. Count spaces of dimension
   $d=\lceil0.45j\rceil$ by ordered bases, at most
   $q^{d(k-1-d)+O(k)}$ possibilities. A uniform form lies in one
   with probability at most $q^{d-k+O(1)}$. Including positions,
   the saving is at least
   $x(0.02-0.45\cdot0.55 x)$, greater than $b$ at both endpoints
   and hence throughout by concavity.
   If $m$ stalls occur at $y\ge1-0.0029$, all last $m$ positions
   are in this range. Apply the pattern estimate until that suffix,
   then the terminal estimate using $R_j\ge0.45j$ for
   $j\ge0.0075k$. The suffix was charged at most $km$ in $A(G)$.
   The net saving is at least
   $$
    \frac{0.36\cdot0.45}{2}(0.056^2-0.0075^2)-0.0029\cdot0.056>b .
   $$
4. Since $G\le uk+O(1)$, at least
   $(2.815-2.71-0.0115-0.056-o(1))k=(0.0375-o(1))k$
   interior stalls remain. Take $\eta=0.002$. If all their sets
   $B_i$ have size less than $q^{z_i-\eta k}$, the improved stall
   cost saves at least $0.0375\cdot0.002>b$. A mask of marked steps
   costs at most $2^t$ and the small-set test uses only the past.
5. Otherwise apply (1) at one large interior stall. For $y\le0.5$
   step 1 gives $g_i/k\ge uy-0.000271-o(1)$. Above that range
   use $g_i/k\ge uy-0.03-o(1)$. The following choices all satisfy
   $2l<1-y-\eta$ with fixed slack.

   | Range of $y$ | $l$ | Saving at least, up to $o(1)$ |
   |---|---:|---:|
   | $[0.0035,0.01]$ | $0.49$ | $0.49(0.7\cdot0.0035-0.000271-0.002)>b$ |
   | $[0.01,0.5]$ | $0.24$ | $0.24(0.7\cdot0.01-0.000271-0.002)>b$ |
   | $[0.5,1-0.0029]$ | $0.0004$ | $0.0004(0.7\cdot0.5-0.03-0.002)>b$ |

Rounding counts to integers changes costs by $o(k^2)$. This covers
all paths. The probability of an independent $t$-set at $N_0$ is at
most $3^{-b k^2+o(k^2)}$. By [uniform subsampling](fixed-ratio-overlap.md#5-enlarging-the-stream)
the asserted larger size works because $2.82\cdot0.000025<b$.
Finally $f_3(r)-f_2(r)=\ln(3/2)(1-r_{23}/r)$ here, so the deficit
on the stated left extension is at most
$0.00018\ln(3/2)/2.815<0.000025\ln3$.
The true crossover remains open.
