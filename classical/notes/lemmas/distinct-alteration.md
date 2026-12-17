# Deleting repeated labels before counting witnesses

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. [Fixed ratios](../targets/growing-flags.md#beyond-the-full-first-moment).
Use the [nonincident model](saturation-window.md) over a fixed
prime power $q>2$. Logs have base $q$. Set
$\alpha=1-1/q$, $\lambda=-\log\alpha$, $u=1/\lambda$,
$\Delta=t-uk=o(k)$, $x=\max(\Delta,0)$ and
$$
 M=\max\left\{0,\ \lambda x^2/4-(u-1)k,\
                      \lambda x^2/3-2(u-1)k\right\}.
$$
Then
$$
 \boxed{R(k,t)\ \ge\ (1-o(1))\frac{t}{e}
               \alpha^{-t/2}q^{-M/(t-1)}.}                     \tag{1}
$$
Relative to the [iid threshold](saturation-window.md) this
gains a factor
$$
 (1+o(1))\alpha^{-1/2}q^{(\lambda x^2/3-M)/t}.
$$
The second factor tends to $(q-1)^2$ for $x/\sqrt k\to\infty$.
For $x\le 2\sqrt{(u-1)k/\lambda}$ the entire correction $M$ vanishes.
Only the Ramsey lower bound is asserted here.

## Many distinct dependences cost a fixed avoidance factor

Consider a list of distinct projective labels with rank $h$ and
$b$ dependent entries in chronological basis order. Let $m$ be
the maximum size of the [two disjoint minors](post-saturation.md#two-disjoint-minors).
Write $\alpha^h q^{-T}$ for its avoidance probability on a uniform
dual vector including zero. We have $T\ge c_qm$ for $c_q>0$ there.
In addition, uniformly for bounded $m$ and $b\to\infty$,
$$
 T\ge \log(q-1)+c_q\max(0,m-2)-o(1).                                          \tag{2}
$$

Indeed in basis coordinates every row belongs to
$W+\{c e_i:c\in\mathbb F_q,1\le i\le h\}$ with $\dim W\le3m$.
Only $O_q(q^{3m})$ labels lie wholly in $W$. Normalize each
remaining dependent row as $e_i+w$, with $0\ne w\in W$ since
labels are distinct. A common $w$ occurs for a diverging number
$n$ of distinct indices. Given avoidance of the basis the vector
of evaluations $X$ is iid uniform on nonzero scalars. The event
$w\cdot X=0$ has probability at most $1/(q-1)$ by conditioning
off one nonzero coefficient. For each possible nonzero value $a$
of $w\cdot X$, avoidance requires all $n$ corresponding $X_i$
to differ from $-a$. Dropping the equation for this value and
summing gives
$$
 q^{-T}\le 1/(q-1)+(q-1)(1-1/(q-1))^n,
$$
which proves the first term in (2).

For the stronger estimate keep the $m$ selected tests $AX\ne0$
coordinatewise on the branch $w\cdot X=0$. Solve for one
coordinate $X_j$ with $w_j\ne0$. The probability of drawing
its required value, even after revealing all other coordinates,
is at most $1/(q-1)$. The matrix on the other coordinates is
obtained by replacing $A$ with
$A-A_{\cdot j}w^\top/w_j$ and dropping its now zero column $j$.
Each of the old disjoint column sets therefore has rank at least
$m-1$ on the new matrix, since the correction has rank at most
one. Take a row basis on each of these two sets. Their intersection
has size at least $m-2$, and on this intersection both sets
supply invertible minors. Apply the same disjoint-minor Fourier
estimate to these rows on the remaining iid nonzero coordinates.
The zero branch thus costs at most
$q^{-c_q\max(0,m-2)}/(q-1)$ in probability. The nonzero branches
still contribute $o(1)$, proving (2) uniformly for bounded $m$.

## Charging the two ends

Use the [typical witness count](saturation-window.md#upper-bound-on-the-probability-of-typical-witnesses)
with $D=\lfloor Hk\rfloor$ for arbitrarily small fixed $H>0$.
For any $\log N/k=1/2+o(1)$ its discarded global events still
have probability $o(1)$. Indeed the triples argument uses only an
upper bound $.55$ on this exponent, and the pattern and quadruple
exclusions have a fixed positive margin at $t/k\to u$ for each
such $H$. Work with the local restrictions on each prospective
witness, requiring in addition distinct points and distinct forms.
The rest of the stream is left unconditioned.

Write $b_i,m_i,T_i$ for the two ends' parameters, $b=b_1+b_2$,
$S$ for the number of middle stalls, $L=t-2D-S$. Relative to
$\alpha^{\binom t2}$ the log probability of the indicated local
witness at prescribed positions with these counts is at most
$$
 \lambda\Delta b-\lambda(b_1^2+b_1b_2+b_2^2)
 +O_q(b+1)+C_q D(m_1+m_2)-L(T_1+T_2)-\eta k S/2 .        \tag{3}
$$
Here $T_i$ can be replaced by any common lower bounds for the
count class. Indeed use (6) and (7) of the matching count.
Its factors are $Q^{-b}$ for $Q=(q^{k-1}-1)/(q-1)$ and
$\alpha^{\binom{t-b}2+\sum_i\binom{b_i}2}$, with the displayed
coefficient and avoidance costs. An end with $m_i=0$ must have
$b_i=0$ here. For $S$ stalls the extra factor, including the
mask, is at most $q^{-\eta k S/2}$ since $\Delta=o(k)$.
The constant $C_q$ in the coefficient count is independent of $H$,
while $\eta>0$ can depend on $H$.

The main quadratic plus $O_q(b+1)$ is at most
$\lambda x^2/3+o(k)$ by completing the square, since $x=o(k)$.
As $L\ge uk/2$, take $H$ small enough that the minor contribution
is nonpositive using $T_i\ge c_qm_i$. Thus $S$ above a fixed
constant depending on $H,q$ already gives a bound at most $M$
in (3). For the remaining counts $L=(u-2H+o(1))k$.

Call an end active when $b_i\ge\sqrt{k/(1+x)}$. On an active
end the net avoidance cost $LT_i-C_qD m_i$ is at least
$(u-1-O_q(H)-o(1))k$. For bounded $m_i$ this follows from (2)
and $u\log(q-1)=u-1$. Above a sufficiently large constant
depending only on $q$, the linear lower bound $T_i\ge c_qm_i$
already suffices. An inactive end contributes at most $o(k)$
from its positive linear terms. Dropping its nonpositive quadratic
terms leaves the maximum $\lambda x^2/4+o(k)$ for a single
active end, and $o(k)$ if neither is active. With two active ends
use the full square completion. Thus after summing polynomially
many count classes, the local probability is at most
$$
 P_H=\alpha^{\binom t2}q^{M+O_q(H)k+o_H(k)}.
$$

## Alteration

Choose $N=\lfloor((t-1)!/P_H)^{1/(t-1)}\rfloor$, using a fixed
upper bound in $P_H$. This has $\log N/k=1/2+o(1)$ as required.
The expected number of pairs of positions with identical point
or identical form is at most $N^2/Q=o(N)$. The expected number of
locally admissible distinct-label witnesses is at most $N/t$.
By Markov and the global exclusions some stream has neither
global failure nor more than $o(N)$ total such collisions and
witnesses. Delete one position per collision and per counted
witness. Every independent $t$-set in the original stream was
either counted or contained a collision. The remaining induced
graph still excludes $K_k$ by triangularity. Stirling gives (1)
up to a factor $q^{-O_q(H)}$, and taking the limit inferior first
and then sending $H$ to zero proves the stated bound.
