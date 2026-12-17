# A finite lower bound from the number of available hyperplanes

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Comparison](../targets/growing-flags.md#a-field-choice-for-fixed-ratios).
Mathematical draft. Natural logs. Use the nonincident ordered pairs
from [Bradač, §2.4 and Theorem 1.4](https://arxiv.org/pdf/2605.28793).
We keep the full decay of the available set before it becomes small.

## Product estimate

For integers $3\le k\le t$ and any prime power $q$ put
$d=k-2$, $Q=1+q+\cdots+q^d$, $p=1-1/q$, $a=-\log p$.
For $x\ge0$ define
$$
 F_n(x)=\prod_{i=0}^{n-1}\max(q,p^i x),\qquad F_0(x)=1.
$$
Then
$$
 \boxed{
 R(k,t)\ge \frac{t}{12e}\,q^{d-1}
  \exp\left[-\frac1t\sum_{i=0}^{t-1}(\log(Q/q)-ia)_+\right].
 } \tag{1}
$$
The constant is chosen for a simple uniform proof.

**One step.** Start with any set of $M$ permitted dual points in
$\mathrm{PG}(d,q)$. For a fresh uniform point let $M'$ count the
permitted hyperplanes missing it. Write $\rho=(1-1/Q)/q$.
The incidence identity gives
$$
 \mathbb E M'=(1-\rho)M,\qquad
 \operatorname{Var}(M')=q^{d-1}M(1-M/Q)/Q\le M/q.
$$
Conditional on the point, the new dual label is uniform on its
$q^d$ nonincident choices. The probability of extending an
independent sequence is exactly $M'/q^d$. The entire remaining
domain is then this new set of $M'$ forms.

We claim for $n\ge1$ that
$$
 \mathbb E[M' F_{n-1}(M')]\le12 F_n(M). \tag{2}
$$
For $M\le q$ the ratio is at most one. Otherwise write $x=M/q>1$,
and $f(u)=u F_{n-1}(u)/F_n(M)$. This is increasing, with $f(pM)=p$
and $f(M)\le x$. The function $v\mapsto\log f(e^v)$ is convex
as a sum of maxima of affine functions and an affine term. Thus
$f(M')\le x^\theta$ where $\theta=0$ if $M'\le pM$, and otherwise
$\theta=\log(M'/(pM))/a\le1$.
From $p\ge1/2$ and $a\ge1/q$,
$$
 \mathbb E\theta^2\le
 (2q/M)^2\mathbb E(M'-pM)^2\le8/x,
$$
using $M\le Q$ and the displayed variance. The exponential series on
$0\le\theta\le1$ gives $x^\theta\le1+\theta\log x+\theta^2 x$.
Its expectation is at most
$9+\sqrt8(\log x)/\sqrt x\le 9+2\sqrt8/e<12$.

**Iteration.** By induction for any starting domain the probability
of $n$ successful steps is at most $(12/q^d)^n F_n(M)$, since the
next step has the conditional probability above and (2) is uniform
in the set. Starting at all $Q$ forms proves the probability bound
for any prescribed $t$ positions. Take a stream of length the floor
of the right side of (1). The expected number of independent $t$-sets
is strictly less than one by $\binom Nt<(eN/t)^t$ when $N\ge t$;
the shorter case needs no estimate. A clique has at most $d+1$
members since each new form separates the new point from all earlier
ones. This proves (1).

## Fixed ratios

For fixed $q$ and $r=t/k\ge1$ in a compact interval, (1) gives
$R(k,t)\ge c_q t\exp(k f_q(r))$, for some $c_q>0$, where
$$
 f_q(r)=
 \begin{cases}
 ra/2 & ra\le \log q,\\
 \log q-(\log q)^2/(2ra)&ra\ge\log q.
 \end{cases} \tag{3}
$$
Indeed replacing $\log(Q/q)$ by $k\log q$ costs $O_q(1)$ after
division by $t$, and replacing the sum by the integral from zero
to $t$ costs at most $k\log q/t$. At $q=2$ this gives
$(1-1/(2r))\log 2$, the rate of Bradač's Theorem 1.4. See the
[exact binary count and alteration](binary-ratio-prefactor.md)
for a prefactor comparison with his Theorem 1.5.
No assertion of literature priority is intended.

The first switch from $2$ to $3$ is at
$$
 r_{23}=\frac{(\log3)^2/(2\log(3/2))-(\log2)/2}{\log(3/2)}
        =2.81597007\ldots .
$$
Both formulas use the second branch there. Before $\log3/\log(3/2)$,
$f_2-f_3$ is concave and positive at both endpoints of the interval
starting at one. For $q\ge4$, $f_q(r)\le r\log(4/3)/2$ until
the switch, which is smaller than $f_2(r)$ there by the same
endpoint argument. Beyond $r_{23}$ even the $q=3$ second branch
beats $f_2$.
For any specified $r$ the upper estimate $f_q(r)\le r/(2(q-1))$
cuts off the search once it drops below an achieved rate.

## How much the first moment can give

For fixed $q$ there is a reverse estimate on the probability $P_t$
that one prescribed set of positions is independent. For any $0\le m\le t$,
$$
 P_t\ge Q^{-(t-m)}p^{m(m-1)/2}. \tag{4}
$$
To see this, for the first $m$ positions sample independent points
first and let $M_i$ count the forms missing the first $i$ points.
Conditional on the points, independence of this prefix has probability
$\prod_{i=1}^m M_i/q^{dm}$. The transition mean is
$\mathbb E[M_i\mid\text{past}]=(q^d/Q)M_{i-1}$.
Working backwards through the product, conditional Jensen at powers
$1,2,\ldots,m$ gives an expectation at least
$Q^m(q^d/Q)^{m(m+1)/2}$ for the numerator. Thus the probability
is at least $(q^d/Q)^{m(m-1)/2}$, which implies the asserted prefix
estimate. For $m>0$ the last successful form misses every prefix
point. Require this same dual label at all remaining positions.
Each has probability $1/Q$ and its own point automatically misses
that form. For $m=0$ prescribe any common dual label.

Taking $m=\min(t,\lfloor k\log q/a\rfloor)$ yields
$$
 -\frac1t\log P_t=k f_q(t/k)+O_q(1)
$$
by (2) and (4) at fixed ratios. Hence if
$N=t\exp(k(f_q(t/k)+\epsilon))$ up to rounding, with fixed
$\epsilon>0$, the expected number of independent $t$-sets tends
to infinity by $\binom Nt\ge(N/t)^t$. This pins down the rate
available from counting all independent sets in expectation for
this law. It does not force a typical list to have one. The rare
common-label suffix in (4) illustrates what a different analysis
could discard.

## Growing ratios

For $r\to\infty$ and $k\to\infty$, (1) with a prime
$q\sim 2r/\log^2 r$ gives
$$
 R(k,t)\ge t\left[\left(2/e-o(1)\right)r/\log^2 r\right]^{k-3}.
$$
In fact $\sum (\log(Q/q)-ia)_+$ is at most
$\log(Q/q)+\log^2(Q/q)/(2a)$, and $a\sim1/q$.
The [incident scan](weighted-incident-ranks.md#a-sharper-base-when-the-row-grows-slowly)
retains another power for $k=o(\log r)$. For larger rows use
[binary compression](binary-flag-compression.md#6-ramsey-comparison)
to save a log factor up to an iterated logarithm.
