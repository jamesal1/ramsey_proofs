# Exact rank count and alteration over the binary field

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Fixed ratios](flag-ratio-profile.md) ·
[Comparison](../targets/growing-flags.md). Mathematical draft.

Use the binary ordered construction in [Bradač, Lemma 3.1 and
Theorem 1.5](https://arxiv.org/pdf/2605.28793#page=14).
Write $m=k-1$ and let $H_2$ be binary entropy in bits. Uniformly for
$t\ge k\to\infty$,
$$
 R(k,t)\ge(1-o(1))\frac{t}{e}\,
 2^{m-\frac{m(m-1)}{2(t-1)}-H_2((m-1)/(t-1))}. \tag{1}
$$
This gives a prefactor for the binary construction. Other fields
can improve the exponential rate away from the diagonal.

## The probability for a prescribed subsequence

Sample iid pairs $(x_i,y_i)$ in $\mathbb F_2^m$ with $x_i$ uniform
nonzero and $y_i$ uniform subject to $x_i\cdot y_i=1$.
Join $i<j$ when $x_i\cdot y_j=0$. The pairing matrix on a clique
is triangular with diagonal one, so every clique has size at most $m$.
Write $P_t$ for the probability that $t$ specified positions are
independent. With $B=2^m-1$,
$$
 P_t=B^{-t}\sum_{j=1}^m\binom{t-1}{j-1}
 2^{mj-j(j-1)/2}\prod_{i=0}^{j-1}(1-2^{i-m}). \tag{2}
$$
Indeed at rank $i>0$ the previous points admit a linear functional
equal to one on all of them, witnessed by the last form. On their
span it is unique. A successful step at unchanged rank has exactly
$2^{i-1}$ possible points in that span, each permitting a fraction
$2^{1-i}$ of its forms. The probability is $1/B$. A rank increase
has $2^m-2^i$ possible points, each permitting a fraction $2^{-i}$
of its forms, also valid at $i=0$. The first step is an increase.
Multiplying along a rank history ending at $j$ and choosing the other
$j-1$ increase times gives (2).

The product is between an absolute positive constant and one by
convergence of $\prod_{\ell\ge1}(1-2^{-\ell})$. Relative to $j=m$,
the summand at $j=m-s$ is at most
$O(1)m^s2^{-s(s+1)/2}$, by taking successive binomial ratios.
Consequently
$$
 \log_2 P_t=-t\log_2 B+\frac{m(m+1)}2+
 (t-1)H_2((m-1)/(t-1))+O(\log^2 m+\log t).
$$
Here the binomial entropy estimate loses at most $\log_2 t$ bits.

## Deleting one vertex per bad set

Set $N=\lfloor((t-1)!/P_t)^{1/(t-1)}\rfloor$. The expected number
of independent $t$-sets is at most $N^t P_t/t!\le N/t$.
Some list therefore retains at least $(1-1/t)N$ vertices after
deleting one vertex from each such set. Stirling's formula and
$\log_2 B=m+O(2^{-m})$ give (1). The error after dividing the
logarithm by $t-1$ is $o(1)$ uniformly.

For $t=k+a$ and $0\le a=o(k)$ the entropy is $o(1)$, giving
$$
 R(k,k+a)\ge(1-o(1))\frac{k}{e}\,
 2^{(k+a)/2-a(a+1)/(2(k+a-1))}.
$$
The exponent exceeds $(k+a-1)/2-a^2/(2k)$ in the cited Theorem 1.5
by $1/2+a(a^2-a-k)/(2k(k+a-1))\ge1/2-o(1)$.
The constant gain comes from allowing $N/t$ bad sets before deletion.
For fixed $a$ this beats the Spencer comparison in equation (5)
of that paper when $a\ge3$. No claim of priority is intended.
