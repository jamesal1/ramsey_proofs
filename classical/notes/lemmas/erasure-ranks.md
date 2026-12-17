# Consistency across separated erasure ranks

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft. Keep $a=\alpha(G)$, $p=\log(a)/a$, $M=a\log a$,
$h(t)=t-t^2/2$. Suppose $G$ is triangle-free, $k/a\to T\in(0,1)$
and an independent $k$-set $S$ has $H(S\mid Z)=(h(T)+o(1))M$.
Given the set and marks $Z$, order the set uniformly. Write
$P_j$ for the prefix, $\pi_j$ for the next law given the history
including $Z$, and $d_\nu(v)=\nu(N(v))$.

## A frozen earlier measure

Choose $I/a$ uniformly on the grid in a fixed positive-length
interval strictly inside $(0,T)$, independently of the path. Put
$\mu=\pi_I$, $Q=S\setminus P_I$ and $m=k-I$. For $v$ put
$C_v=|N(v)\cap Q|$. Then
$$
 \boxed{\mathbb E\sum_v\mu_v\left|\frac{C_v}{mp}-1\right|=o(1).}
 \tag{1}
$$
For fixed $\epsilon>0$ with $I\le k-\epsilon a$ throughout,
$$
 \boxed{\max_{I\le j\le k-\epsilon a}
    \sum_v\mu_v\left|\frac{d_{\pi_j}(v)}p-1\right|
    \ \longrightarrow\ 0\quad\text{in probability}.} \tag{2}
$$
The error at any one history-dependent stopping time in this
range tends to zero in mean. In the other direction,
$$
 \max_{I\le j\le k-\epsilon a}
    \sum_v\pi_j(v)\left|\frac{d_\mu(v)}p-1\right|
    \ \longrightarrow\ 0\quad\text{in probability}. \tag{3}
$$
This includes a linear number of later ranks, with the original
measure retained even on vertices that have become unavailable.

### From one short block to the entire tail

Sample $v$ from $\mu$ independently of the continuation given
the starting history. By the degree estimate and block comparison,
$\mathbb E C_v/(mp)=1+o(1)$, where the ratio is taken before
averaging. Also the probability that the next $l=\lfloor1/p\rfloor$
vertices miss $N(v)$ tends to $e^{-1}$. Indeed summing (4)
there gives $\mathbb E\mu(U_l)\to e^{-1}$ for closed
neighborhoods, and the cost of opening them is at most
$l\max\mu=O(1/\log a)$. This step uses the one-tag comparison.
The stronger four-cycle argument is needed for local histograms
inside individual neighborhoods.

Conditional on $Q$ and the starting state, the miss probability is
$$
 \binom{m-C_v}{l}/\binom ml
 =\exp(-C_v/(mp))+o(1)
$$
uniformly for $C_v/(mp)$ bounded. Expand the log of the product
using $l/m=O(1/\log a)$. The first moment controls the remaining
tail by Markov. With $D=C_v/(mp)$ we have
$$
 \mathbb E\big[e^{-D}-e^{-1}+e^{-1}(D-1)\big]\to0.
$$
The integrand is nonnegative, zero only at one, and grows linearly
at infinity. This proves (1) without adding a vanishing error
over a growing number of short blocks.

### The maximal estimate

Given $Q$ and the starting history, let $R_j(v)$ be the fraction
of the last $k-j$ positions in $N(v)$. For each fixed $v$, this
is a martingale under sampling without replacement with the
population known. It starts at $C_v/m$. Its final variance at
$j=\lfloor k-\epsilon a\rfloor$ is at most $C_v/(m\epsilon a)$.
Doob's square inequality and Jensen therefore give
$$
 \mathbb E\sum_v\mu_v\max_j
    |R_j(v)-C_v/m|/p=O_\epsilon((ap)^{-1/2}).
$$
Consequently $Y=\sum_v\mu_v\max_j|R_j(v)/p-1|$ has mean $o(1)$.
Return to the actual filtration $\mathcal F_j$ with $Q$ hidden.
The conditional expectation of $R_j(v)$ is $d_{\pi_j}(v)$,
so the error at $j$ in (2) is bounded by
$\mathbb E[Y\mid\mathcal F_j]$. The nonnegative martingale
maximal inequality proves (2), and optional sampling proves the
stopping-time assertion. The expression in (3) is itself a
nonnegative martingale, since $\pi_j$ is a vector martingale by
exchangeability. Its initial mean is $o(1)$ by the degree estimate.
The same stopping-time conclusion holds.

If $n\sim a^2/\log a$, one may also take $\mu$ to be uniform
on the original graph and start at zero in (1) and (2). Use
the whole-graph contact estimate (9)
in place of the short block. For (3) with these weights, the
mean under $\pi_0$ of $d_\mu/p$ tends to one by (1), and
$d_\mu/p\le1+o(1)$ by the degree ceiling.

## Two independent continuations

At rank $I$ draw $Q_1,Q_2$ independently from the conditional
tail law, sharing the history and marks. Then
$$
 \boxed{\mathbb E\frac1m\sum_{v\in Q_1}
 \left|\frac{|N(v)\cap Q_2|}{mp}-1\right|=o(1).} \tag{4}
$$
Indeed a uniform vertex of $Q_1$ has law $\mu$ independently
of $Q_2$ given the history. Thus (4) is exactly (1).
The reverse direction holds too. In particular the directed
cross count is $(1+o_{\mathbb P}(1))m^2p$. The two-sided
absolute bound improves on a lower tail alone and holds for
arbitrary full-entropy terminal weights at the random starting
rank. Typical pairs admit a matching covering $m-o(a)$ vertices
of each **labeled** side. For every subset of the first side,
sum its degrees and compare with the sum of degrees of its
neighbor set on the second. The total absolute errors on both
sides bound every Hall deficiency simultaneously by $o(a)$.
The expected overlap divided by $m$ is
$\mathbb E[m\sum_v\mu_v^2]=o(1)$ by the interior surprisal
estimate and $m\max\mu\le1$, so passing to exclusive parts
also loses $o(a)$ vertices.

## Adaptive cuts of a pair

Write $A\subseteq Q_1$, $B\subseteq Q_2$, with fractions
$x=|A|/m$, $y=|B|/m$. Write $e^\to$ for the directed cross
count including both orientations when both are present. From
(4), simultaneously for every choice, including adaptive ones,
$$
 \frac{e^\to(A,B)-e^\to(Q_1\setminus A,Q_2\setminus B)}{m^2p}
 =x+y-1+o_{\mathbb P}(1). \tag{5}
$$
Subtract the sum of degrees outside $B$ from that inside $A$.
In particular, above $x+y=1$ there is a linear-in-$a\log a$
edge cost. At equality a sparse rectangle forces its complementary
rectangle sparse too. Both can be sparse in a disconnected
model, so these marginal restrictions alone do not exclude
equality. The [marked-sample argument](marked-sparse-cuts.md)
tests what such rectangles imply for the graph itself, even
at probabilities much smaller than those controlled by (4).
