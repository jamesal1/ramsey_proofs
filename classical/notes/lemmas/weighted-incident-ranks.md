# Weighting all rank cutoffs in the incident construction

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Slow rows](../targets/growing-flags.md#slow-rows-and-the-incident-rank-scan).
Mathematical draft. Logs are natural.

**Claim.** There is an absolute $c>0$ such that for $k\ge3$ and
$r=t/k$ sufficiently large,
$$
 R(k,t)\ge t\left(\frac{c r}{\log^2 r}\right)^{k-2}. \tag{1}
$$
This keeps the incident construction's power of $t$ and replaces
the earlier divisor $k^2\log^2(t/k^2)$ in the base by $k\log^2(t/k)$.
For $k=o(\log(t/k))$ the gain is $k^{k-2}e^{O(k)}$ in the displayed
bounds. The [binary count](binary-flag-compression.md) can be
stronger for larger $k$.

Use [Bradač's incident rule and span scan, §2.5](https://arxiv.org/pdf/2605.28793#page=11).
In projective dimension $d=k-1$ over the field of order $q$ a flag
is a point and dual point $(a,b)$ with $a\perp b$. Join $i<j$ when
$a_i\perp b_j$ and $a_j\not\perp b_i$. In a clique each new point
is outside the preceding hyperplane containing all earlier points.
All clique points lie in the last hyperplane, giving at most $d$.
In particular no alterations are needed.

## Extension prices

For every dual point $y$ maintain the vector span $W_y$ of all earlier
$b_i$ with $a_i\perp y$ and write $r_y=\dim W_y$.
A valid extension of an independent sequence must satisfy
$a\perp W_b$, precisely because every forward hit requires a reverse
hit. Thus $j=r_b\le d$ and there are at most $2q^{d-j}$ possible $a$
for a specified $b$. Update the spans on **every** extension.

For each cutoff $0\le i\le d$ put
$$
 w_i(y)=2^{-r_y}\mathbf1_{r_y\le i},\quad
 M_i=\sum_y w_i(y),\quad
 \Phi=\sum_{i=0}^d \log(1+2^d M_i).
$$
For $j\le i\le d$ test two conditions.

* **Popular form.** The total weight of $y$ with $b\subseteq W_y$
  is at least $M_i/(4q)$. There are at most $8q^i$ such forms
  since each contributing span contains at most $2q^{i-1}$ projective
  points. Thus there are at most $16q^{d+i-j}$ candidate flags
  of rank $j$ passing this test.
* **Scarce point.** The total weight of $y$ with $a\perp y$ is
  at most $M_i/(2q)$. Write $P_i$ for these points and
  $U_i=\{y:r_y\le i\}$. The incidence identity
  $AA^\top=q^{d-1}I+Q_{d-2}\mathbf1\mathbf1^\top$,
  $Q_s=1+q+\cdots+q^s$, gives squared deviations at most
  $q^{d-1}\sum_y w_i(y)^2\le q^{d-1}M_i$ around mean
  $(Q_{d-1}/Q_d)M_i\ge3M_i/(4q)$ for $q\ge4$.
  Since $b\in U_i$, $M_i>0$. Therefore
  $|P_i|M_i\le16q^{d+1}$ and $|P_i||U_i|\le16\cdot 2^i q^{d+1}$.
  By the same identity the number of incident pairs between these
  sets is at most
  $$
  |P_i||U_i|/q+q^{(d-1)/2}\sqrt{|P_i||U_i|}
  \le20\cdot2^d q^d .
  $$

Use the first cutoff at which either test succeeds. Let $h=i-j$
be the number of earlier failures. If none succeeds use $h=d+1-j$.
In this last case allow all $Q_d\cdot2q^{d-j}\le4q^{2d-j}$
extensions at that rank. Consequently for any prescribed $h$,
summing over $j$, the number of choices is at most
$$
 40(d+1)2^d q^{d+h}. \tag{2}
$$

## Summing the losses on a path

At a failed cutoff $i$ the points $y$ with $a\perp y$ and
$b\not\subseteq W_y$ carry weight at least $M_i/(4q)$.
Each of these spans gains one dimension. Its weight at that cutoff
at least halves, including when its new rank is still below $i$.
Thus $M_i$ decreases by at least $M_i/(8q)$. Before the update
$2^d M_i\ge1$ because $r_b=j\le i$. Hence the corresponding
logarithm in $\Phi$ drops by at least $1/(16q)$. No other term
increases. For an entire independent sequence of any length this
proves
$$
 \sum h\le16q(d+1)\log(1+2^d Q_d)
 \le 64 q d^2\log q \qquad(d\ge2,\ q\ge4). \tag{3}
$$
The [single-cutoff estimate](../targets/growing-flags.md#keeping-the-extra-power-for-slowly-growing-rows)
bounded only the number of expensive steps, each then charged the
full log cost $d\log q$. Here the same order of bound controls the
**sum** of the rank offsets, with log cost $\log q$ per unit.

## The random list

A uniform flag has at least $q^{2d-1}$ possibilities. For $t$ fixed
positions of an iid uniform list, multiply the conditional counting
bounds (2) and sum over at most $(d+2)^t$ offset sequences satisfying
(3). The $t$-th root of the independence probability is at most
$$
 40(d+1)(d+2)2^d q^{1-d}
 \exp\left(64qd^2(\log q)^2/t\right). \tag{4}
$$
Choose a power of two in $[r/(256\log^2 r),r/(128\log^2 r)]$.
The exponent in (4) is at most $d/2$. Thus the root is at most
$e^{C d} q^{1-d}$ for an absolute $C$. At order
$\lfloor t q^{d-1}e^{-Cd}/(2e)\rfloor$ the expected number of
independent $t$-sets is at most $2^{-t}$. Since $R(k,t)$ exceeds
that integer, decreasing the absolute base constant gives (1).

## What this estimate still charges

To retain the $e^{O(d)}$ allowance in (4) requires
$t\gtrsim q d\log^2 q$. Merely changing the weight base from two
to a constant $z>1$ replaces the factor $2^d$ by $z^d$ and the
halving gain by $1-1/z$. This cannot change the order of the
sufficient threshold from (4). A smaller bound would follow if
the cost of specifying the failed choices could be shared between
steps, or if most of the initial potential were unnecessary. This
calculation is a limitation of the estimate only.

## A sharper base when the row grows slowly

Write $L=\log(t/k)$. For $k,L\to\infty$ and $k=o(L)$ the same
construction gives
$$
 \boxed{R(k,t)\ge t\left[\left(\frac{2}{e}-o(1)\right)
                    \frac{t}{kL^2}\right]^{k-2}.} \tag{5}
$$
This is an achieved constant in this count. We make no optimality
claim about the graph family.

**Unweighted check first.** At the current rank $j$ first test
popularity and scarcity with weight $\mathbf1_{U_j}$ and the original
thresholds $1/(4q)$ and $1/(2q)$. A success allows at most $36q^d$
choices at prescribed $j$, by the counts above without the factor
$2^d$. If both fail, the argument with
$\sum_{i=0}^d\log(1+|U_i|)$ from the
[original incident scan](../targets/growing-flags.md#keeping-the-extra-power-for-slowly-growing-rows)
bounds the number of such steps by $32 q d^2\log q$. Indeed at least
$|U_j|/(4q)$ ranks rise out of their old cumulative set and each
contributes at least $1/(1+|U_j|)$ to the total log decrease.
This count applies without changing how the spans are updated.

**Only on failure**, start again at cutoff $j$, now using
$w_i(y)=z^{-r_y}\mathbf1_{r_y\le i}$. Write $\sigma=\log q$.
Take $\log z=\sqrt{\sigma/d}$ and $\tau=d^{-1/2}$.
For the field choice below $z\to\infty$ and $d\log z=o(\sigma)$.
Test the following at each successive cutoff $i$.

1. If $M_i\le q^i$, there are at most $z^i q^i$ possibilities
   for $b$ and hence at most $2z^i q^{d+i-j}$ extensions.
2. Accept popularity at fraction $\tau/q$, giving at most
   $4\tau^{-1} q^{d+i-j}$ extensions.
3. Accept scarcity at fraction $(1-\tau)/q$. The mean exceeds this
   fraction by at least $\tau/(2q)$ for large parameters, since
   $Q_{d-1}/Q_d=(1-1/Q_d)/q$. Therefore
   $|P_i|M_i\le4q^{d+1}/\tau^2$, and mixing bounds the count of
   pairs by $O(\tau^{-2}z^i q^d)$.

If even cutoff $d$ fails, use the unrestricted count from the proof
of (2) at $h=d+1-j$. For each failed
cutoff the weighted mass decreases by a proportion of at least
$\gamma/q$, where $\gamma=(1-1/z)(1-2\tau)=1-o(1)$.
In particular, **a cutoff can fail only while $M_i>q^i$**.
All masses are nonincreasing, so even counting a possible last
crossing, cutoff $i$ fails at most
$1+(q/\gamma)\log(Q_d/q^i)$ times. Set $h=0$ on initial
unweighted successes. Summing the weighted failures gives
$$
 \sum h\le d+1+\frac q\gamma
 \left(\frac{d(d+1)}2\sigma+O(d/q)\right)
 =(1/2+o(1))qd^2\sigma . \tag{6}
$$

Encode the initial success bit, rank and offset at each step using
$O(\log(d+2))$ nats per step. The weighted overhead of
$d\log z+O(\log(d+2))$ is paid only at initial failures, including
those with zero offset. Thus the log of the $t$-th root of the
independence probability is at most
$$
 -(d-1)\sigma+O(\log(d+2))
 +(1/2+o(1))\frac{q d^2\sigma^2}{t}
 +O\left(\frac{q d^2\sigma}{t}(d\log z+\log(d+2))\right).
$$
The last term is $o(q d^2\sigma^2/t)$. Choose a prime
$q\sim x(t/k)/L^2$ for fixed $x>0$ using the prime number theorem.
Then $\sigma\sim L$ and $q d^2\sigma^2/t\sim xd$.
The first moment therefore allows
$t[(xe^{-x/2}-o(1))(t/k)/L^2]^{k-2}$ as a lower bound on
$R(k,t)$, absorbing the binomial factor $e$ by $k\to\infty$.
The maximum in $x$ is at $2$, giving (5).
