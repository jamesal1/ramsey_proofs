# Spectral blocks and changes of weights without deletion

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

17 December 2026 · Proof flow · Previous spectral test · Regimes

**Mathematical draft.** Fix $d>0$, let $k\to\infty$, and suppose
$t/k^{4/3}\to\infty$ and $t\le k^{3/2}\sqrt{\log k}$. Write $Q=\binom{t+k-2}{k-1}$ and $B=1-1/e$.
A graph on $n=\lceil Q B^k e^{-dk}\rceil$ vertices with neither a
$k$-clique nor an independent $t$-set must admit a probability law
$\mu$ with the following properties. Put loops on the graph, write
$A$ for its adjacency, $q=P_0 k/t$ for a sufficiently large fixed
$P_0=P_0(d)$, and $T=A/q$ acting on $L^2(\mu)$. There are constants
$c,c',C,L>0$ depending only on $d$ such that

* $\sum_x\mu(x)^2\le e^{Lk}/n$, all degrees on the support are at
  most $2q$, and the [diffuse bound](edge-information.md#statement)
  holds with $C$.
* For **every** family of real vectors with $\|v_x\|\le1$,
  $\mathbb E_{x,y}T_{xy}\langle v_x,v_y\rangle\ge-\theta/k$ for $\theta=1/(1000P_0)$.
* List the positive eigenvalues in decreasing order, padded by zeros.
  With $N=\lfloor c\,t^{3/2}/k\rfloor$ one has
  $$
    \boxed{\displaystyle
       \sum_{j>N,\ \lambda_j>c'/k}\lambda_j^3 >
           \frac{c'}{kq}.} \tag{1}
  $$

Thus the same law needs both a large positive spectrum and a lower
bound on all vector tests. The old count was of order $k/\log k$.
At $t\sim k^{1.4}$ the new count is of order $k^{1.1}$, and at
$t\sim k^{1.49}$ it is of order $k^{1.235}$. Excluding this joint
obstruction would give the fixed exponential discount in the indicated
range. The unrestricted Ramsey bound below the three-halves power
remains open for arbitrary $d$.

## A block of linear size

The local argument uses only $k^{-3}\le q=o(1)$, the degree cap
and diffuseness. In particular, every probability law
$\rho\le e^{10k}\mu$ satisfies
$\mu\{i:\mathbb E_\rho T_{xi}>C\}\le e^{-k}$.
All norms and unmarked integrals use $\mu$.

Let $V$ have dimension at most $r=\lfloor k/100\rfloor$, with
$\|v\|_\infty\le k^{10}\|v\|_1$ on $V$. Except for pivots of mass
at most $e^{-3k/4}$, simultaneously for every $v\in V$,
$$
 \int A_{xi}|v(x)|\,d\mu(x)\le 2Cq\|v\|_1. \tag{2}
$$
Indeed take a $1/2$-net of the unit sphere **in its own $L^1$ norm**.
A maximal separated set has size at most $5^r$ by comparing volumes
of disjoint balls of radius $1/4$ inside a ball of radius $5/4$.
For each net point $v$, apply diffuseness to the law $|v|\mu$.
Outside the union of the exceptional sets the supremum of the left
side on the unit sphere is at most $Cq$ plus half that supremum.
This proves (2).

The span of any $r$ eigenfunctions with eigenvalues above $c'/k$
satisfies the height condition. The eigenvalue equation bounds
each normalized eigenfunction by $\sqrt{2/q}\,k/c'$. Cauchy-Schwarz
first gives $\|v\|_\infty\le O_{c'}(k^3)\|v\|_2$, then use
$\|v\|_2^2\le\|v\|_\infty\|v\|_1$. Write $W_b(\cdot,i)$ for the
orthogonal projection of $T_i$ on that span. For good $i$,
$$
 \|W_b(\cdot,i)\|_2^2=\langle W_b(\cdot,i),T_i\rangle
 \le 2C\|W_b(\cdot,i)\|_1\le 2C\|W_b(\cdot,i)\|_2.
$$
A second use of (2) gives $\int A_{xi}|W_b(x,i)|\,d\mu(x)=O_C(q)$.
Each block has its own net. Only the good pivot sets are intersected.

## Projecting and restoring the mask

Take the first $N$ positive modes above $c'/k$, or all such modes
if fewer. Let $W$ be their sum and use $m=\max(1,\lceil N/r\rceil)$
blocks, allowing empty ones. Assume $mq=o(1)$ and $m$ polynomial.
For all $i$ in a set $G$ of mass $1-e^{-\Omega(k)}$,
orthogonality and (2) give
$$
 \|W_i\|_2^2=O_C(m),\qquad
 \int A_{xi}|W_{xi}|\,d\mu(x)=O_C(qm). \tag{3}
$$
The same estimates hold for good rows by symmetry.

Put $R=T-W$, $P$ the orthogonal projection off constants, and
$g=-qRP$, so that $g_{xi}=-A_{xi}+u_{xi}$ with
$u_{xi}=q(W_{xi}+\bar R_x)$ and $\bar R_x=\int R_{xi}\,d\mu(i)$.
Take the pivot law $\nu=\mu(\cdot\mid G)$. On good rows set
$$
 w_{xi}=(1-A_{xi})(1+u_{xi})_+,\qquad
 f_{xi}=w_{xi}/\mathbb E_\nu w_{xi}.
$$
On other rows normalize $1-A_{xi}$ by its $\nu$-mean instead.
Write $h=f-1$ and $e=h-g$. Then
$$
 \mathbb E_\nu h_{xi}=0,\quad
 \mathbb E_\nu h_{xi}^2\le 2q+O_C(q^2m),\quad
 \int |e_{xi}|\,d\mu(x)=O_C(q^2m)\quad(i\in G). \tag{4}
$$

Here are details of the two different marginals. On good rows
$|\bar R_x|=O_C(\sqrt m)$. On $G\times G$, integrating in either
coordinate with the other fixed, (3) gives
$\int u^2=O_C(q^2m)$ and $\int A|u|=O_C(q^2m)$.
The difference $|w-(1+g)|$ is bounded by $A|u|+u^2$.
All kernel entries used before normalization are polynomially
bounded even on the exceptional sets. Thus the row mean of $w$
under $\nu$ is $1+O_C(q^2m)$ since $g$ has zero row means under
$\mu$. Normalization costs $O_C(q^2m)$ in column $L^1$ too, since
$\int_G w_{xi}\,d\mu(x)=O_C(1)$. On allowed entries
$|(1+u)_+-1|\le |u|$, so their contribution to the row variance
is $O_C(q^2m)$. Deleted entries contribute at most $2q/\mu(G)$.
The elementary normalization on bad rows also gives (4).

For any column $e_i$ with $i\in G$ we now have
$$
 |\langle e_i,T e_i\rangle|\le
 C\|e_i\|_1^2+e^{-\Omega(k)}=O_C(q^4m^2)+e^{-\Omega(k)}. \tag{5}
$$
For $\|e_i\|_1\ge e^{-k}$ use the diffuse bound with density
$|e_i|/\|e_i\|_1$, and bound the exceptional integral with the
polynomial heights. Otherwise use $\|T\|_\infty\le1/q$ entrywise.

## A test on all negative directions at once

Write $\mathcal E(a)=\mathbb E_{i\sim\nu}\langle a_i,T a_i\rangle$.
If the vector test in the statement holds, then
$$
 \mathcal E(h)=2\mathcal E(g)+2\mathcal E(e)-\mathcal E(g-e).
$$

Every row has $\mathbb E_\nu g_{xi}^2\le2q/\mu(G)$ by orthogonality
of the spectral truncation and centering. Thus
$\mathbb E_\nu(g_{xi}-e_{xi})^2=\mathbb E_\nu(2g_{xi}-h_{xi})^2
\le 27q$ by (4). Apply the vector test to the row vectors
$(g-e)(x,\cdot)/\sqrt{27q}$ in $L^2(\nu)$.

For the first energy, retain only the positive spectral part $T_+$,
then extend the average back to $\mu$ at cost $1/\mu(G)$.
Right multiplication by $P$ contracts Hilbert-Schmidt norm, giving
$$
 \mathcal E(g)\le\frac{q^2}{\mu(G)}
 \|T_+^{1/2}RP\|_{\rm HS}^2
 \le\frac{q^2}{\mu(G)}
 \left(\sum_{j>N,\ \lambda_j>c'/k}\lambda_j^3+
       \frac{2c'}{kq}\right),
$$
where $\operatorname{tr}(T^2)\le2/q$. If (1) fails, (5) yields
$$
 \mathcal E(h)\le(6c'+27\theta+o(1))q/k+O_C(q^4m^2). \tag{6}
$$
Choose $c'=\theta$. With $N=\lfloor c\,t^{3/2}/k\rfloor$,
$m=O(1+c\,t^{3/2}/k^2)$, $mq=o(1)$, and
$kq^3m^2=O(P_0^3(k^4/t^3+c^2))$. After fixing $P_0,C$, choose
$c$ sufficiently small. Then (6) is at most $q/(10P_0 k)$.

## Paying for changes of law

Use the [binomial starting estimate](compensated-drift.md#a-separate-derivation-of-the-starting-estimate)
with $\log M_*=k\log(et/k)+k^2/t+\sqrt k$. The additional $k^2/t$
covers $(k-i)\log(1+(k-i)/t)$ and is $o(k)$. Rounding $n$ up
does not affect the estimates. First fix $P_0$ large enough that
the initial looped density is at most $1.1q$. Put
$L=20+4P_0+10/\theta$, then fix $C$ from that starting estimate for
this $L$. Use the [same trimming rule](compensated-drift.md#paying-for-the-concentration-of-weights)
above degree $2q$ and potential
$$
 F_{j,l}=p(\mu)+n\exp(-10k-4qj-2ql)\sum_x\mu(x)^2
$$
after $j$ pivots and $l$ changes of law without a pivot.
Here $p(\mu)=\mathbb E A_{xy}$. A pivot using (6) increases
the potential by at most $q^2/(10P_0 k)$ for some outcome.
Indeed the factors have mean one in each row, their second moments
are at most $1+3q$, and the expected change in the unnormalized
density term is $q\mathcal E(h)$. The expected square of the
surviving mass is at least one. This gives the asserted bound
after normalizing for at least one outcome of positive mass.

If the vector test fails, take witnessing unit-ball
vectors $v_x$ and a standard Gaussian vector $Z$ on their finite
span. Multiply each vertex weight by
$$
 a_x=1+\operatorname{clip}\big(\sqrt q\,\langle v_x,Z\rangle,
                                  -1,1\big).
$$
These factors are nonnegative with mean one and second moment
at most $1+q$. By the Gaussian tail bound and Cauchy-Schwarz,
uniformly in $x,y$,
$$
 \mathbb E(a_x-1)(a_y-1)=q\langle v_x,v_y\rangle+
 O(e^{-1/(8q)}).
$$
Here $1/q\gg k^{1/3}$, so the error is smaller than any inverse
power of $k$. The expected unnormalized density term drops by
at least $\theta q^2/(2k)$. Decay by $e^{-2q}$ pays the second
moment, and the same squared-mass argument selects an outcome
decreasing $F$ by at least this amount. This operation preserves
the support restriction from all previous pivots.

In total the $t$ pivots can add at most $q/10$. Thus $F\le1.3q$
for large $k$, and nonnegativity gives $l\le 3k/(\theta q)$.
These estimates hold after each update, keeping the squared mass
below $e^{Lk}/n$ and justifying the next application of diffuseness.
Trimming terminates on each finite support. Consequently either
we find a law passing the vector test and satisfying (1),
or we select an independent $t$-set. This proves the claim.

## Exact balancing for smaller ratios

There is a separate consequence of (2) for **every**
$t/k\to\infty$ with $t\le k^3$. At the same starting order,
a counterexample forces a trimmed law with more than
$\lfloor k/100\rfloor$ positive eigenvalues above $1/(100P_0 k)$.
This removes the logarithm in the single partition bound.
It uses no change of law between pivots.

Take any space $V$ as in (2). There are nonnegative survivor factors
vanishing on forbidden pairs, with mean one and second moment at
most $1+3q$ in each row, such that **every** column of $f-1$ used
by the pivot law is orthogonal to $V$. Here is the construction.
Use $\nu$ conditioned on the good pivots of (2). Set $a=2Cq$.
For each such pivot $i$ and any function $b$ on the rows one can
find $z_i$ with
$$
 \|z_i\|_\infty\le \frac a{1-a}\|b\|_\infty,\qquad
 \int (1-A_{xi})z_i(x)v(x)\,d\mu(x)
 =\int A_{xi}b(x)v(x)\,d\mu(x)\quad(v\in V).
$$
Indeed the functional on the right is bounded by
$a\|b\|_\infty\|v\|_1$, and the allowed restriction of $v$ has
$L^1$ norm at least $(1-a)\|v\|_1$. Extend this functional on the
restricted subspace to all allowed rows with the same norm by
finite-dimensional Hahn–Banach and use $L^1$ duality.

Apply this with $b=1$ to form $f^0_i=(1-A_i)(1+z_i)$. The
columns of $f^0-1$ are orthogonal to $V$. The row mean error
$b=\mathbb E_\nu f^0_i-1$ is therefore orthogonal to $V$ too and
has sup norm $O_C(q)$ by the degree bound. Given the present error
$b$, subtract $(1-A_i)(b+z_i)$ in each column using the displayed
construction with this $b$. This preserves column orthogonality.
The new error is $\mathbb E_\nu[A_i b-(1-A_i)z_i]$ with sup norm
at most $(2q/\mu(G)+a/(1-a))\|b\|_\infty$. This is a contraction.
The limit has exact means and equals $1+O_C(q)$ on allowed entries,
so positivity and the second moment bound follow.

If the claimed eigenvalue count fails at a trimmed law, use the span
of all eigenfunctions above the stated cutoff. Averaging over columns
now gives $\mathcal E(f-1)\le 3q/(100P_0 k)$ by the spectral theorem.
The pivot argument above closes with $l=0$. In the range of (1)
the two tests can be made at the same law, using either successful
pivot before declaring an obstruction.

## Local checks and remaining obstruction

The finite diagnostic
passed in priority-one job `spblocks1217a` on a looped 64-cycle
and the looped six-dimensional cube, each with two laws and two
truncation ranks. It checks the projections, mask, row moments,
parallelogram identity and unclipped covariance on a finite sign
space. It does not test the large-$k$ bounds or the Gaussian tails.

For comparison, the trace budget by itself gives only
$\sum_{\lambda_j\le c'/k,\ \lambda_j>0}\lambda_j^3\le 2c'/(kq)$.
The missing estimate concerns modes **above** that cutoff after
discarding the first $N$. The degree bound allows order $k^2/q$
such modes. An exclusion must use more structure than this trace
bound.
