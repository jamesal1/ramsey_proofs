# A sharp one-sided obstruction to small binary pieces

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Nonincident compression, §§1–2](binary-flag-compression.md).
Logs are natural. Write $D=(d+1)\log q$.

In the slow regime $d\to\infty$, $d=o(\log q/\log\log q)$, one
cannot replace the $\log q$ term in the binary piece lemma by
$o(\log q)$ uniformly. This holds even for equal-order domains,
uniform laws and zero incidences. The obstruction applies to
describing large pieces by short lists of candidate supports.
It leaves room for a direct description of sparse forms.

## Plane lifts

Take $q$ a power of two, $d+1=u+3+w$ and $u=w+1$. This subsequence
of dimensions suffices. Write $E=U\oplus X\oplus W$ over
$\mathbb F_q$ with dimensions $u,3,w$. Choose a uniform $q$-subset
$S$ of the $v=q^2+q+1$ points in the projective plane on $X$.
Let $T$ be the dual points whose lines miss $S$. Then
$$
 \mathbb E|T|
 =v\binom{v-q-1}{q}\big/\binom vq
 =(e^{-1}+o(1))v.
$$
Indeed, the ratio is the product of $1-(q+1)/(v-i)$ over
$0\le i<q$. Since $|T|\le v$, the event $|T|\ge q^2/4$ has
probability bounded below by a positive constant.

Fix one vector representative per plane point and dual point. Use
the uniform laws $P,R$ on the following projective sets
$$
 A=\{[(z,s,0)]:z\in U,\ s\in S\},\qquad
 B=\{[(0,y,h)]:y\in T,\ h\in W^*\}.
$$
The pairing is $y(s)\ne0$. On the event above,
$a=|A|=q^{u+1}$ and $b=|B|=q^w|T|\asymp q^{w+2}=a$,
so $|\log(ab)-D|=O(1)$. All size, incidence and atom assumptions
of the piece lemma hold for any $K\ge1$.

## Uniform bound over supports

For a fixed set $F$ of at most $aM$ projective labels, let
$$
 f_F(x)=q^{-u}\#\{z\in U:[(z,x,0)]\in F\},
 \qquad x\in\mathrm{PG}(X).
$$
Then $0\le f_F\le1$, $\sum_x f_F(x)\le qM$ and
$qP(F)=\sum_{x\in S} f_F(x)$. Expand the product below and use
$\Pr(J\subseteq S)\le(q/v)^{|J|}$ for every fixed set $J$. This gives
$$
 \mathbb E e^{qP(F)}
 =\mathbb E\prod_x\left(1+\mathbf1_{x\in S}(e^{f_F(x)}-1)\right)
 \le \prod_x\left(1+\frac qv(e^{f_F(x)}-1)\right)
 \le \exp((e-1)M).
$$
Thus for any predetermined collection of at most $e^h$ such sets,
with probability at least $1-e^{-r}$ all satisfy
$$
 P(F)\le ((e-1)M+h+r)/q. \tag{1}
$$
The same bound holds for a random collection independent of $S$,
averaged over its randomness and $S$.

Take $F$ to be all projective directions represented by nonzero
vectors of a binary affine space of size at most $a$. This allows
arbitrary choices of representative, even after seeing $S$.
For $n=(d+1)\log_2 q$, at most $2^{n(n+1)}$ translates and padded
generator lists are possible. Taking $M=1$, $h=n(n+1)\log 2$ and
$r=D$ in (1), we can choose $S$ with $|T|\ge q^2/4$ and
$$
 \max_F P(F)\le O(D^2)/q=q^{-1+o(1)}.
$$
Conversely a single fiber $(U,s,0)$ is affine of size $q^u$ and
mass $1/q$. Thus even the largest piece has negative log mass
$(1+o(1))\log q$. In particular the $e^{-O(K)}$ mass guarantee
fails for every $K=o(\log q)$. More generally (1) rules out
mass $q^{-o(1)}$ for any fixed family with $M,h=q^{o(1)}$.

## What a direct validation can still do

For this example every form nonzero on $U$ hits a fraction exactly
$1/q$ in each fiber. Hence all forms of $P$-incidence at most
$10^{-6}/q$ lie in $\mathrm{PG}(U^\perp)$, of size at most
$2q^{w+2}\le8b$. The encoder sends $U$ in $O(D^2)$ nats and the
decoder intersects its domain with this set. The same argument
works whenever a component of weight greater than $10^{-6}$ of
$P$ is a mixture of uniform affine cosets of $U$ avoiding zero,
projected to points. The output size bound in general is
$2q^{d-u}$.

For the reverse direction $B$ has density at least $1/8$ in this
known projective space. Here is a self-contained filter for a known
point domain $V$ of size at most $ae^g$, $g\ge0$. Take
$K\ge1+\log\log q$ and $m=\lceil Cq(g+K)\rceil$. Use $16m$
public uniform draws with replacement from $\mathrm{PG}(U^\perp)$
and send their membership bits in $B$. Except with probability
$e^{-\Omega(m)}$ there are at least $m$ successes. Conditional on
enough successes, the first $m$ are independent samples from $R$.
Keep points with at most $m/(4q)$ hits. For any fixed point with
$R$-incidence at most $10^{-6}/q$ the miss probability is
$e^{-\Omega(m/q)}$. For incidence at least $1/(2q)$ the retention
probability is at most $e^{-\Omega(m/q)}$. The dual of (2) in the
[compression proof](binary-flag-compression.md#1-describing-samples-from-a-sparse-pair)
bounds the number of points below $1/(2q)$ by
$O(q^{d+1}/b)=O(a)$. With $C$ large, the expected number of other
survivors is at most $ae^{-12K}$. Return the empty set on too few
successes or overflow of the $O(a)$ cap, allowing $a$ extra places
for the other survivors. Markov then gives total miss probability
at most $(\log q)^{-8}$. Both directions together cost
$O(D^2+q(g+K))$ nats.

## Filtering mixtures of small supports

Here is a sufficient condition for the filter in §2 of the
[compression proof](binary-flag-compression.md#2-filtering-a-known-domain)
below the $\log q$ scale. Assume
$$
 1+\log\log q\le K,\qquad D\le 2(\log q)^2,\qquad
 |V|\le b e^g,\qquad 0\le g\le 2D.
$$
Suppose $P\ge\tfrac12\mu$ atomwise for a mixture
$\mu=\sum_j w_j\mu_j$ of point laws. Assume for fixed $C_0\ge1$
$$
 \|\mu\|_\infty\le b e^{C_0K-D},\qquad
 \|\mu_j\|_\infty\le q b e^{C_0K-D},\qquad
 \mu_j\le e^{C_0K}\nu_j, \tag{2}
$$
where each proposal law $\nu_j$ has a description of at most
$C_0D^2$ nats. Then a subset of $V$ of size $b e^{O(K)}$ can be
described at cost
$$
 O(qK(g+K))
$$
with miss probability at most $(\log q)^{-8}$ for every fixed
$y\in V$ of $P$-incidence at most $10^{-6}/q$.

For $ab=e^{D+O(K)}$, the second condition permits components with
only $a e^{-O(K)}/q$ labels. The third condition asks that samples
from the component can be obtained cheaply after specifying its
proposal. No lower bound on individual mixture weights is required.

**A batch.** Draw one component $j$ with probabilities $w_j$ and
$h=\lceil D^2\rceil$ independent samples from $\mu_j$.
For a form $y$, record a hit if at least one sample is incident
to it. Define
$$
 p_j(y)=\mu_j(y^\perp),\quad
 r(y)=\sum_j w_j p_j(y),\quad
 z(y)=\sum_j w_j p_j(y)\mathbf1_{p_j(y)>1/h}.
$$
The batch hit probability satisfies
$$
 \tfrac12 h(r(y)-z(y))
 \le H(y)=\sum_j w_j[1-(1-p_j(y))^h]\le h r(y). \tag{3}
$$
The lower bound uses $1-(1-p)^h\ge hp/2$ for $hp\le1$.
To control the loss, $h\le q/2$ eventually, so $p>1/h$ implies
$p\le4h(p-\rho)^2$ for the ambient incidence density $\rho<1/q$.
Apply the variance bound (2) of the compression proof separately to
the component laws to obtain
$$
 \sum_y z(y)
 \le 4h\sum_j w_j\sum_y(p_j(y)-\rho)^2
 \le 4h q^{d-1}\max_j\|\mu_j\|_\infty
 \le 4h b e^{C_0K}/q. \tag{4}
$$
Thus at most $16h b e^{C_0K}$ forms have $z(y)>1/(4q)$.
This is $b e^{O(K)}$ since $h=O((\log q)^4)$.

**Testing.** Applying the variance bound to the mixture itself gives
$O(b e^{C_0K})$ forms with $r(y)<1/(2q)$. Outside these and
the exceptional forms in (4), equation (3) gives $H(y)\ge h/(8q)$.
Conversely every sparse form has $H(y)\le2\cdot10^{-6}h/q$.

Run $n=\lceil Cq(g+K)/h\rceil$ independent batches and keep forms
with at most $nh/(16q)$ hits. By the binomial tail, a fixed sparse
form is lost with probability $e^{-\Omega(nh/q)}$ and each form
outside the exceptional sets is retained with probability
$e^{-\Omega(nh/q)}$. Take $C$ large enough that the expected
number of such extra survivors is at most $be^{-12K}$. Return
the empty set on overflow, allowing $b$ places above the exceptional
set count. Markov gives the required cap and error.

**Cost.** Send the proposal description once per batch. For each
sample, public draws from this proposal with public uniform
acceptance coins allow rejection sampling with success probability
$e^{-C_0K}$ by (2). Send the first success index in a table of
$\lceil e^{3C_0K}\rceil$ trials, costing $O(K)$ nats. Across
$O(q(g+K))$ samples the chance of any exhausted table is at most
$O(q(g+K))\exp(-e^{2C_0K})$, negligible under the stated hypotheses.
Return the empty set in that event. The cost is
$O(n(D^2+hK))=O(qK(g+K))$.

## Consequence for binary pieces

Suppose $ab=e^{D+O(K)}$ and at least half the mass of $P$ is on
disjoint pieces with the following properties.

* All their original atoms have mass at most $e^K/a$.
* Each piece of mass $\delta$ satisfies $\delta\ge e^{-O(K)}/q$.
* Its labels admit representatives on a binary affine space of
  size at most $\delta a e^{O(K)}$.

Then (2) holds after increasing $C_0$. Use the normalized retained
law as mixture and the conditional laws of its pieces as components.
The conditional atom cap is $e^K/(\delta a)$. A uniform vector
from the indicated space projected to a point, assigning zero an
arbitrary fixed label, gives each required label probability at least
$1/(\delta a e^{O(K)})$. This is an admissible proposal.

The plane lifts attain this relaxed scale. Even replacing each
fiber by an arbitrary subset of size at least $q^u e^{-K}$ and
taking the uniform law on the new set satisfies these conditions
using the original size parameters. Each fiber fits in a binary
affine space of size $q^u=a/q$ and has mass at least $e^{-K}/q$.
The original $B$ stays nonincident and the reverse filter above
still works.

Thus the sharp obstruction to the original piece mass does not
block validation. The open structural question is whether all
sparse pairs admit the relaxed pieces or another mixture as in (2).
The simple additive-energy estimate with a $q^{-4}$ loss does not
yield these parameters. This is a conditional replacement for the
filter, leaving the unconditional Ramsey regime unchanged.
