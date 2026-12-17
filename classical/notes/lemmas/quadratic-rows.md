# Quadratic dimension cost for slow incident rows

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

17 December 2026 · [Regime table](../targets/growing-flags.md#slow-row-refinements).
Mathematical draft using the [external fixed-dimensional inputs](sparse-pair-input.md).

For $3\le k\le\sqrt{\log t}$ and $B_t=k^2(\log\log t)^{15}$,
$$
 R(k,t)\ge t\left(\frac{ct}{B_t\log t}\right)^{k-2}. \tag{1}
$$

## The budget and the first scan

Use the [slow incident construction](slow-incident-geometry.md)
(SI), the [cumulative scan](slow-projection-cost.md) (PC) and
[shared domains](hybrid-slow-rows.md) (HD).
Use primes $q$, $\sigma=\log q$, $Y=\log\sigma$ and
$2\le d\le\sqrt{\sigma}$. Write
$$
 \kappa=d^2 Y^{15},\quad n_*=\lceil q\sigma\kappa\rceil,\quad
 N=\lfloor n_* q^{d-1}e^{-Ad}\rfloor .
$$
Suppose a consistent word of length $n_*$ exists with probability
at least $e^{-n_*}$ in the iid incident list of length $N$.
Condition on existence and select one such word. For every further
random subword $F$ of length $n$,
$$
 H(F)\ge (d\sigma+Ad)\mathbb E n-3n_* . \tag{2}
$$
Indeed the probability of a prescribed word of length $n$ is at
most $e^{n_*}\binom Nn q^{-(2d-1)n}$, and
$n\log(e n_*/n)\le n_*$. Choose $A$ last.

Maintain a message of entropy at most $\Lambda$ specifying length
and a domain of at most $\exp(d\sigma+\Delta)$ flags per slot.
Initially no message is needed. Run both cumulative scans of PC §2,
retaining in temporary history the types and ranks, old message
and all $h$ expensive positions. Here $h=O(q\sigma d^2)$ and all
other domains have log size at most $J=d\sigma+O(1)$.
Labels and masks take $O(n_*\log(d+1))$ nats. For the expensive
values beyond their $d\sigma h$ allowance proceed as follows.

* Initially, these values in original order are **themselves
  a consistent word**. Apply [(1) of the reverse scan](reverse-potential.md)
  to this subword in the full domain, with excess $d\sigma$.
  The additional cost is $O(dh+qd^2\sigma^2)=O(qd^2\sigma^2)$.
  This only encodes the records of PC, preserving its rank labels.
* Subsequently encode them in their old domains, paying $h\Delta$ extra.

With $\Delta^{\rm eff}=\sigma$ at the first step and
$\Delta^{\rm eff}=\Delta$ thereafter put
$$
 D=d+\Lambda/n_*+\Delta^{\rm eff}/Y^{15},\qquad
 K=Y^3+DY^2,\qquad P=K Y^3 .
$$
One can use deterministic upper bounds on $D$. Thus
$$
 H(F)\le d\sigma\,\mathbb E n+O(n_*D). \tag{3}
$$
The expected joint deficit from $(n-h)J$ of the
unrecorded word given the temporary history is $O(n_*D)$ by
the same accounting and (2). We keep $D=O(d+\sigma/Y^{15})$, so
$Y^3\le K\le C\sigma Y^{-13}$ for sufficiently large $q$.

## Refresh

Use the [block estimate](cheap-blocks.md). The two passes have
$M=4\lceil qKdY^6\rceil$, $n_*/M\le\sigma^3$, and the threshold
for usable representatives is $qI_i\le1/(dY^4)$. The losses from
trimming and unusable blocks are $O(n_*D/K)$. The $h$ records
cost $O(n_*Y^{-15})$ positions. The incomplete and endpoint blocks,
including HD deletions if used, cost a fraction at most
$$
 O(M(d+d\sigma/K)Y/n_*)=O(Y^{-8}).
$$

Supply the fine tests with their starting domains as follows.

* For $d\ge Y^4$ use HD with the new exposure parameters.
  Its two product bounds (2) still hold. In its second test
  the mass charged for $p_i\ge a_0/q$ and $m_i<a_0/(2q)$
  is now $O(Y^2/d)=O(Y^{-2})$, enough over $O(Y)$ levels.
  All other estimates of coverage and failure are unchanged.
  The raw tests cost $O(qd^3\sigma Y^5)$ summed over the levels.
  By the [dimension charge](balanced-projections.md#application-to-shared-domains)
  the coarse projections cost $O(qP\sigma d^2)$ in total.
  The resulting domains meet the $.9$ hypothesis for the fine
  supports as in HD, with gaps $O(\sigma)$.
* If $d<Y^4$ omit HD. Use PC (2) on the full domains at the
  $O(d)$ band roots for $O(qP d^4\sigma)$ total. This costs
  at most $O(qP d^2\sigma Y^8)$. At the children the fine
  domains again have gaps $O(\sigma)$.

Fine tests validate afresh in the full spaces at the roots.
Keep only the new message and fix the public tables by averaging
as in PC. With the fine costs included, the expected loss is
$O(n_*/Y^2)$ and
$$
 \Delta'=O(K),\qquad
 \Lambda'=O\big(n_*\log(d+1)+qd^3\sigma Y^5+
                    qP d^2\sigma Y^8\big).
$$
The raw cost per initial slot is $O(d/Y^{10})$. The last term
per slot is $O(P/Y^7)=O(1/Y+D/Y^2)$. Thus
$D'\le C_0(d+D/Y^2)$ with an absolute constant. This preserves
the claimed range for $D$. After $O(Y)$ rounds $D=O(d)$ and
$\mathbb E n\ge n_*/2$. Apply (3) one last time. This contradicts
(2) for a sufficiently large absolute $A$.

For (1) take $d=k-1$ and a prime between $t/(4B_t\log t)$ and
$t/(2B_t\log t)$. We have $\sigma=\log t-O(\log\log t)$, so
$d\le\sqrt\sigma$ even at the upper endpoint. Then $n_*\asymp t$,
$n_*\le t$, and the SI clique exclusion and the choice of $N$
prove (1).
