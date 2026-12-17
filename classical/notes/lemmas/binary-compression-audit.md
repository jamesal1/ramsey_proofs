# Compression over prime power fields

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026. Companion to the [binary argument](binary-flag-compression.md).
All references to numbered estimates below are to that argument.

## A version with variable characteristic

Suppose that every nonempty finite subset $U$ of a vector space over
$\mathbb F_p$ with $|U-U|\le M|U|$ is covered by $(2M)^{O(h)}$
cosets of a subspace of size at most $|U|$, with an absolute implied
constant and $1\le h=h(p)\le p^3$ integral.
One may take $h=1$ for $p=2$ by
[Gowers, Green, Manners and Tao, Theorem 1.2](https://arxiv.org/pdf/2311.05762)
and $h=p^3$ for odd $p$ by their
[bounded torsion theorem, Theorem 1.1](https://arxiv.org/pdf/2404.02244).
For the latter, the sumset version suffices. Choose nonempty
$X\subseteq U$ minimizing $\lambda=|X-U|/|X|\le M$. For a finite
set $C$, add translates $X+c$ one at a time. If only the part
$X_c+c$ is new, the contribution of $X-U+c$ to the union of the
enlarged translates is at most $|X-U|-|(X\setminus X_c)-U|
\le\lambda|X_c|$. Thus $|X-U+C|\le\lambda|X+C|$. Taking $C=-U$
gives $|U+U|\le M^2|U|$.

For $q=p^n$ and $d,q\to\infty$, set
$$
 D=(d+1)\log q,\qquad H_h=d/h+\log q,\qquad
 Y_h=1+\max(0,\log(D/(hH_h))).
$$
For $Y_h\le Z\le Y_h+(\log q)/d$ take
$$
 t=\lceil C h qDZ\rceil,\qquad
 N=\lfloor t q^{d-1}\exp(-A H_h/Z)\rfloor .
$$
Then for the same independent uniform nonincident list and ordered
rule, $\Pr(\alpha\ge t)<e^{-t}$ for sufficiently large absolute $C,A$.
In particular each fixed characteristic gives the binary order with
constants depending on the characteristic. This adds field choices
without improving the optimized binary Ramsey bound.

The dependence on the covering exponent is linear in the threshold.
The [recent claim by Correia](https://www.tomdco.com/research/pfr-optimal-log-torsion)
of a $p M^{O(\log p)}$ cover for difference sets would permit
$h=\lceil\log_2 p\rceil$ by the same argument. This refinement is
conditional here and the $p^3$ version uses only the papers above.

## Proof

Use the binary proof with two scales. In a round at deficit $\Delta$
put $W=\eta\Delta$, $K=W/h$, and continue while $K\ge H_h$.
The narrow scale $K$ controls the entropy deficits and pair selection.
The wide scale $W$ controls the compression cost and the new domains.

1. For sparse pairs at the narrow scale, replace the binary character
   by $\exp(2\pi i\,\mathrm{Tr}(x\cdot y)/p)$ with trace to the prime
   field. Summing over nonzero multipliers still gives a real number
   at most $-1/2$. Choose a multiplier for which the real part of the
   expectation is at most $-1/(2q)$. Jensen and orthogonality give (3),
   since the fourth absolute moment counts additive quadruples.
   Explicitly $E(X)/|X|^3\ge e^{-16K}/320$ by
   $|X|\ge .1ae^{-K}$, $ab\ge e^{D-10K}$ and $K\ge\log q$.
   [Reiher and Schoen, Theorem 1.2](https://arxiv.org/pdf/2308.10245)
   with $\epsilon=1/4$ gives difference doubling $e^{O(K)}$ on a
   fraction $e^{-O(K)}$ of $X$. Apply the covering hypothesis.
   Each extracted piece has mass at least $e^{-O(W)}$ and maximum
   conditional atom at most $e^{O(W)}/a$. The affine spaces over
   $\mathbb F_p$ take $O(D^2)$ nats each, since a vector takes $D$
   nats and the dimension over the prime field is $D/\log p$.

2. In the known-domain filter use $W$ in place of $K$ throughout §2.
   Its cap is now $b e^{O(W)}$, and its message length is
   $O(D^2\log\log q+qW(g+W))$. Both the rejection sampling table size
   and the incidence variance bound use the conditional atom bound
   from step 1. Here $W\ge d+h\log q$ so $\log(qD)=O(W)$.

3. The entropy lower bound (5) has $H_h$ in place of $H$.
   Use the same scan to obtain (7) with $B=O(qD\Delta)$.
   Indeed $t/(qD\Delta)=O(CZ/H_h)=o(1)$ during the rounds,
   since $Y_h\le1+\log\min(d+1,2\log q)$ for large $q$.
   Divide the $u$ range into bins of width $W$, using blocks of
   $4T$ slots with $T=\lceil qK\rceil$. Apply (8) in each pass
   with the original usability thresholds at scale $K$.
   Bad blocks and failed sparsity tests cost in expectation
   $O(B/K+qB/T)=O_\eta(h qD)$ positions.

4. Reserve the first and last $h+1$ usable blocks in each bin and
   pass, dropping all usable blocks when at most $2(h+1)$ remain.
   Among the first $h+1$ usable representatives, two are within
   $K$ in $u$, by subdividing the bin into $h$ equal intervals.
   Use the earlier point and later form for the early pair.
   Repeat at the late end. Thus each donor pair still satisfies
   $|\log(ab)-D|\le 10K$, although the target domains are rounded
   to width $W$. Incomplete blocks and these reservations cost
   $O((D/W+1)hT)=O(qD)$ slots. The choices are functions of the
   history and indices in that pass before exposing new values.

5. Propagate domains as in §5 using width $W$, rounding both log
   bounds **up** to their respective public bin bounds. This also
   specifies the overflow cap for the decoder. Increasing the
   cap preserves the filter guarantees, since the exceptional union
   is already bounded using the smaller private size. The gaps
   telescope to $\sum(g+W)=O(D)$. Since $D/W\le 2\log q$, the
   expected loss to failed filters is $o(hqD)$, and (9) holds
   with $W$ replacing $K$. In particular the slot indices cost
   $O(tY_h)=o(qDW)$, since
   $ZY_h/H_h\le Y_h^2/H_h+Y_h/d=o(1)$. The affine space terms
   cost $o(qDW)$ as well. Thus both the product log bound $D+O(W)$
   and message length $O(qDW)$ give the halved invariant for
   sufficiently small absolute $\eta$.

There are $O(Y_h)$ rounds. Choose $C$ large enough to retain at least
$t/2$ slots in expectation. At termination $\Delta<hH_h/\eta$
even when there were no rounds. The final scan has excess entropy
at most $5qD\Delta+O(t)$ over $D$ per retained slot summed in
expectation. This contradicts the lower bound with excess at least
$A H_h t/(2Z)-3t$ for sufficiently large absolute $A$.

## Checks on adaptive choices in both versions

* The event that a particular word is returned by any selection rule
  implies that the original list contains it in order. Dividing the
  union bound by the conditioning probability proves (5) also when
  the number of slots varies. No distributional assumption on the
  chosen subsequence enters the temporary scan.
* For (8), condition on the past and the choices in the other blocks.
  Write $J_i$ for information against the representatives of those
  other blocks. It does not depend on the index chosen in the block
  of $i$. With selection probability $s\le 2/m_0$, the expected
  selected contribution is $sJ_i$, whereas the unselected contribution
  is at least $(1-s)J_i$. This gives a ratio at most $4/m_0$ for
  large $m_0$. Only the unselected contributions need telescope.
  The two passes use separate conditional laws. Bound their losses
  separately, then take the union before assigning slots to passes.
* The donor laws and acceptance decisions stay private. A public
  table for a sampled affine space can supply uniform coordinates in
  the transmitted basis plus an independent uniform scalar for each
  trial. An index recovers the vector without the acceptance rule.
  Encode an empty-result bit per test for truncation or overflow.
  This costs $O(1)$ per test and also works with the original private
  overflow threshold. Averaging over the fresh tables and fixing them
  for the round bounds expected losses while the code length bound
  holds for every realization.
