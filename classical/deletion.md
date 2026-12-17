# 3. From the factorial bound to a bounded multiplier

[Contents](README.md) · [Released formal statements](../off-diagonal/README.md) · [Proof dependencies](notes/README.md#finite-and-growing-upper-bounds)

Write $L=\log t$, $\ell=\log L$, $m=k-2$, $s_j=t^{j+1}/(j!L^j)$. In a counterexample every open neighborhood has order less than $D$ whenever $D$ bounds $R(k-1,t)$. A selection adds a vertex to an independent set and removes its closed neighborhood. A discard removes a vertex without scoring. Thus a strategy scoring at least $n(\log D-o(\log D))/D$ forces $n\le(1+o(1))tD/\log D$. Starting with $R(2,t)=t$, substituting $D\sim s_{m-1}$ gives $\log D\sim mL$ for fixed $m$. Multiplying the successive divisors gives $m!$.

## Two proofs of the first-order result

**Thinning cliques.** Track the surviving common neighborhood of each original clique, even after its vertices disappear. A degree inside such a common neighborhood is controlled by a common neighborhood at the next rank. The last nonempty rank is an independent set and therefore has size below $t$. Descend the ranks with high moments of the remaining masses. Trim high degrees and bound the chance of crossing each mass cap before the next change of scale. This keeps the overlaps of neighboring deletion sets small enough to restart on a residual graph with controlled edge codegrees. Independent vertices found before the restart are compatible with every residual choice. The two phases together recover the full leading logarithm.

**Repeated hits.** For a particular edge take its set of common neighbors. A possible pivot hits the part of that set lying in its closed neighborhood. Bias the pivot law by the size of the hit and intersect two independent hits. Large typical hits force a large intersection by Cauchy–Schwarz. Each edge has inclusion probability equal to the square of its single-hit probability, so the expected edge count is small. The inequality $\alpha(G)\ge n^2/(n+2e(G))$ on the intersection then contradicts avoidance if the fluctuation is too large. With $j$ samples the edge probability is raised to power $j$. Optimize $j$ against the shrinking size of the intersection. Sampling through one shared vertex and controlling the information revealed by the sampled lists allows many overlap tests at once. See the [repeated-hit argument](notes/lemmas/two-hit.md) and [original comparison with Ma and Yang](../off-diagonal/README.md#priority-and-independent-discovery).

For each fixed $\beta<1/2$ with $\beta>0$, the [released result](../off-diagonal/README.md#growing-cliques-and-the-exponential-saving) holds simultaneously for $1\le m\le t^\beta$,
$$
 R(m+2,t)\le\left\lceil
 \frac{t^{m+1}\exp[-4(m-100L^2)_+/(5L)]}
 {m!\prod_{i=1}^m(L-(1+5/i)\log(iL))}
 \right\rceil .
$$
The extra exponential saving is measured against this same product with the exponential removed. For $m=o(L/\ell)$ expansion gives $(1+o(1))s_m$. At five a separate explicit bound is $s_3(1+((13/3)\ell+1000)/L)$ for $t\ge\exp(\exp(5000))$.

## Fixed-row corrections

The [signed book estimate](notes/lemmas/book-signed.md#consequence-for-the-fixed-clique-rows) gives, for fixed $m\ge2$ and $\mathcal H_m=\sum_{i\le m}1/i$,
$$
 R(m+2,t)\le s_m\left(1+(m-\mathcal H_m)\frac{\ell}{L}+O_m(1/L)\right).
$$
A book consists of an edge and the triangles on that edge. Control the survival of pairs of pages during early deletion. At the switch use a potential paying for a cover of the remaining triangles. The signed change lets a decline in the cover pay for part of the degree loss. For mean degree $U$ near the ceiling $D$, move the switch back by $\log(1+(1-U/D)\log U)+O_m(1)$. The extra reward available at lower mean pays for this shift. The resulting divisor is $\log D-O_m(1)$. Its expansion contributes $(m-1)\ell/(mL)$ at step $m$, giving the harmonic correction.

The [higher-row draft](notes/lemmas/round-higher.md) improves the divisor for every fixed $m\ge3$, assuming only a preceding ceiling $D\sim s_{m-1}$,
$$
 R(m+2,t)\le\frac{tD}{\log D-C_{\rm S}-o_m(1)},\qquad C_{\rm S}<.85 .
$$
Here $C_{\rm S}$ comes from Shearer's triangle-free degree recurrence. The extra steps are to exclude a linear population of almost identical neighborhoods by the contact estimates, use the [population count](notes/lemmas/near-copy-count.md) in the two-page calculation, and obtain $\sum_{xy\in E}|N(x)\cap N(y)|^2=o(nU^2)$ at the transfer stage. This permits a growing weight on the triangle cover and a cheap triangle-free finish. An additive input constant at four still propagates. Neither correction reduces the leading factorial coefficient.

## Which baseline survives growing rows?

Set $b_0=L$, $b_{i+1}=b_i+L-\log b_i$. The ideal order is $e^{b_m}$. The existing project gives log error $o(m/L^a)$ for each fixed integer $a\ge0$ on fixed power intervals strictly inside $(0,1/2)$, and polynomial accuracy below exponent $1/3$. The remainder of this chapter describes subsequent drafts.

* For $m\ell/L\to\lambda<\infty$, [expanding the recurrence](notes/lemmas/small-row-profile.md) gives an upper multiplier $\exp(2\lambda+o(1))$ relative to $s_m$. The two terms are $m\ell/L$ and $\log(m!)/L$.
* The [constant terminal cost](notes/lemmas/constant-profile.md) gives $R\le(1+o(1))e^{b_m}$ for $m=t^{o(1)}$. To see why an absolute local cost is enough, replacing a height $H$ by $H-C$ in a divisor costs $O(1/H)$ in log order. Heights along the induction are comparable to $iL$ in the ranges used here. Summing costs $O(\log(m+1)/L)$.
* The [new bounded multiplier](notes/lemmas/round-bounded.md#a-second-signed-continuation-reaches-the-full-power) claims that same log error for $m\le t^{.467}/L$. In particular it covers the integer part of $t^{7/15}$ eventually.
* The [wider polynomial estimate](notes/lemmas/round-private.md#a-second-use-of-the-larger-ranks) gives $R\le e^{b_m}t^{O(1)}$ through $m=O(t^{9/19}/L^{20/19})$. This wider interval has a weaker guarantee on the order.

## Shared machinery and the polynomial estimate

In a single induction step let $H$ be the input log height, $p=H/t$, $A=t/H^2$. The [weighted process](notes/lemmas/shared-clock.md) starts with remaining height $u=H$. A selection costs about $q\sim p$ in height. The reference order at $u$ is $n=N_0 e^{u-H}$. Monitor actual mass relative to $n$, degrees, and normalized clique densities through several ranks. Tests include hypothetical continuations on common neighborhoods, called links, so that they still apply when the next link is chosen from the observed graph.

In the [private observation argument](notes/lemmas/private-column-clock.md) the endpoints used to predict common neighbors are kept hidden. Only the observations of the columns enter the public history. Conditional prediction error is controlled by information charged to the hidden labels. Revealing those labels would invalidate the density tests on the posterior laws. For the general two-table version see [Chapter 6](structure.md#information-and-overlap).

The [extra ranks](notes/lemmas/round-private.md) for each interval $h/2<u\le h$ are $s=\lfloor h/(AL^2)\rfloor$. Start monitoring them at the beginning of the experiment. Allow a log slack $O(sL/A)$ on the common-neighbor bound $Nq^s$. The exceptional probability decays exponentially in $sL/A$, enough to cover the public descriptions. Restart the independence argument inside small sets with these same ranks to get a lower density test too. Compare the expected deficits before and after refining the predictor. This uses their signs before averaging.

The resulting information scale and cutoff are
$$
 I_*=\frac{L^{5/2}}{A^{3/2}\sqrt H},\qquad
 T_*=\min(t^{.48},A^3/I_*),\qquad
 H/T_*=\max(Ht^{-.48},L^{5/2}H^{19/2}/t^{9/2}).
$$
For the exact row sum put $L'=L-\ell$, $a=(3L-12\ell)/(7L')$ and $J_a(x)=0$ for $x\le a$, otherwise $J_a(x)=x-a+(1-x)\log((1-x)/(1-a))$. The result through $m\le t^{.474}$ is
$$
 \log R\le b_m+\tfrac74 L' J_a(\log(m+1)/L')
 +O\left(\frac{\log(m+1)}L+\frac{L^{11}m^{19/2}}{t^{9/2}}\right).
$$
The last term is $O(L)$ at the stated polynomial endpoint. The $J_a$ term is also $O(L)$ there. It prevents this argument alone from giving the bounded multiplier.

## Two successive continuations for the bounded multiplier

The [second draft](notes/lemmas/round-bounded.md) changes the selection rule. Write $w_x$ for vertex weights, $N=\sum w_x$, $\mu_x=w_x/N$, $R_w=\sum\mu_xw_x$, $y=N/n$. Divide closed weighted degrees by $qN$ to get $d_x^*$. Trim whenever
$$
 d_x^*\ge 1+(1.55-(R_w+w_x)/2)/u .
$$
Otherwise select according to $\mu$, delete the closed neighborhood and multiply each survivor's weight by
$$
 \frac{1-q-q(w_x-\mathbf1_{y<1})/(2u)}{1-qd_x^*}.
$$
The denominator cancels the survival probability. A quadratic weight term in the potential cancels the degree contribution in the numerator's correction. Track the remaining signed clique terms through rank six. Apply the signed argument inside a link and then inside a second link to pay for the negative edge and triangle terms. A linear term in $y$ absorbs the error singular at small $y$.

The final interval uses $t^{.463}\le H\le t^{.467}$, $K=t^{.070}$, $D_*=t^{.0355}$, $B=t^{.003}$ and $\lambda=quD_*$. At $u=H$, $\lambda^3K\le t^{-.0215}$ and $K/D_*^2=t^{-.001}$. These are the small quantities needed after the second continuation. The stronger condition $\lambda K=o(1)$ used earlier would fail. The stopping and summation estimates in [equations (19)–(23)](notes/lemmas/round-bounded.md#a-second-signed-continuation-reaches-the-full-power) are essential here. Both new endpoints depend on the enlarged experiment and its adaptive tests. They deserve a joint review.
