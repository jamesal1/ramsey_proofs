# Recombining the posterior endpoints of an edge

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Projective operator bound](cross-projective.md) · [Crossed probes](cross-transcript.md) · [Information identity](terminal-edge-information.md)

**Mathematical draft outside Lean.** A spectral condition separates the
two models in this round. On the projective lists it guarantees retention
of edge information even when both probes can use both labels.

## Shared observations after private messages

Take finite endpoint laws $\mu,\nu$ and a pair law with density
$0\le T\le M$ relative to $\mu\otimes\nu$. Its marginals need not
equal the reference laws. Suppose
$\|T-1\|_{L^2(\nu)\to L^2(\mu)}\le\lambda$.
Given $(X,Y)$ sample independent private labels $Z,W$ with
likelihood bounds
$$
 P(z\mid x)\le e^{h_1}\rho(z),\qquad
 P(w\mid y)\le e^{h_2}\tau(w)
$$
for probability references $\rho,\tau$. Append any finite public transcript
$S$ satisfying $P(s\mid x,y,z,w)\le e^b\pi_{zw}(s)$ for probability
references depending on both labels. Set $F=(Z,W,S)$ and draw the
two endpoints independently from their separate posteriors given $F$.
Then
$$
 \boxed{\mathbb E\left|\int T\,dP_{X|F}\,dP_{Y|F}-1\right|
     \le\lambda M\exp\{(h_1+h_2)/2+b\}.}                     \tag{1}
$$
The same upper bound holds on
$I(X;Y\mid Z,W)-I(X;Y\mid F)$, with natural logs.

Indeed write $p_F=dP_{X|F}/d\mu$. Then
$$
 \mathbb E\|p_F\|_2^2\le\mathbb E\|p_F\|_\infty
  =\sum_{z,w,s}\max_{x:\mu(x)>0} \frac{P(X=x,z,w,s)}{\mu(x)}
  \le M e^{h_1+b}.
$$
For the last inequality bound the first label and public message
by their reference likelihoods, then integrate the **actual** second
label against $\nu$ after bounding $T$ by $M$. This is why the
cost $h_2$ is absent on this side. Interchanging the endpoints and
using Cauchy-Schwarz in the history gives (1). The information claim
uses [the terminal edge inequality](terminal-edge-information.md#a-general-information-inequality)
at unit mass and $\log z\le z-1$. It controls the signed loss, since
a joint observation can also increase conditional information.
Sequential observations use the sum of their conditional likelihood
budgets by multiplying references along the transcript.

## Application to the growing lists

Take the normalized thinned examples in
[the projective calculation](cross-projective.md#two-normalized-examples)
and any weighted restriction of mass $B\ge N^{.51}$ there. Use its
normalized mass law on both sides. Normalize adjacency by its
actual mean density on this restriction to obtain $T$, so the
edge law has mass one. By (1) of the projective calculation that
density differs from the nominal $\theta\pi$ by at most
$N^{1/2+o(1)}/B$, a negligible fraction since $\theta\pi=t^{-O(1)}$
and $t=N^{o(1)}$. Hence $\lambda\le N^{1/2+o(1)}/B$, $M=N^{o(1)}$.
With $u\le\log B+o(\log N)$, $h_i\le u/100$, $b=o(\log N)$, (1)
bounds the mean absolute discrepancy and the signed information loss by
$$
 N^{1/2+o(1)}B^{-.99}\le N^{-.0049+o(1)} .
$$
For example the usual observations with factors in $[1/2,t^{O(1)}]$
normalized by their product integral have cost $O(\log t)$ each.
The bound therefore permits $o(\log N/\log t)$ observations, including
the length $\lceil\sqrt{u/e}\rceil$ when $e\gg L^{3/2}/\sqrt u$,
$L=\log t$. The result applies to the full edge law. Conditioning on
a rare selected subset of edges would require new estimates.

In contrast, the [crossed example](cross-transcript.md) has a public
transcript losing almost all edge information with much smaller
budgets. In that example (1) forces $\lambda\ge\exp(-O(u^{1/4}+L^2))$
since recombination raises the edge probability to $1-o(1)$,
$M$ is reciprocal mean density, $h_i=O(u^{1/4})$, and $b=O(L^2)$.
The one-law tests alone do not give the requisite mixing rate.
Neither model meets the global independence budget. No general
improvement to the $7/15$ exponent follows.
