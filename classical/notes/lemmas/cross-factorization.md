# Factorization norms of additive approximations

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Simultaneous mass test](../targets/spectral-mass-round2.md) ·
[Gaussian pivot](gaussian-pivot.md) ·
[First mass test](../targets/growing-divisor-rank.md)

**Mathematical draft outside Lean.** These are necessary conditions
on a counterexample to a growing Ramsey divisor. They use the
same residual law as the simultaneous mass test. They do not
exclude every possible residual graph.

## Statement

Fix $0<\varepsilon\le3/10$, $k^{6/5+\varepsilon}\le t\le k^{3/2}$,
$P\to\infty$, $P\le c_\varepsilon\log k$ for sufficiently small
$c_\varepsilon>0$. Suppose
$$
 R(k,t)>\left\lceil\binom{t+k-2}{k-1}P^{-(k-1)}\right\rceil .
$$
Take the first failing row $t^{1/3}<j\le k$ and the residual
probability law $\mu$ of the [simultaneous mass test](../targets/spectral-mass-round2.md#statement).
Write
$$
 J=Pj,\quad q=J/t,\quad R=\log(1/q),\quad
 \theta=10^{-6}/J,\quad C=e^{10^8P},\quad
 D=\lfloor c tR/P^2\rfloor,\quad L=\frac{\sqrt{JR}}{\log(2C)} .
$$
Here $c>0$ is the small constant of that test and
$C\le\min(k^{\varepsilon/10},q^{-1/20})$. Let $A$ be closed
adjacency and $T=A/q$. All operators act on $L^2(\mu)$.
For a real kernel $W$ let $\|W\|_*$ be the sum of its singular
values in this law and put
$$
 \gamma_2(W)=\inf_{W_{xi}=\langle u_x,v_i\rangle}
       \max_x\|u_x\|_2\,\max_i\|v_i\|_2 .
$$
We consider all $W$ satisfying $\|T-W\|_{\rm op}\le\theta$,
without a symmetry hypothesis.

For $F\in\{1,C\}$ set
$$
 L_F=L/\sqrt F,\qquad
 V_F=\min\left\{
 \left(\frac{D}{tq^3 L_F}\right)^{1/3},
 \left(\frac{1}{\sqrt{t C}\,q^3}\right)^{1/2}\right\}.
$$
If $W\ge-1/(2q)$ on nonedges, then simultaneously
$$
 \boxed{\gamma_2(W)\gtrsim_\varepsilon L V_1,\qquad
             \|W\|_*\gtrsim_\varepsilon L_C V_C.}                 \tag{1}
$$
In particular this applies to every nonnegative approximation.
For $t\ge k^{4/3+\eta}$, fixed $\eta>0$, the same conclusion
holds for **every signed approximation** on replacing each $V_F$ by
$$
 V_F^{\rm s}=\min\left\{
 \left(\frac{D}{tq^2 L_F}\right)^{1/2},
 \frac{1}{\sqrt{t C}\,q^2}\right\}.                            \tag{2}
$$
For (2) take $c_\varepsilon$ sufficiently small also in terms of
$\eta$, and allow constants to depend on both parameters.

For instance at $t\sim k^{7/5}$, taking $\varepsilon=19/100$,
(1) gives
$$
 \gamma_2(W)\gtrsim \frac{k^{11/15}(\log k)^{2/3}}{P^2},
 \qquad
 \|W\|_*\gtrsim \frac{k^{11/15}(\log k)^{2/3}}{P^2 C^{1/3}} .
$$
Indeed the first terms in $L_F V_F$ are of order
$tR^{2/3}/(P^2 j^{2/3} F^{1/3})$. The second terms are of order
$t^{5/4}\sqrt R/(P^2 j C^{1/4}\sqrt F)$, larger even at $j=k$
since $C\le k^{1/50}$. For $P=o(\log k)$ the signed test gives
both norms at least $k^{3/5-o(1)}$ at that power.
The previous nonnegative height bound
$U=(\sqrt D/(tq^3))^{2/5}$ gives $k^{1/5+o(1)}$ at $j=k$
for the height and hence for $\gamma_2$. Even $LU$ gives only
$k^{7/10+o(1)}$ there. The new conclusion controls factorization
cost. For a positive semidefinite model this also controls
the height, since a Gram factorization gives
$\gamma_2(W)=\max_x W_{xx}$ and $\|W\|_*=\int W_{xx}\,d\mu(x)$.

There is an intrinsic spectral consequence of (2). For the
compression $T_c$ of $T$ off constants,
$$
 \sum_{\lambda_a(T_c)>\theta}\lambda_a(T_c)
       \gtrsim_{\varepsilon,\eta} L_C V_C^{\rm s}.
$$
Indeed add $T-T_c$ to the truncation of $T_c$ above $\theta$.
The spectral floor $T_c\ge-\theta I$ makes this an admissible
signed approximation, and $T-T_c$ has nuclear norm $O(1)$ by
its rank at most two and the degree bound. This gives
$k^{3/5-o(1)}$ at $t\sim k^{7/5}$ and $P=o(\log k)$.
At $j=k$ the count $D$ at cutoff $\theta$ alone would only
force a sum of order $D\theta=k^{2/5+o(1)}$.

## Proof flow and inputs

Use the diffuse estimate to test a column sent with Gaussian
noise. Large decoded values on edges are expensive unless the
whole kernel has large squared mass. Pair the approximation error
with the model to control that mass, then bound the next eigenvalue
by the **sum** of the leading singular values. The simultaneous
mass test excludes the resulting small edge moment, subject to
the stated control of negative values on nonedges. The signed
version pays the entire squared mass for those values.

We recall the three inputs. Both degrees of $A$ are at most $2q$.
For every probability law $\xi\le e^{10J}\mu$,
$$
 \mu\{i:\textstyle\int A_{xi}\,d\xi(x)>Cq\}\le e^{-J}.           \tag{3}
$$
Also $\iint T\,d\xi\,d\xi'\le C$ for any two such laws by the
[two-law estimate](../targets/growing-divisor-rank.md#the-law-and-rank-test).
Let $s>\theta$ be the $(D+1)$st largest eigenvalue of $T$
compressed off constants. By [the simultaneous test with $b_i=1$](../targets/spectral-mass-round2.md#statement),
if $\|T-W\|_{\rm HS}^2\le4/q$ then
$$
 M:=\iint A W^2+\iint(1-A)(-W-1/(2q))_+^2
 \gtrsim\min\{1/(tq^2s),\,1/(\sqrt{t C}\,q^2)\}.              \tag{4}
$$
Unmarked integrations below use $\mu$ on each variable. Squares
inside integrals are entrywise.

## Two ways to choose the factorization

Use a factorization $W_{xi}=\langle u_x,v_i\rangle$ and write
$a_x=\|u_x\|$, $b_i=\|v_i\|$. For $F=1$ we may use any such
factorization with $\Gamma=\max a_x\max b_i$. For $F=C$ take a
singular value decomposition in the weighted law and split the
singular values equally between the two factors by square roots.
Then $\Gamma=\|W\|_*=\int a^2=\int b^2$. In either case
$$
 \|W\|_*\le\left(\int a^2\int b^2\right)^{1/2}\le\Gamma,\qquad
 D(s-\theta)\le\Gamma.                                        \tag{5}
$$
The first inequality is the Hilbert-Schmidt product bound.
For the second, sum the diagonal pairings of $W$ with the first
$D$ orthonormal eigenfunctions of the compression. Each pairing
is at least $s-\theta$, and the sum is bounded by the nuclear norm.
In particular $\Gamma>0$.

Put $B^2=\iint A W^2/q$. The same duality and Cauchy-Schwarz give
$$
 \|W\|_{\rm HS}^2\le\iint T W+\theta\Gamma
       \le \sqrt2 B+\theta\Gamma .                            \tag{6}
$$
For the rest of the proof let $V=V_F$ or $V_F^{\rm s}$ according
to the case. Suppose $\Gamma\le\alpha L_F V$ for a sufficiently
small fixed $\alpha>0$. Uniformly over these scales,
$$
 V\ge k^\beta,\qquad qV=o(1),\qquad \theta L_F=o(qV)             \tag{7}
$$
for some fixed $\beta>0$, and we can take $C\le V^{1/10}$.
Indeed $R\asymp\log k$, $J\ge k^{2/5}$ and
$D/(tL_F)\asymp\sqrt{RF}/(P\sqrt J)$. For (1) the two candidates
for $V$ are at least $k^{1/30+\varepsilon-o(1)}$ and
$k^{5\varepsilon/4-o(1)}C^{-1/4}$ respectively by $j\le k$.
For (2) they are at least $k^{1/12+\eta-o(1)}$ and
$k^{3\eta/2-o(1)}C^{-1/2}$. The first candidate gives $qV=o(1)$
in either case. For the final comparison $\theta L_F=O(\sqrt{R/J})$,
whereas the two candidates for $qV$ in (1) are
$(D/(t L_F))^{1/3}$ and $t^{1/4}/(\sqrt J C^{1/4})$.
In (2) they are $(D/(t L_F))^{1/2}$ and $\sqrt{t/C}/J$,
and $t/J=1/q$. This proves (7).

## Gaussian report with variable row and column sizes

First discard from the **report** any rows with
$a_x^2>e^{J/10}\int a^2$ and any columns with
$b_i^2>e^{J/10}\int b^2$. For $F=1$ omit this step. Denote
the retained rectangle by $E$. The integral of $W^2$ off $E$
is at most $2\theta\Gamma+e^{-\Omega(J)}$. For example on a
discarded row set $S$ use
$$
 \|\mathbf1_S W\|_{\rm HS}^2
 \le \theta\Gamma+
     (2\mu(S)/q)^{1/2}\|\mathbf1_S W\|_{\rm HS}
$$
as in (6), with $\mu(S)\le e^{-J/10}$, and use
$\|W\|_{\rm HS}\le\Gamma=J^{O(1)}$. The column version follows
by transposition. This cost is $o(qV^2)$ by (7).

On $E$ put $m_{xi}=a_x b_i/\Gamma$, and take $m=0$ elsewhere.
We have
$$
 \iint m^2\le1,\qquad \iint A m^2\le 2Fq .                    \tag{8}
$$
For $F=1$ this follows from $m\le1$. For $F=C$ the two factors
of $m^2$ are subprobability densities bounded by $e^{J/10}$.
Add the missing mass as constant density on each side and use
the two-law estimate.

Given a pivot $i$, transmit $v_i/b_i$ plus independent centered
Gaussian noise with covariance $16I/J$. Use zero input for
a discarded column or $b_i=0$. Relative to centered noise with
an independent pivot the likelihood second moment is at most
$e^{J/16}$. At row $x$ take the inner product of the report
with $u_x/\sqrt{\int a^2}$, using zero for discarded rows.
Apply the function
$$
  z\longmapsto (|z|-l\sigma_x)_+^2,\qquad
  l=\sqrt{\tfrac12\log V},\qquad
  \sigma_x=4a_x/\sqrt{J\int a^2}
$$
on the retained rows. For $F=1$ use $\max a_x$ throughout in
place of $\sqrt{\int a^2}$. The resulting density is determined by
the report alone.

For clarity, cap that density at $e^{J/2}$. If its integral is
at least $e^{-J}$, normalize it and apply (3) under the reference
law. Otherwise its pairing with $A_i$ is at most $e^{-J}$.
Cauchy-Schwarz transfers the reference failure probability
$e^{-J}$ to at most $e^{-15J/32}$ for the true joint law.
The density has integrated second moment $O(e^{J/5})$ uniformly
in $i$, even before capping, by the scalar Gaussian fourth moment
and the row cutoff. Hence the failure costs at most
$O(e^{J/10-15J/64})$ in expectation and uncapping costs
$O(e^{-3J/10})$. Multiply the comparison at each pivot by
$b_i^2\int a^2$ on retained columns, zero elsewhere, using
$(\max a_x)^2$ in place of $\int a^2$ for $F=1$.
This multiplier is at most $\Gamma^2e^{J/10}$, so the errors
remain exponentially small. No bound on the Gaussian dimension
is needed.

Writing $\sigma=4\Gamma/\sqrt J$, $G$ standard normal and
$g_m(z)=\mathbb E(|z+\sigma m G|-l\sigma m)_+^2$, we obtain
$$
 \iint_E A g_m(W)
 \le Cq\iint_E g_m(W)+e^{-\Omega(J)}.                         \tag{9}
$$
Here $m$ denotes the entry $m_{xi}$. The scaling by $b_i^2$
comes **after** the diffuse test, so the normalized density
in that test is independent of the pivot under the reference law.

## Testing the squared excess

Let $p=\Pr(G>l)\asymp V^{-1/4}/\sqrt{\log V}$.
Integrating $\Pr(G>l+y)\le p e^{-ly}$ gives
$g_m(0)\le4\sigma^2m^2p/l^2$. Since $g_m$ is even with derivative
of Lipschitz constant two,
$$
 g_m(z)\le g_m(0)+z^2.
$$
Fix a small $\delta>0$. For $|z|\ge\delta V m/\sqrt F$ and
$m>0$, using the tail in the direction of $z$ gives
$$
 g_m(z)\ge\frac{z^2}4
  \Pr\left(G>l-\frac{\delta V}{2\sigma\sqrt F}\right)
 \ge\frac{z^2}4 p(2C)^2 .
$$
Indeed shifting the Gaussian integral by $h$ increases the tail
at $l$ by a factor at least $\exp(l\min(l,h)/2)$ for $h\ge0$.
Here $l^2/2=(\log V)/4$ and
$l\delta V/(4\sigma\sqrt F)\gtrsim_{\varepsilon,\eta}
\delta\log(2C)/\alpha$. Use $C\le V^{1/10}$ and take $\alpha$
small after $\delta$. Entries with $m=0$ on $E$ have $W=0$.

The small entries on edges contribute at most $2\delta^2 qV^2$
by (8). Combine the other entries in (9) with (6), including the
discarded rectangle cost, to get
$$
 B^2\le 2\delta^2 V^2+o(V^2)
     +O\left(\frac{\sigma^2}{Cl^2}+
             \frac{B+\theta\Gamma}{Cp}\right).
$$
Now $\sigma/l=O_{\varepsilon,\eta}(\alpha V)$,
$1/p=o(V)$ and $\theta\Gamma=o(V)$. Absorb the linear term
in $B$ by the quadratic inequality. Taking $\alpha$ sufficiently
small gives
$$
 B=O(\delta V),\qquad \|W\|_{\rm HS}^2=O(\delta V).             \tag{10}
$$

## Applying the residual test

Since $\|T\|_{\rm HS}^2\le2/q$ and $qV=o(1)$, (10) gives
$\|T-W\|_{\rm HS}^2\le4/q$. Put $Z=qV^2$ for (1) and $Z=V$
for (2). In the first case $M=qB^2$ by the assumed floor.
In the second $M\le\|W\|_{\rm HS}^2$. Thus $M=O(\delta Z)$
in both cases. But the definitions of $V$ give
$$
 \sqrt{t C}\,q^2 Z\le1,\qquad
 t q^2 s Z\le t q^2\theta Z+
     \alpha\,\frac{t q^2 L_F V Z}{D}\le o(1)+\alpha
$$
by (5), $tq=J$ and $qV=o(1)$. This contradicts (4) for small
fixed $\delta$. The argument for $F=1$ applies to every choice
of factors, giving the infimum bound. The argument for $F=C$
uses only the singular value decomposition, proving the second
bound at the very same residual law.
