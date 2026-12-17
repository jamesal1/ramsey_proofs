# Passing the fourth-power estimate through the square transition

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Local bound](fourth-power-transfer.md) · [Sampling](spine-profile.md#keeping-a-divisor-close-to-the-final-ideal-height) · [Cycle stopping](../targets/square-direct.md)

**Mathematical draft outside Lean.** For ordinary cliques put
$L=\log t$, $m=k-2$, $M=\lfloor a\sqrt{t/L^3}\rfloor$ for a fixed
sufficiently small $a>0$, and let $H_i$ be the explicit row heights
of the local bound. Write $X=b_{M-1}$ and take
$$
 D^\#=X-C\sqrt M/L^{3/2}
$$
for a sufficiently large constant $C$. For $m\ge M$ one may
continue with $e^{H_M}(t/D^\#)^{m-M}$, rounded up. For
$t=k^{\beta+o(1)}$, fixed $3/2<\beta\le2$, including the full
transition with $m/M$ bounded, the stronger order is
$$
 R(k,t)\le\left\lceil Z_m^\#\right\rceil,\qquad
 Z_m^\#=e^{H_M}\prod_{j=M+3}^k
       \frac{t}{\max\{D^\#,j\widehat P_j\}},
$$
where $\widehat P_j$ is (1) of the cycle stopping note.
The proof first uses a sharper starting height and frozen divisor,
then switches once to the new cycle divisor. The maximum applies
also within the interval where the choice of branch has changed.

## Proof

All initial divisors are at most $X$, since $H_i-b_i$ is
increasing. For a frozen step let $U$ denote the preceding
unrounded order. In an avoiding graph of order $\lceil tU/D^\#\rceil$,
a clique of $s+1$ vertices has common neighborhood smaller than
$U(X/t)^s$ for $2(s+1)L\le H_*=X+1$. These ranks leave at least two
spine vertices. As $H_M\ge b_M>H_*$, sample
$\lceil te^{H_*}/(D^\#+1)\rceil$ vertices. Conditional on retaining
the roots, the mean size of each such link is at most
$(1-1/(3X))e^{H_*}(H_*/t)^s$, by the same sampling ratio as in
the translated recurrence. The cap without slack exceeds $e^{H_*/2}$
and the root count has logarithm $O(H_*^2)$, so hypergeometric tails
give a sample meeting all caps.

Now $H_*\sim ML/2$ and $A=t/H_*^2\asymp L$ with $A\ge C_0 L$.
Use the [combined version](fourth-power-transfer.md#combining-with-a-variance-test)
both for the heights $H_i$ and for the local test (2).
Here $T_*\asymp\sqrt M L^{5/2}$ since $I_0\asymp\sqrt{L/M}$
and the cap $t^{.48}$ is inactive. Hence
$H_*/T_*=O(\sqrt M/L^{3/2})$, and the mixed term and the
logarithms are smaller. This gives
$X-D^\#=O(\sqrt M/L^{3/2})$ with implied constant independent of $C$,
a contradiction for large $C$.

For active steps $j\widehat P_j$ is increasing and first crosses
$D^\#$ at $(4+o(1))M$. The row proof in
[the cycle calculation](../targets/square-direct.md#row-inputs)
uses only $t\le j^3$, $P_j^0\asymp_\beta L$, the preceding degree
cap and a lower order bound. The latter holds since
$H_M\ge M\log(t/X)$ and every preceding divisor is at most
$2j\widehat P_j$ on an active step. Thus it applies also when
$m/M$ is bounded. The condition $M=o(k)$ in that note is used
to evaluate the gain from summing over almost all rows.

## Comparison at the two switches

Compare to the explicit $Z_m^*$ of the translated recurrence,
with the same $a,C_0$ and the clique choice $x_2=b_2+O(\ell/L)$,
$\ell=\log L$. Write $C_2,C_3>0$ for its constants in (3) and
(4). Its starting height exceeds $H_M$ by
$(C_2a^8+o(1))M/L^3$ by substitution in (3), since
$L^9M^9/t^4\sim a^8 M/L^3$ and $H_M-b_M=O(\sqrt M/L^{5/2})$.
Its initial iterate differs from $b_{M-1}$ at that index by
$O(\ell/L)$ by contraction, so the log gain on a row where both
freeze is $(2C_3+o(1))/L^3$. Both new choices of divisor dominate
their old counterparts eventually. Thus for $m/M\to z\in[1,4)$,
$$
 \log(Z_m^*/Z_m^\#)
  =\left(C_2a^8+2C_3(z-1)+o(1)\right)M/L^3 .
$$
At $z=4$ this still gives a lower bound with the displayed
coefficient, by retaining the rows through $(4-o(1))M$ on which
both freeze. There can be an additional gain from the switching rows.
For $4<z\le\infty$ one gets
$$
 \log(Z_m^*/Z_m^\#)=
 \left[\left(1-\frac4z\right)
 \frac{2\log 2+\tfrac12\log\beta}{\beta-3/2}+o(1)\right]
 \frac{k}{\log k}.
$$
Indeed on a positive proportion of active rows with $j/k$ bounded
away from zero the summand is as in (2) of the cycle note.
For finite $z$ one has $\beta=2$ and the $o(M)$ rows where only
one product is active contribute $o(M/L)$ by the uniform
$O(1/L)$ log gain per row. For infinite $z$ discard the first
$\epsilon k$ rows at cost $O_\beta(\epsilon k/L)$, then send
$\epsilon$ to zero. Both comparisons hold at fixed proof constants.
The leading coefficient of the effective divisor is unchanged.
