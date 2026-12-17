# A smaller logarithmic threshold for sparse Ramsey bounds

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Proof flow · [Terminal information](terminal-edge-information.md) · [Earlier divisor](short-clique-divisor.md) · [Inventory](../../README.md)

**Mathematical draft for review.** Write $Q(k,t)=\binom{t+k-2}{k-1}$,
$B=1-1/e$, and let $a>1$ solve $1.5a+e^{-a}=e$. Put
$$
 \theta=\frac{a}{2(a+1)}= .314061354\ldots,\qquad
 Y_j=\frac{t}{j^{3/2}\sqrt{\log t}},\quad A_j=\log Y_j .
$$
All statements are eventual as $k\to\infty$. The changes are
logarithmic. The polynomial powers are unchanged.

1. For each fixed $d>0$, some $K_d$ suffices for
   $t\ge K_d k^{3/2}\sqrt{\log k}$ to imply
   $R(k,t)\le Q(k,t)B^k e^{-dk}$.
2. For absolute $K,c>0$ and $t\ge K k(k\log k)^\theta$,
   $$
   R(k,t)\le Q(k,t) B^k\exp\left[-c\min\left\{
    k,\frac{t^a}{k^{3a/2-1}(\log k)^{a/2}}\right\}\right].
   $$
3. For $Y_k\to\infty$ and a sufficiently large absolute $C_0$, set
   $$
    P_j=\tfrac12(A_j-\tfrac72\log A_j-C_0).
   $$
   Then $R(k,t)\le \lceil Q(k,t)P_k^{-(k-2)}\rceil$, with exponent
   $k-1$ for $t\le k^3$ and also for each fixed higher polynomial
   power. The book and join products admit the same change.

At $t\sim k^{3/2}(\log k)^\gamma$ with fixed $\gamma>1/2$ this
gives divisor $((\gamma-1/2)/2+o(1))\log\log k$. In particular at
$\gamma=1$ the divisor grows like $\frac14\log\log k$ where the
[previous estimate](short-clique-divisor.md) did not give a
diverging divisor. At $t\sim k^\beta$ for fixed $\beta>3/2$
the first two terms remain
$(\beta-1.5)(\log k)/2-2\log\log k$.

## Fixed exponential savings and transfer

Use the [separate binomial argument](compensated-drift.md#a-separate-derivation-of-the-starting-estimate)
for $K_d k^{3/2}\sqrt{\log k}\le t\le k^3$, with $d$ increased by
one to absorb rounding. Its inputs are unchanged. Indeed $k^2/t\le
\sqrt k$, $t/k\to\infty$, $q=P_0 k/t$ for a fixed constant $P_0$
depending on the saving, and $qt=P_0 k$. Thus the squared-mass
bound and diffuse constant $C$ are still fixed after choosing $d$,
uniformly for $K_d\ge1$.

At a trimmed state use the [exact survivor series](sparse-survivors.md#exact-normalization)
with the [new edge estimate (4)](terminal-edge-information.md#sparse-tables-and-diffuse-tests)
for every pair of component tables. Its geometric parameter $Cq$
tends to zero. The predictors work simultaneously against every
partner, so the normalized positive correlation is
$O_C(\sqrt{\log k/k})$. The second moment remains at most $1+3q$.
Thus total drift relative to $q$ is
$$
 O_C(t q^2\sqrt{\log k/k})
 =O_C(P_0^2 k^{3/2}\sqrt{\log k}/t).
$$
Choose $K_d$ after $C,P_0$ to make this less than $.1$. The
[squared-mass proof](compensated-drift.md#paying-for-the-concentration-of-weights)
now closes. Above $k^3$ the half product suffices.

Apply the [sparse transfer](sparse-threshold.md#what-input-would-suffice-for-a-smaller-power)
with $\sigma=3/2,\lambda=1/2$. Its power is
$(1.5a+1)/(a+1)=1+\theta$ and its log power is $\theta$.
The same [shift-three comparison](cross-density.md#smaller-loss-on-the-sparse-side)
holds with $S(k)=K_{.003} k^{3/2}\sqrt{\log k}$ in the definition
of $u=.001(t/S(k))^a$. The comparison at $k-1$ uses only
monotonicity of the log factor and $S(k)/S(k-1)\to1$.
The comparison at smaller $t$ uses the same exponent $a$.
Thus for $250k<t<S(k)$ the transition estimate is
$$
 \log(R/Q)\le k\log B+2.5 k^2/t-k(u+100u^2)+O(\log k).
$$

## Growing divisor and products

Use the [row argument with varying slack](short-clique-divisor.md#a-row-with-a-varying-error-budget)
with $P\le P_j$ as updated here. All size estimates use only
$P\to\infty$, $P\le3\log(t/j)/8$ and $t\le j^3$ at active rows.
In its notation $u_v=Pv/t$, $C_v=C_2 P^2e^{2u_v}$ and
$\eta_v=e^{2(u_v-P)}/10$. We now have
$$
 P^{7/2}e^{2P}/Y_j\le 2^{-7/2} e^{-C_0},\qquad
 C_v q/\eta_v=O(P^3e^{2P}/(Y_j\sqrt{j\log t}))=o(1).
$$
The edge estimate (4) applies with $\log C_v=O(P)$.
Therefore the drift per step relative to $q$ is at most
$$
 O(q^2 C_v\sqrt{P\log j/j})
 \le O\left(\frac{P^{9/2}e^{2u_v}}{tY_j}\right).
$$
Divide by $\eta_{v+1}-\eta_v\ge 2P\eta_v/t$ and choose $C_0$
large. This is exactly the required payment. At the seed,
$P_k\le .5\log t$ still holds, and $P_j$ decreases in $j$
with logarithmic derivative $O(1/A_j)$. Thus the same
[seed, products and multipliers](short-clique-divisor.md#seed-and-induction)
apply, including arbitrary joins with a fixed sampling parameter.
Keep the stronger half product whenever available.

## Auxiliary colors with a decreasing weight

Assume $t\le k^3$, $A=A_k\to\infty$, auxiliary targets $s_i\ge3$
with $u_i=s_i-2$ and $f=\sum u_i=o(kA/\log t)$. Use
$k/\sqrt A\le j_0=o(k)$ with $f\log t=o(j_0 A)$ as in the
auxiliary decrement proof.
Then
$$
 R(k,s_1,\ldots,s_m,t)\le
 \left\lceil Q(k,t)t^f\binom f{u_1,\ldots,u_m}
 \left(\frac{2+o(1)}A\right)^{k-j_0}\right\rceil .
$$
Only the leading term of the divisor is asserted here.

Fix $0<\epsilon<.1$, freeze $P=A/(2+\epsilon)$,
$\omega=\epsilon/100$, and put
$$
 D=\frac{\log k}{A},\qquad
 J=\min(A,\exp\sqrt{k/(1+f)}),\qquad K=J^2 e^{2D}.
$$
We have $J\to\infty$, $K=k^{o(1)}$, $f\log K=o(k)$.
In the inductive envelopes
take the penalty $(Kt)^{f'} f'!/\prod_i u_i'!$ at each subtarget.
The same seed and main-clique link comparison apply, and initially
the auxiliary union $B_1$ has maximum degree fraction at most
$1/(Kt)$. At active row $j$ the looped main graph $A_1$ has
maximum degree fraction at most $q+1/n$ with $q=Pj/t$.

Use the [multicolor rectangle argument](short-clique-divisor.md#several-auxiliary-colors)
with $Y_k$ in place of the previous scale. Indeed $t\le j^4$,
$\log j\asymp\log k$, $P\le .375\log(t/j)$ and the color
moment error is $o(A)$. With fixed sufficiently large short-rank
parameter depending on $\epsilon$, the main graph has diffuse
constant $C=e^{(1-\omega)A}$ under the same squared-mass cap.
Here $Cq=o(1)$.

At pivot $v$ use weighted adjacency $T_v=A_1+\lambda_v B_1$ with
$$
 \lambda_v=J Pj\,e^{D(1-v/t)}.
$$
Use the same squared-mass coefficient $n\exp(-10j-(1+4\omega)qv)$
and trim at weighted degree $(1+2\omega)q$ for potential at most
$(1+\omega)q$. The initial auxiliary charge relative to $q$ is
at most $Je^D/K=o(1)$. Write
$\rho_v=\lambda_v\mathbb E_{\mu\otimes\mu}B_1/(2q)$ at a trimmed
state. It lies in $[0,1]$.

Use the exact survivor series for $A_1$ only. Test every pair of
its component tables **twice** with the same predictors.

* For $A_1/(2q)$ use (4), giving normalized positive correlation
  $O(C\sqrt{A\log j/j})$.
* For $\lambda_v B_1/(2q)$ use (3) with $S=1$, mass $\rho_v$,
  and the trivial polynomial test bound $\lambda_v/(2q)\le j^6$.
  This gives $O(C\sqrt{\log j/j}(1+\rho_v\log j))$.

Both tests have dominated marginals by trimming. The positive
coefficients in the [series](sparse-survivors.md#exact-normalization)
sum to a bounded factor after normalization, and the second moment
is at most $1+(1+3\omega)q$. Multiply survivors by $1-B_1$ at
the end as in the weighted mask proof.
This only reduces unnormalized nonnegative costs. Use $T_{v+1}$
in the new potential, so the base term releases
$2q\rho_v(1-e^{-D/t})\ge q\rho_v D/t$. The positive drift terms
can still be bounded with $T_v$. The mean squared surviving mass
is at least $(1-4q/\lambda_v)^2$ by the weighted degree bound,
so normalization costs $O(q^2/\lambda_v)$, since the old potential
is at most $2q$ and the error is $o(q)$. Dividing the entire
increment by $q$, some pivot therefore has cost at most
$$
 O\left(\frac{1}{Jt}+
   \frac{P^2e^{-\omega A}}{t}(\sqrt A+1+\rho_v\log j)\right)
  -\frac{\rho_v D}{t}.
$$
Here $j^{3/2}\sqrt{\log j}/t\le1/Y_k$. The coefficient of
$\rho_v$ is nonpositive eventually since
$P^2e^{-\omega A}\log j/D=O(A^3e^{-\omega A})=o(1)$.
The remaining costs sum to $o(1)$ and the induction closes.
Finally absorb $K^f=e^{o(k)}$ in the divisor and let
$\epsilon$ tend to zero along the given sequence.

The finite diagnostic
checks the new information inequality and threshold arithmetic.
These proofs depend on the earlier drafts and are outside Lean.
