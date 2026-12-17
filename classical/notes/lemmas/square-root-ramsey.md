# Transferring the square-root information bound to Ramsey numbers

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


The [terminal information update](terminal-edge-ramsey.md) halves the logarithmic exponents of both thresholds below.

16 December 2026 · [Information bound](square-root-information.md) · [Weighted deletion](compensated-drift.md) · [Transfer](sparse-threshold.md) · Proof flow

**Mathematical draft, outside Lean.** All assertions are eventual as
$k\to\infty$. The constants can be large. Let $Q=\binom{t+k-2}{k-1}$,
$B=1-1/e$. The [new correlation bound](square-root-information.md#statement)
gives, with a sufficiently large absolute $A_0$,
$$
 t\ge A_0 k^{3/2}\log k
 \quad\Longrightarrow\quad R(k,t)\le Q B^k e^{-k/20000}. \tag{1}
$$
The transfer then gives, with $a$ the positive solution of
$3a/2+e^{-a}=e$ and some $K_0,c>0$,
$$
 \begin{aligned}
 t&\ge K_0 k^\tau (\log k)^{a/(a+1)},\qquad
 \tau=\frac{3a/2+1}{a+1}\\
 &\Longrightarrow\quad
 R(k,t)\le Q B^k\exp\left[-c\min\left\{k,
 \frac{t^a}{k^{3a/2-1}(\log k)^a}\right\}\right]. \tag{2}
 \end{aligned}
$$
Here $a=1.689059068\ldots$, $\tau=1.314061354\ldots$ and
$a/(a+1)=.628122709\ldots$. In particular $t\ge k^{1.315}$ suffices
eventually. The log factor precludes simply dropping it at $\tau$.

## Specializing the information lemma

Use the notation of the [one-step argument](compensated-drift.md#the-adjusted-selection).
Let $A$ be looped adjacency, $\mu$ the current vertex law and
$d_x=\mathbb E_{i\sim\mu} A_{ix}\le 2q$ on its support, with
$k^{-3}\le q=o(1)$. Suppose the diffuseness hypothesis (1) of the
[original edge lemma](edge-information.md#statement) holds.
Use the table $a_x(i)=A_{ix}/q$ twice, with both row and column laws
$\mu$, $H=k$, $M=1/q$, and couple the columns identically. The row
means are at most 2 and the finite-table hypothesis is immediate.
Use the row-pair measure
$$
 \pi_0(x,y)=\mu(x)\mu(y)A_{xy}/(2q)
$$
with $R=\log(1/(2q))$. Each marginal is at most $\mu$.
The required smallness of $(1+R)\log(2M)/H$ holds uniformly.
Rescale the deterministic corrections by $q$. This gives
$\mathbb E_i u_x(i)=0$, $|u_x(i)|\le Cq$, and
$R_x(i)=A_{ix}-d_x-u_x(i)$ satisfying
$$
 \mathbb E_{x,y} A_{xy}\left(\mathbb E_i R_x(i)R_y(i)\right)_+
 \le O_C\left(q^3\frac{\log(2/q)}{\sqrt k}\right). \tag{3}
$$
The factor is $2q$ from the test measure and $q^2$ from rescaling.
In particular this bounds the signed expectation needed for selection.

## Uniformity of deletion

It suffices to consider $A_0 k^{3/2}\log k\le t\le k^3$, with
$A_0\ge1$. Above $k^3$ the [half product](uniform-sparse.md#inductive-estimate)
already suffices. Set $q=k/(Bt)$. The [density estimates](compensated-drift.md#available-density-estimates)
still hold with the same constants. In fact
$20k^2/t+10\log k\le20\sqrt k/\log k+10\log k<\sqrt k$
eventually, and $\log(1/q)\to\infty$ uniformly. The squared-mass
and clipping estimates there use $qt=k/B$, independent of $A_0$.

For clarity, the earlier proof removes a high-degree vertex or takes
a pivot with multiplicative weights
$$
 f_x(i)=(1-A_{ix})\left(1+b_x(i)+
       \frac{\mathbb E_j A_{jx}b_x(j)}{1-d_x}\right),
 \qquad b_x(i)=d_x+u_x(i).
$$
They have mean one and second moment at most $1+3q$ eventually.
The remainder in $f_x(i)-1=-R_x(i)+O_C(q(A_{ix}+q))$ contributes
$O_C(q^4)$ in the edge calculation by the existing codegree bound.
Using (3), the [squared-mass potential](compensated-drift.md#paying-for-the-concentration-of-weights)
therefore increases by at most
$D(q^3 k^{-1/2}\log k+q^4)$ per pivot, for an absolute $D$ independent
of $A_0$. Trimming never increases it. Relative to $q$, the cumulative
increase is at most
$$
 D\left(\frac{k^{3/2}\log k}{B^2 t}+
         \frac{k^3}{B^3 t^2}\right)
 \le D\left(\frac{1}{A_0 B^2}+
         \frac{1}{A_0^2 B^3(\log k)^2}\right).
$$
Choose $A_0$ large enough to make the first term below $.1$.
For sufficiently large $k$ the second is below $.1$ too. The
potential starts at most $1.1q+e^{-10k}$ and hence stays below
$1.4q$, which is the required induction condition. This gives $t$
independent vertices in the hypothetical avoiding graph and proves (1).

The [separate binomial-input argument](compensated-drift.md#a-separate-derivation-of-the-starting-estimate)
also applies with $q=P k/t$ for each fixed $P$ specified there.
The two cumulative terms are then at most $D_P P^2/A_0$ and
$D_P P^3/(A_0^2(\log k)^2)$. Choose $A_0$ **after** fixing the
desired additional exponent $d$ and hence $P,D_P$. This yields (1)
with $1/20000$ replaced by any fixed $d>0$, allowing $A_0$ and the
threshold for $k$ to depend on $d$.

## Transfer check

Use the [discount proof](sparse-threshold.md#transfer-proof) with
$\sigma=3/2,\lambda=1$. Its critical equality
$b+e^{-a}=e-1$ holds for $b=3a/2-1$. Throughout $3/2\le\sigma\le2$
the roots satisfy $1.2<a<1.7$ and $1.4<b<1.54$, by monotonicity.
Thus for $u\le10^{-5}$,
$b+100(2b+1)u<2$, $20au<1$, and
$100(e^{-a}-b-1)+a^2/2+8<0$. The term $20k$ in the shift, the
tangent bound using the derivative of $x^a$ on $[0,1]$, and the
logarithmic balance are unchanged. The resulting discount dominates
$k^2/t$ at the stated threshold with sufficiently large $K_0$,
giving (2). The rational brackets
passed in job `roottransfer1216a`. The numerical tests
check constants and local identities only.
