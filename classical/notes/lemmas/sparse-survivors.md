# Exact survivor weights and a signed test for sparse graphs

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Information bound](square-root-information.md) · [Weighted selection](compensated-drift.md#the-adjusted-selection)

Mathematical draft. Use a finite vertex law $\mu$, looped symmetric
adjacency $A$, and $d_x=\mathbb E_i A_{xi}\le2q$ on its support.
Write $T=A/q$ both for the kernel and for its integral operator
with law $\mu$. Assume $q=o(1)$, $q\ge k^{-3}$ and the
[diffuseness condition](edge-information.md#statement) with constant $C$.
All unmarked averages use independent draws from $\mu$.

## Exact normalization

Let $\eta=\log(2/q)/\sqrt k$. There are survivor factors $f_x(i)$
such that
$$
 f_x(i)=(1-A_{xi})(1+O_C(q)),\quad
 \mathbb E_i f_x(i)=1,\qquad \mathbb E_i f_x(i)^2\le1+3q ,
$$
and with $K_{xy}=\mathbb E_i[(f_x(i)-1)(f_y(i)-1)]$,
$$
 \mathbb E_{x,y} A_{xy}(K_{xy})_+\le D_C q^3\eta . \tag{1}
$$
This removes the separate $O_C(q^4)$ cost of enforcing the mask.
In particular the same argument carries over if the two-table
information estimate improves to a smaller common rate for all the
tables $0\le a\le T$ below.

Start with $h_0(x,i)=1$, put $s=Cq<1/2$ and iterate. Given
$0\le h_j\le s^j$, feed $a_j=T h_j/s^j$ (entrywise) to the
[square-root theorem](square-root-information.md#statement), with
$M=1/q$, $H=k$. Let $P_j$ be its deterministic averaged clipped
prediction **before centering**, so $0\le P_j\le C$. Set
$$
 h_{j+1}=q s^j P_j,\qquad
 R_j=\mathcal P_\mu(a_j-P_j)
$$
where centering acts on $i$ for each $x$. Then $h_{j+1}\le s^{j+1}$.
Each table is dominated by $T$ and inherits its row and diffuse
bounds. The predictors work against every partner, including later
tables constructed from them. With the identical column coupling and
row test $T(x,y)\mu(x)\mu(y)/2$, for every $j,l$,
$$
 \mathbb E_{x,y} T_{xy}
 \big(\langle R_j(x,\cdot),R_l(y,\cdot)\rangle\big)_+
 \le O_C(\eta).
$$

Put $g=(1-A)\sum_{j\ge0} h_j$, $m_x=\mathbb E_i g_x(i)$ and
$f_x=g_x/m_x$. We have $1-2q\le m_x\le1/(1-s)$, and the series
converges uniformly. Since $A h_j-h_{j+1}=q s^j(a_j-P_j)$,
$$
 f_x(i)-1=-\frac q{m_x}\sum_{j\ge0}s^j R_j(x,i).
$$
All coefficients inside the sum are nonnegative. Apply the pairwise
bounds term by term and sum the geometric series to get (1).
Finally the variance is $d_x+O_C(q^2)$ by splitting the deleted
entries from the survivors. This proves all the claimed estimates.

## Negative directions

The signed increase before normalizing the next law is
$L=\mathbb E A_{xy}K_{xy}$. For any function $|v|\le1$ put
$\zeta=-\langle v,Tv\rangle$. If $\zeta\ge 3D_C q\eta$ and $k$
is large, one can make the signed increase nonpositive, retaining
the same second moment bound.

Indeed, if $L\le0$ keep $f$. Otherwise $\mathbb E A|K|\le2D_C q^3\eta$
by (1). With an independent fair sign $\sigma$ replace $f$ by
$$
 f'_x(i,\sigma)= f_x(i)(1+\sigma\sqrt{q/2}\, v_x).
$$
Its mean is one and its second moment is at most
$(1+2q+O_C(q^2))(1+q/2)\le1+3q$. It still vanishes on deleted
entries. The new signed increase equals
$$
 L+\tfrac q2\mathbb E A_{xy}v_xv_y(1+K_{xy})
 \le D_C q^3\eta(1+q)-q^2\zeta/2 .
$$
Thus the sufficient threshold from this display is
$\zeta\ge 2(1+q)D_C q\eta$, as required. The extra sign is
part of the choice of pivot. The [squared-mass argument](compensated-drift.md#paying-for-the-concentration-of-weights)
uses only the first two moments and hence can choose a deterministic
pair $(i,\sigma)$ at each step.

## A graph model that bypasses the label budget

Suppose there is a symmetric kernel $0\le W\le B$ for a fixed $B$,
and define the entrywise quotient
$$
 S_{xi}=\frac{T_{xi}-W_{xi}}{1-qW_{xi}},\qquad
 \epsilon=\|S\|_{\rm op}\quad\text{on } L^2(\mu).
$$
Only the degree cap is needed in this section. Put
$$
 g_x(i)=\frac{1-A_{xi}}{1-qW_{xi}}=1-q S_{xi},\qquad
 f_x(i)=g_x(i)/\mathbb E_j g_x(j).
$$
For all small enough $q$ these have the same mask, mean and second
moment properties. In this case
$$
 \boxed{\displaystyle \mathbb E A_{xy}|K_{xy}|
 \le O_B(q^3\epsilon/q).} \tag{2}
$$
To see this, let $F=(1-f)/q$, $P$ the projection off constants and
$D$ the diagonal multiplier with entries $1/\mathbb E_i g_x(i)$.
Then $F=DSP$, so $\|F\|_{\rm op}\le2\epsilon$. Furthermore
$\|F\|_{\rm HS}^2=O_B(1/q)$ by the variance estimate and
$\|T\|_{\rm HS}^2\le2/q$ by the degree cap. Thus
$$
 q^{-3}\mathbb E A_{xy}|K_{xy}|
 \le\|T\|_{\rm HS}\|FF^*\|_{\rm HS}
 \le\|T\|_{\rm HS}\|F\|_{\rm op}\|F\|_{\rm HS}
 =O_B(\epsilon/q).
$$
The hypothesis concerns the reweighted error $S$. A bound on
$\|T-W\|_{\rm op}$ alone need not pass through entrywise multiplication
with the same constant. The [sparse example](sparse-sign-graph.md)
below satisfies the stated hypothesis.

## Keeping a single model under changes of law

Let $\mu_0$ be the starting law and suppose the current law has
density $a$ relative to $\mu_0$ with $\mathbb E_{\mu_0}a^2\le e^{Lk}$
for a fixed $L$. With the **same** $W$ let the starting operator norm
of $S$ be $\epsilon_0$. Then
$$
 \|S\|_{{\rm op},\mu}\le e^{(L+2)k}\epsilon_0+
 O_B(e^{-k}/q).
$$
Indeed the set $a>e^{(L+2)k}$ has $\mu$-mass at most $e^{-2k}$.
Pairs meeting it cost $O_B(e^{-k}/q)$ in Hilbert-Schmidt norm,
since $|S|\le O_B(1/q)$. On the rest use the operator on
$L^2(\mu_0)$ with multiplication by $\sqrt a$ restricted to that
set of moderate densities on both sides. Its norm costs at most
$e^{(L+2)k}$ times the starting norm. Thus the example with
$\epsilon_0\le e^{-30k}$ works throughout the original $L=20$
squared-mass budget whenever the degree cap holds. For a larger
fixed budget the example allows increasing the number of extra
independent signs and the exponent in the fourth-moment calculation.

## What this would give throughout a deletion

For $q=P_0 k/t$ with fixed $P_0$, the tolerable relative increase per
step is a small constant times $1/t$. Under (2), the total relative
increase across $t$ steps is $O_B(tq\epsilon)=O_{B,P_0}(k\epsilon)$.
Thus $\epsilon=o(1/k)$ suffices uniformly, even for $t=o(k^{3/2})$
provided $t/k\to\infty$. Steps covered by the negative-direction
test consume no increase. More generally one may sum the actual
$\epsilon$ over the steps that use (2). This uses the same initial
density bound and squared-mass potential as the weighted proof.

This is a conditional reduction. Nothing here ensures the model
hypothesis for every surviving law in a Ramsey counterexample.
The remaining case has small negative quadratic forms and lacks a
sufficiently accurate bounded model. The original estimate (1) still
applies to it.
