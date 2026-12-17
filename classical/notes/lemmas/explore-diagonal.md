# A spectral test for near equality in the dense Ramsey step

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Mathematical draft for review · Fixed ratios · [Score and local certificate](dense-contraction.md#the-graph-implication)

**Finding.** Where the tilted local bound is tight, the blue graph on the
rows, centered at the tangent density, must be close in Hilbert–Schmidt
norm to a positive semidefinite matrix of rank $N^{2+o(1)}$. Here $N$
bounds the target orders. In fact almost all the squared spectral mass
must lie on **positive** eigenvalues of size $N^{-1+o(1)}$. This gives a conditional
improvement of the local costs. No new unconditional diagonal base is
claimed.

## Proof flow

1. Start with the two choices in the Chen–Fan–Wang / Gu score as
   [described here](dense-contraction.md#what-was-checked-against-gu).
   For the first weight use the unrestricted tangent. For a later weight
   use the donor bound on the **average** blue mass, before choosing a
   pivot. These are the two branches of the local certificate.
2. At each pivot allow an extra bounded change of row law on both
   choices. Its entropy cost is quadratic. This tests whether the same
   cross overlap is nearly constant separately on red and blue neighbors.
   Keep the signed overlap, as in [the survivor tests](sparse-survivors.md).
   The generic [Hilbert prediction estimate](hilbert-information.md)
   alone has square-root error, too large to accumulate over $N$ dense
   choices with only $O(N)$ nats available.
3. Use score optimality to control tails and the effect of the column
   weights. Convert the overlap to a Gram matrix. This tests the negative
   spectrum and the entire tail of the positive spectrum together.
   The remaining family has a low-rank positive approximation in the
   maximizing row law. Both the law and the approximation may change
   after a choice.

## Local statement

All logarithms are natural. Fix $p,r,s\in(0,1)$, $w,z>0$. Write
$D_m(r)=D_{\rm KL}(\operatorname{Bern}(m+(1-m)r)\Vert
\operatorname{Bern}(m))$, extended by zero at $m=1$. Take the tight costs
$$
 A=-\log p-w\log(1-s)+sz/(1-s),\qquad
 C=D_p(r)-w\log s-rz.
$$

On disjoint sets $X,Y$ of sizes at most $\exp(O(N))$, let $h$ be the
red cross indicator and $B$ the symmetric blue indicator on $X$, zero
on the diagonal. Use the score
$$
 \Phi=M^{1-1/\beta}K_+^\tau,\quad M=|Y|,\qquad
 K=\max_{f,g\ge0,\ \|f\|_\rho=\|g\|_\sigma=1}
 \sum_{iy} f_i g_y(h_{iy}-d),
$$
with counting norms. Put $a_N=\log\log N$, $\tau=N/a_N$,
$\beta=1-N^{-1/8}$, $1/\rho=1-w/\tau$,
$1/\sigma=1-1/(\beta\tau)$ and $d=p-o(1)$.
Take a positive score maximal over all subpairs and remove zero
rows. Use maximizing vectors, $\alpha_i=f_i^\rho$, $\nu_y=g_y^\sigma$,
and assume $L=(\Phi/M)^{1/w}\ge e^{cN}$ for some fixed $c>0$.
Require either

* $rz=w(1-s)(1-r)$, or
* $rz\le w(1-s)(1-r)$ and
  $\mathbb E_{\alpha\otimes\alpha} B\ge s-o(1)$.

For each pivot $v\in X$, let $U,P$ be its red and blue row neighbors
respectively and $V$ its red column neighbors. Suppose for **every**
pivot, with empty scores zero and $0\le\delta\le1$,
$$
 \Phi(U,V)\le \Phi e^{-A+\delta},\qquad
 \Phi(P,Y)\le \Phi e^{-C+\delta}. \tag{1}
$$
All child scores use the same parameters, changing $M$ to the new
column count. Then, for $J$ the constant-one kernel,
$$
 \inf_{S\succeq0,\ \operatorname{rank} S\le R_N}
 \|B-sJ-S\|_{\rm HS}
 \le O(\delta^{1/6})+o(1),\qquad
 R_N=\lceil N^2\exp(a_N^2)\rceil. \tag{2}
$$
Kernels act using $\alpha$ on both row indices, so squared norm is
the mean squared entry under independent draws. Constants may depend
on the fixed parameters and size bounds. The little-oh is uniform in
$\delta$. The left side squared equals the sum of all squared negative
eigenvalues and the positive squares beyond the largest $R_N$, by
spectral truncation (or the variational principle). Thus distance
bounded below by $\epsilon>0$ permits a saving of order $\epsilon^6$
on both costs in the choice between the two branches. More strongly, if
$\lambda_j$ are the eigenvalues of $B-sJ$, then
$$
 \sum_{\lambda_j\notin [e^{-a_N^2}/N,\ a_N^2/N]} \lambda_j^2
 \le O(\delta^{1/3})+o(1). \tag{4}
$$

**Fit to the induction.** In the [weight increment proof](dense-contraction.md#proof-of-the-implication)
the atom bound and sampling give exactly the second hypothesis when
the donor cutoff is $s$. The common error allowance supplies $L\ge e^{cN}$
at a putative violation. Changing the power from $\sqrt N$ as above
requires choosing $d=p-\xi_N-1/a_N$ at input density $p-\xi_N$.
Uniform test vectors lose only $\tau\log a_N=o(N)$ in log score.
The column concentration argument below still applies, and the Taylor
errors in the local comparison still vanish. This choice improves
the rank conclusion. One cannot use a polynomially small input gap
at this power.

## Row information from the two choices

Set
$$
 T_{iy}=\tau\left(\frac{f_i g_y(h_{iy}-d)}
                           {K\alpha_i\nu_y}-1\right),\qquad
 G_{iv}=\mathbb E_\nu T_{iy}h_{vy}.
$$
Both means of $T$ vanish by equality in the two one-vector Hölder
maximizations. All columns have positive weight, since removing a
zero column would strictly increase the score. Write
$q=\alpha(P)$, $u=\alpha(U)$, $m=\nu(V)$, $Z_i=G_{iv}/m$.
As checked below, $m\ge p-o(1)$, $\alpha_v\le1/L$, and
$\|G_{\cdot v}\|_4=O(1)$ uniformly. In particular omitting the pivot
in a mean of $Z$ costs $o(1)$.

On a row set $F=U$ or $P$ use any multiplier $j\in[1/2,3/2]$ with
$\mathbb E_F j=1$, where the subscript denotes conditional expectation.
Write $I_F=\mathbb E_F j\log j$. Restrict $f$ to $F$, multiply by $j$
and normalize. For the red choice restrict $g$ to $V$ and normalize.
For blue multiply $g$ by $1-r+r\mathbf1_V/m$ and normalize. From (1),
$$
\begin{aligned}
 u\mathbb E_U jZ &\le u(-A+\delta-w\log u-\log m+w I_U)+o(1),\\
 rq\mathbb E_P jZ &\le q(-C+\delta-w\log q+D_m(r)+w I_P)+o(1).
\end{aligned} \tag{3}
$$
Terms on empty sets are zero. Indeed the red inequality before
expansion has left side $u+u\mathbb E_U jZ/\tau$ and right side at most
$e^{(-A+\delta)/\tau}u^{1/\rho}
 (\mathbb E_U j^\rho)^{1/\rho}m^{-1/(\beta\tau)}$,
dropping the favorable column size factor. For blue the left side is
$q+rq\mathbb E_P jZ/\tau$ and the column factor is the $L^\sigma(\nu)$
norm of the blue multiplier. The log norms of $j$ and the blue
multiplier are $wI_F/\tau+o(1/\tau)$ and $D_m(r)/\tau+o(1/\tau)$.
Expansion is uniform by boundedness of $x^{1/2}\log^2 x$ on $(0,1]$.

Choose $j=1+t(\operatorname{sign}(Z-\mathbb E_F Z)-
\mathbb E_F\operatorname{sign}(Z-\mathbb E_F Z))/2$ separately on each
side. For $0<t\le1/2$, $I_F\le t^2$ by $\log j\le j-1$.
Multiply the first inequality by $r$, add the second, and use the
vanishing mean. For $D_v=\sum_{F=U,P}\alpha(F)\mathbb E_F|Z-\mathbb E_F Z|$,
$$
 rtD_v/2\le E(q,m)+\delta+wt^2+o(1),
$$
where
$$
 E(q,m)=r(1-q)(-A-\log m-w\log(1-q))
              +q(D_m(r)-C-w\log q).
$$
Now $E(s,p)=0$, $E_q(s,p)=rz/(1-s)-w(1-r)$ and
$E_{qq}\le-w$. Also $D_m'(r)$ (derivative in $m$) equals
$(1-r)\log(1+r/[m(1-r)])-r/m<0$, uniformly away from zero on
$[p/2,1]$. Averaging first at $t=0$ and then optimizing $t$ gives
$$
 \mathbb E_v[(q-s)^2+|m-p|]\le O(\delta)+o(1),\qquad
 \mathbb E_v D_v\le O(\sqrt\delta)+o(1).
$$
The linear term in $q-s$ is nonpositive on average up to $o(1)$
by the stated alternatives. In optimizing take $t$ proportional to
the square root of $\delta$ plus the absolute error inside the root.

With $j=1$, (3) bounds $rq\mathbb E_P Z$ from above and, by the
vanishing mean, from below. Both bounds at $q=s,m=p,\delta=0$
equal $rsz$. On a fixed neighborhood of this point the right sides
are Lipschitz, and elsewhere they are bounded. Thus
$\mathbb E_v |q\mathbb E_P Z-sz|=O(\sqrt\delta)+o(1)$.
The red mean follows by subtraction. Together with the oscillation
estimate this gives
$$
 \|G-\kappa(B-sJ)\|_1\le O(\sqrt\delta)+o(1),\qquad
 \kappa=pz/(1-s)>0.
$$
Indeed the desired values of $Z$ on $P,U$ are $z,-sz/(1-s)$.
Interpolation with the fourth moment gives $L^2$ error
$O(\delta^{1/6})+o(1)$.

## Converting the overlap into a Gram matrix

Here are the score estimates used above. Exact factorization gives
$$
 1+T_{iy}/\tau=A_i b_y(h_{iy}-d),\qquad
 A_i=(\alpha_iL)^{-w/\tau},\qquad b_y=(M\nu_y)^{-1/(\beta\tau)}.
$$
The row mean identity and $\mathbb E_\nu b\le1$ give $A_i\ge1$,
hence $\alpha_i\le1/L$. Restricting columns to any set $F$ and
renormalizing gives $\nu(F)\le(|F|/M)^{1-\beta}$ by score maximality.
Thus under $\nu$, $\Pr(|\log(M\nu_y)|>x)\le2e^{-(1-\beta)x}$ for
$x\ge0$, using counting for the lower tail. Integrating this tail gives
$\|b-1\|_2+\|1/b-1\|_2=O(1/[\tau(1-\beta)])$.
In particular the positive row sum gives $m\ge d-o(1)$.

For any nonnegative multipliers $l,j$ on rows and columns,
$$
 \mathbb E_{\alpha\otimes\nu} lj(1+T/\tau)
 \le\|l\|_\rho\|j\|_\sigma
$$
with the norms here taken under $\alpha,\nu$, by the definition of $K$.
Take $l=1+tx,j=1+ty$ for arbitrary
centered unit vectors on the respective finite spaces. Comparing
second derivatives at zero and changing the sign of $x$ gives
$\|T\|_{\rm op}\le\tau[(\rho-1)+(\sigma-1)]/2=O(1)$.
Instead take $l$ the normalized indicator of any row event of mass
$h_0>0$, and $j=1\pm(h_v-m)/2$. Its norm is $1+O(1/\tau)$.
Thus the absolute conditional mean of $G_{\cdot v}$ is at most
$O((1+\log(1/h_0))h_0^{-w/\tau})$. Apply this to the upper and
lower tails separately. The bound on the absolute quantile at tail
mass $h_0$ follows by using the event at or beyond that quantile,
whose mass is at least $h_0$. Integrating fourth powers gives the
claimed uniform fourth moment.

Let $m_i^b=\mathbb E_\nu b h_i/\mathbb E_\nu b$, $m_i=\mathbb E_\nu h_i$.
Then
$$
 G'_{iv}=\tau A_i\mathbb E_\nu b(h_i-m_i^b)(h_v-m_v^b)
         =G_{iv}+\tau(m_v-m_v^b).
$$
The scaled change of column mean is small despite the factor $\tau$.
Indeed
$$
 \tau(m_i-m_i^b)=A_i^{-1}\left[
 \tau\left(\mathbb E_\nu(1/b)-1/\mathbb E_\nu b\right)
 +(T(1/b-1))_i\right].
$$
The scalar difference inside parentheses is
$O(\|b-1\|_2\|1/b-1\|_2)$ by covariance. Hence the right side is
$o(1)$ in $L^2(\alpha)$ by the operator bound and
$\tau(1-\beta)^2\to\infty$.

Replace $A_i$ in $G'$ by $\sqrt{A_iA_v}$ to obtain a positive
semidefinite kernel $S_0$. Each entry lies between $G'_{iv}$ and
$G'_{vi}$, so its distance to the symmetric target in Hilbert–Schmidt
norm is at most $\sqrt2$ times the distance for $G'$. Finally
$$
 \operatorname{tr} S_0\le\tau\mathbb E_\alpha A_i
 \le\tau(|X|/L)^{w/\tau}\le N\exp(O(a_N)).
$$
The middle inequality is concavity of $x^{1-w/\tau}$. Truncating
$S_0/\kappa$ to rank $R_N$ loses at most its trace divided by
$\sqrt{R_N}$ in Hilbert–Schmidt norm, which is $o(1)$. This proves (2).

## Where the positive spectrum must lie

There is also a small operator norm approximation. Define
$$
 H_{iy}=\frac{1}{\tau A_i}T_{iy}\,\frac{\mathbf 1_{\{b_y\ge1/2\}}}{b_y}.
$$
Then $\|H\|_{\rm op}=O(1/\tau)$ by diagonal multiplication. Moreover
$h_{iy}=d+A_i^{-1}+H_{iy}+E_{iy}$ with $\|E\|_{\rm HS}=o(1)$.
Indeed on the retained columns the error is $A_i^{-1}(1/b_y-1)$,
and the other columns have vanishing mass and bounded error.
Since $T$ kills constants, $G=T h^*$ differs from $T H^*$ by
$o(1)$ in Hilbert–Schmidt norm. Consequently $B-sJ$ is within
$O(\delta^{1/6})+o(1)$ of an operator of norm $O(1/\tau)$.
On each unit eigenvector with $|\lambda_j|>a_N^2/N$ the difference
has norm at least $|\lambda_j|/2$ eventually. Sum the squared errors.
At the lower end use (2) and
$R_N(e^{-a_N^2}/N)^2=o(1)$, proving (4).

In particular, if $\delta=o(1)$, the total squared mass tends to
$s(1-s)$ by the mean degree estimate and the binary entries. At least
$(s(1-s)-o(1))N^2/a_N^4$ eigenvalues are needed inside the interval.

## Simultaneous test from the column law

Put $D=B-sJ$, $h_0=h-p$, and
$c_0=s\log(1+r/[p(1-r)])$. Under the same hypotheses,
$$
 \|DT-c_0h_0\|_{\rm HS}
 +\|D(TT^*-\kappa c_0 I)\|_{\rm HS}
 \le O(\delta^{1/6})+o(1). \tag{5}
$$
Thus the row overlap also has to use almost a single squared singular
value of the score kernel. Here $I$ is the identity operator on rows.

Indeed at a pivot $v$ take the old row restriction to $P$ and the
column multiplier $j=j_0+t l$, where $j_0=1-r+r h_v/m$,
$|l|\le1$, $\mathbb E_\nu l=0$, $0\le t\le(1-r)/2$.
Writing $F_v(y)=(BT)_{vy}$, the blue comparison before substituting
the old tilt is
$$
 \mathbb E_\nu j F_v\le q(-C+\delta-w\log q+\mathbb E_\nu j\log j)+o(1).
$$
Taylor expansion of the last entropy has linear term
$t\mathbb E_\nu l\log j_0$ and error $O_r(t^2)$. Add $r$ times
the red comparison with unchanged rows. The terms at $t=0$ cancel
on the left as before, yielding
$$
 t\mathbb E_\nu l(F_v-q\log j_0)
 \le E(q,m)+\delta+O_r(t^2)+o(1).
$$
Choose $l$ to be half the centered sign of
$F_v-q(\log j_0-\mathbb E_\nu\log j_0)$. Averaging and optimizing
as above bounds the mean absolute value of this residual by
$O(\sqrt\delta)+o(1)$. The centered log equals
$(h_v-m)\log(1+r/[m(1-r)])$. Replace $m,q$ by $p,s$ using the
earlier mean estimates. To bound the fourth moment of $F_v$ uniformly
use the event test for $G$ with a normalized column event and row
multipliers $1\pm(B_{v\cdot}-q)/2$.
Interpolation and $JT=0$ give the first estimate in (5).
For the second multiply by $T^*$ and use
$h_0T^*=G^*$ and the operator bound.

As a consistency check, taking the Hilbert–Schmidt pairing of
$DT$ with $h_0$ is the same as pairing $D$ with $G$.
For $\delta=o(1)$ this forces $c_0p(1-p)=\kappa s(1-s)$, i.e.
$z=(1-p)\log(1+r/[p(1-r)])$. Optimizing the original scalar tilt
already predicts this identity. The matrix constraints retain more
information than that scalar stationarity check.

## Verification and remaining family

As an algebraic check, take any sequence of uniform regular blue graphs
of density tending to $s$, with every nonconstant normalized eigenvalue
$o(1/\sqrt{R_N})$ in absolute value. Their centered squared norm tends
to $s(1-s)$ by the binary entries. The top $R_N$ positive squares
contribute $o(1)$, including the constant direction. Thus these laws
force a fixed saving, while a test of a single nonconstant eigenvalue
could miss all of it. The opposite sign check is a union of $b$ equal
cliques with $s=1/b$ and uniform law. Up to the vanishing diagonal
error the centered kernel is positive semidefinite of rank $b-1$,
as seen by projecting onto centered block constants. This passes (2)
but fails (4) because the positive eigenvalues tend to $1/b$.
Such a graph already has large cliques.

The missing implication is a uniform exclusion of positive low-rank
approximations **in the optimizing row law** for Ramsey-avoiding pairs.
An error $o(1)$ in mean square allows sparse edits on every prospective
large clique. A next test is whether the nearly single singular value
in (5) can persist under both neighborhood choices, using the actual
relationship between the child and parent laws. No transfer of this
local saving to every row of a diagonal calculation has been verified.
This pass used paper derivations only.
