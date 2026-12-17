# Independent sets at each size near the triangle Ramsey upper bound

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft. All logarithms are natural. Write $i_k(G)$ for
the number of independent sets of size $k$, $n=|G|$, $d$ for
average degree, and $a=\alpha(G)$. We use the closed-neighborhood
deletion behind [Shearer's bound](https://arxiv.org/abs/2609.01782)
and a maximum-degree encoding as in the
[Kleitman–Winston method](https://arxiv.org/abs/1412.0940).
For lower bounds on the entire independence polynomial see
[Buys, van den Heuvel and Kang](https://arxiv.org/abs/2503.10002).
The arguments below work coefficient by coefficient. Priority
and independent review are open.

## Main consequence

For triangle-free graphs, uniformly for $1\le k\le a$,

$$
\log i_k\le
\left(k-\frac{k(k-1)}{2a}\right)\log a-k\log\log a+O(a).
\tag{1}
$$

Suppose a sequence of such graphs has $a\to\infty$ and
$n=(1+o(1))a^2/\log a$. For every fixed $0<t<1$,

$$
\frac{\log i_{\lfloor ta\rfloor}}{a\log a}
\longrightarrow t-\frac{t^2}{2}. \tag{2}
$$

This is conditional on approaching the upper threshold. It does
not assume that the true Ramsey constant is one. The upper bound
holds unconditionally. At $t=1$ the matching lower bound is
only proved here at sizes tending to $a$ in relative terms.

## Counting by contacts

Let $U(S)=V\setminus N[S]$ and $H_S=G[U(S)]$ for independent $S$.
In a triangle-free graph the following identity counts pairs of
an independent $k$-set and an exterior vertex with $r$ contacts.

$$
\sum_{|S|=k}\#\{v\notin S:|N(v)\cap S|=r\}
=\sum_{|T|=k-r}\sum_{v\in U(T)}
  \binom{d_{H_T}(v)}{r}. \tag{3}
$$

All set sums here range over independent sets. Delete the $r$
neighbors to get $T$. Conversely any $r$ of the indicated neighbors
are independent and compatible with $T$. For $r=0$ the count is
$(k+1)i_{k+1}$. This explains why tracking the entire residual
degree distribution can constrain several sizes at once.

## A lower bound for each coefficient

Allow at most $A\ge0$ triangles through each edge. For $n>0$ put
$p=d/n$, $q=1-p$, $C=2+2A$, and

$$
B_l(p)=\sum_{j=0}^{l-1} b_j(p),\qquad b_0=1,\qquad
b_j=q^j+j p q^{j-1}\quad(j\ge1).
$$

For $k\ge1$, $l=k-1$,

$$
\boxed{k!i_k\ \ge\ [n^2 q^l-C n B_l(p)]_+^{k/2}.} \tag{4}
$$

Here $B_0=0$. For $p>0$, $B_l\le 2/p$ by summing the
two geometric series. Thus $d q^{k-1}>4(1+A)$ suffices for
positivity. This recovers the leading triangle Ramsey upper
bound by taking $k=a+1$ and using $d\le a$.

### Convexity

Write $F_k(x,y)$ for the right side of (4) with $x=n$,
$y=2e(G)$ and $p=y/x^2$. Set $F_1=x$, $F_k(0,0)=0$ and
$F_k=0$ for $p\ge1$, $k\ge2$. On $x>0,y\ge0$ it is jointly
convex and nonincreasing in $y$.

To verify this, let $\phi=q^l$, $\psi=C B_l$ and
$H=x^2\phi-x\psi$. On $0\le p<1$ and $H>0$, we have
$\psi/x<\phi$. For $l\ge2$,

$$
0\le -q\psi'\le \tfrac23 l\psi,\qquad
q^2\psi''\le \tfrac12 l(l-1)\psi. \tag{5}
$$

Indeed $b_j'=-j(j-1)p q^{j-2}$ for $j\ge2$, and
$q^2 b_j''\le (j-1)(j-2)j p q^{j-1}$ there. Under weights
$j q^{j-1}$ for $1\le j<l$, the means of $j-1$ and
$(j-1)(j-2)$ are largest at $q=1$ by monotonicity of the
tilt. There they equal $2(l-2)/3$ and $(l-2)(l-3)/2$.
This proves (5), also at $p=0$ by continuity.

Along a line in $(x,y)$, the second differential of $H$ in
coordinates $(dx,dp)$ has matrix

$$
\begin{pmatrix}
2(\phi-p\phi'+p\psi'/x)&\psi'\\
\psi'&x^2\phi''-x\psi''
\end{pmatrix}.
$$

The diagonal entries are at least $2\phi$ and
$x^2 l(l-1)\phi/(2q^2)$. Their product dominates
$(\psi')^2$ since $l(l-1)\ge4l^2/9$ for $l\ge2$.
Also $H_y=\phi'-\psi'/x\le0$. At $l=1$ the expression is
$x^2-y-Cx$. On any line the positive pieces are convex,
and clipping to zero introduces only upward slope jumps at
their endpoints. Thus $H_+$ is convex, as is its power $k/2$
for $k\ge2$. Continuity extends the result to the origin.

### Deleting the first vertex

For a uniform vertex $v$ let $G_v=G-N[v]$. Its expected order
is $s=nq-1$. Its expected doubled edge count is at most
$y'=nd-2d^2+Ad$. Indeed the number of edges removed is the
sum of degrees over $N(v)$ minus $e(G[N(v)])$. Its expectation
is at least $d^2+\operatorname{Var}(d_v)-Ad/2$.
The edge hypothesis is hereditary. By induction, convexity and
monotonicity,

$$
k!i_k=\sum_v (k-1)!i_{k-1}(G_v)\ge n F_{k-1}(s,y').
$$

This step is needed only for $k\ge3$ with $F_k>0$. The cases
$k=1,2$ follow from $i_1=n$ and $2i_2=n^2q-n$.

For the finite comparison let $l=k-1$, $i=l-1$, and
$T=nq^l-C B_l(p)>0$. Thus $nq>C$ and $s>1$. Write $p'=y'/s^2$.
Directly

$$
s(p'-p)=p\,[2+(1+An-d^2)/s]
\le p[C+(C-1)/s]. \tag{6}
$$

For $p\le1/2$ use $n\le2(s+1)$. For $p>1/2$ use
$n>2C$ and $d^2>n^2/4>An$.
Monotonicity permits replacing $p'$ by
$u=\max(p,\min(1,p'))$, since the bound vanishes at and above
one. By convexity of $(1-u)^i$, (6), and $B_i(u)\le B_i(p)$,

$$
\begin{aligned}
T'&=s(1-u)^i-C B_i(u),\\
T'-T&\ge (C-1)q^i-(C-1)i p q^{i-1}/s
\ \ge T/s .
\end{aligned}
$$

For the last inequality substitute
$T/s=q^i+(q^i-C B_l)/s$ and use $B_l\ge b_i$ and $C\ge2$.
Consequently $sT'\ge nqT$. Finally
$n(nqT)^{l/2}\ge(nT)^{(l+1)/2}$ since $T\le nq^l$.
This proves (4).

## Upper bound by reducing the independence cap

Let $G$ be triangle-free with $\alpha(G)\le r$. Write
$z=n/r$, $L(z)=2+\max(0,\log z)$, and $w(z)=\log z+\log L(z)$.
For $1\le k\le r$, put $b=k(k-1)/(2r)$ and $g=k-b$. We claim

$$
i_k(G)\le F(n,r,k):=K^k\binom r k z^g L(z)^{-b} \tag{7}
$$

with an absolute $K$, for instance $K=8e^{16}$. Use zero for
$n=0$. The constant is deliberately loose.

**Degree bound.** For $z\ge1$,

$$
d/z\ge w(z)-10. \tag{8}
$$

Indeed (4) at $k=r+1$ gives $d(1-d/n)^r\le4$. Since $d\le r$,
for $z>1$ this gives $u=d/z\ge(1-1/z)\log(d/4)$ when $d>0$.
Also $d+1\ge z$ by the random ordering bound (take vertices
earlier than all their neighbors and use convexity).
For $z\ge e^6$ these inequalities give $u\ge(\log z)/2$.
Then $u\ge L(z)/4$, so
$u\ge(1-1/z)(w(z)-\log16)\ge w(z)-10$.
For smaller $z\ge1$ the right side of (8) is negative.

**Induction.** For $k=1$ the claim holds immediately. For
$0<z\le1$, use $\binom nk\le\binom rk z^k$ and $L=2$.
Otherwise choose a maximum-degree vertex. Sets either omit it
or take it, in which case the residual cap is $r-1$. Let $n'$
be the order after deleting its closed neighborhood. If $n'>0$,
then by (8) and $\log(r/(r-1))\le2/r$,

$$
z'=\frac{n'}{r-1}
\le z_*:=z\exp((12-w(z))/r).
$$

The logarithmic derivative of $F$ in $n$ is at least
$g-b/2\ge k/4$ wherever differentiable. Thus $F$ is increasing.
Also $\log L(z)-\log L(z_*)\le6/r$. Indeed for $t=\log z>0$,
$\log(2+t)\le\log 2+t/2$, so
$\log z_*\ge (1-3/(2r))t$ and
$-\log(1-3/(2r))\le 6/r$ for $r\ge2$.

Write $g',b'$ for the parameters at $r-1,k-1$. The two
relations driving the proof are

$$
g-1=(1-1/r)g',\qquad b=b'+g'/r.
$$

Thus, evaluating the child at $z_*$,

$$
\frac{F(n',r-1,k-1)}{F(n,r,k)}
\le \frac{k}{Kn}\exp((12g'+6b')/r)
\le \frac{k}{8n}.
$$

On the other hand,

$$
1-\frac{F(n-1,r,k)}{F(n,r,k)}
\ge 1-\exp(-k/(4n))\ge \frac{k}{8n}.
$$

The two terms fit, proving (7) by induction on order. Here the
drop in the cap is essential for the quadratic exponent.

## Deductions

Equation (8) with $r=a$ and $d\le a$ gives $n=O(a^2/\log a)$.
Substitute this upper order into the increasing right side of
(7). Then $\log z=\log a-\log\log a+O(1)$ and
$\log L(z)=\log\log a+O(1)$. Since $g+b=k$, this proves (1).
In particular the total number of independent sets is at most

$$
\exp\left(\tfrac12 a\log a-a\log\log a+O(a)\right).
$$

To see the last estimate, maximize the quadratic in (1).
Allowing $k<a$ improves the exponent at $a$ by at most
$O(a(\log\log a)^2/\log a)=o(a)$, and there are only $a+1$ sizes.

More generally, suppose $n\ge(c-o(1))a^2/\log a$ for fixed
$0<c\le1$. Set $k=\lfloor ta\rfloor$ for fixed $0<t<c$.
Then $q^{k-1}\ge a^{-t/c-o(1)}$ and $B_{k-1}\le k-1$
since $b_j$ is the probability of at most one success in
$j$ Bernoulli trials. Thus $C B_{k-1}/(nq^{k-1})=o(1)$
for $A=0$. By (4),

$$
\log i_k \ge k\log n-\log(k!)
 +\binom{k}{2}\log q-o(a)
\ge \left(t-\frac{t^2}{2c}-o(1)\right)a\log a.
$$

Taking $c=1$ gives (2). For any fixed $\epsilon\in(0,1)$,
under the hypothesis of (2), a uniformly sampled independent set
$S$ therefore satisfies

$$
\Pr(|S|\le(1-\epsilon)a)
=\exp\bigl(-(\epsilon^2/2+o(1))a\log a\bigr).
$$

Indeed the log count in the denominator divided by $a\log a$
tends to $1/2$ by taking fixed $t$ arbitrarily close to one.
The numerator has limit $(1-\epsilon^2)/2$ by (1) and (2).
For the same reason, with probability proportional to
$a^{-u|S|}$ for fixed $0<u<1$, $|S|/a$ tends in probability
to $1-u$. The tilted exponent $(1-u)t-t^2/2$ has its unique
maximum there.

## A sufficient condition for a Ramsey improvement

Fix a single $0<t<1$. Suppose that for some $\delta>0$,
all sufficiently large triangle-free graphs with independence
number $a$ have

$$
\log i_{\lfloor ta\rfloor}
\le(t-t^2/2-\delta)a\log a.
$$

The lower bound implies

$$
\limsup_{a\to\infty}\frac{(R(3,a+1)-1)\log a}{a^2}
\le \max\left(t,\frac{t^2}{t^2+2\delta}\right)<1.
$$

It suffices that the assumed improvement hold for orders
above the displayed coefficient times $a^2/\log a$. This
condition is open here. Neither (3) nor (7) proves a strict
gap. The diagnostic and the remaining issue are recorded on
the problem page.
