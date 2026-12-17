# Four-cycles, degree fluctuations and blocks of extensions

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft. All graphs are triangle-free. Write $C_4(G)$ for the number of unoriented four-cycles, counted once each. The argument below gives a degree and codegree correction to the triangle-free independence bound, then applies it to the [uniform residual graphs](fixed-size-residuals.md). The two variance questions involve different probability spaces.

## A correction to the independence bound

Let $n,d,\Delta$ be the order, average degree and maximum degree. Put
$$
V_0=\frac1n\sum_v(d_v-d)^2,\qquad
Q_0=\frac1n\sum_{v\ne w}|N(v)\cap N(w)|^2
=\frac{\sum_v d_v(d_v-1)+8C_4(G)}n .
$$
Pairs are ordered. The linear term counts paths of length two and each four-cycle gives eight ordered choices of opposite pairs and their two distinct common neighbors.

For $d\to\infty$, with no bound required on $\Delta/d$, we obtain
$$
\boxed{\displaystyle
\alpha(G)\ge(1-o(1))
\frac{n\log d}{d-\frac{2V_0}{3\Delta}-\frac{Q_0}{6\Delta^2}}.} \tag{1}
$$
In particular if $\Delta=O(d)$ and $\alpha\sim n\log d/d$, then $V_0=o(d^2)$ and $C_4(G)=o(nd^3)$. The denominator is at least $d/6$ since $V_0\le d\Delta$ and $Q_0\le d\Delta^2$.

### Proof by following the degree variance

Use rate-one closed-neighborhood deletion. At time $s$ write $N$ for expected surviving order and use angle brackets for expectation of a sum over surviving vertices divided by $N$. Set $q=\langle d_w\rangle$, $V=\langle(d_w-q)^2\rangle$, $f=n/N$. Let $c_{wv}$ be current codegree for distinct vertices and $Q=\langle\sum_{v\ne w} c_{wv}^2\rangle$. We have
$$
N'=-(1+q)N,\qquad f''=3f'-2f-2fV.
$$
The exact derivative of the variance is
$$
V'=Q-\langle(d_w-q)^3\rangle
-2\left\langle(d_w-q)\sum_{u\sim w}(d_u-1)\right\rangle. \tag{2}
$$
Indeed a vertex disappears at rate $1+d_w$. The derivative of the normalizing factor cancels the mean part of this rate, leaving the third central moment. The moving center contributes zero. If $v$ rings and $w$ survives, its degree drops by $c_{wv}$. Adjacent pairs have zero codegree, and summing $c_{wv}$ over distinct $v$ gives $\sum_{u\sim w}(d_u-1)$. Expanding the square gives (2).

The third moment is at most $(\Delta-q)V$. In the last term write $d_u-1=(d_u-q)+(q-1)$. The average of products of centered degrees summed over oriented edges is at most $\Delta V$ by $2xy\le x^2+y^2$, and $\langle(d_w-q)d_w\rangle=V$. Thus
$$
V'\ge Q-(3\Delta+q-2)V.
$$
Differentiate $W=fV$. Since $f'=(1+q)f$, the extra $q$ cancels, giving
$$
W'\ge fQ-3\Delta W\ge Q_0 e^{-4(\Delta+1)s}-3\Delta W.
$$
For the last inequality each initial ordered path or cycle survives whenever no clock rings in the union of the original closed neighborhoods of its at most four vertices. That union has order at most $4(\Delta+1)$. Also $N\le n$ and $f\ge1$.

Let $w(s)$ solve $w'+3\Delta w=Q_0 e^{-4(\Delta+1)s}$, $w(0)=V_0$. Then $W\ge w\ge0$. Direct integration gives
$$
2\int_0^\infty e^{-3s}w(s)\,ds
=\frac{2V_0}{3\Delta+3}+
\frac{2Q_0}{(3\Delta+3)(4\Delta+7)}
=:B .
$$
The integral beyond $s_0=(\log d)/d$ is $o(d)$ uniformly, since
$w(s)\le(V_0+Q_0/(\Delta+4))e^{-3\Delta s}$.
Therefore $(e^{-3s}f')'\le-2e^{-3s}w(s)$ gives
$f'(s)\le e^{3s}(1+d-B+o(d))$ for $s\ge s_0$. Up to $s_0$ use $f'(s)\le e^{3s}(1+d)$, hence $f(s_0)=O(\log d)$. For $s\le1/\log d$ after $s_0$ we get
$$
f(s)\le O(\log d)+(d-B+o(d))s.
$$
The expected number of selected vertices is at least the integral of $n/f(s)$ over $[s_0,1/\log d]$. The logarithm arising from this integral is $\log d-O(\log\log d)$ since $d-B\ge d/6$. Replacing $B$ by $2V_0/(3\Delta)+Q_0/(6\Delta^2)+o(d)$ proves (1).

### Finite comparison

There is also a finite version without an asymptotic error. The exact equation $f''-3f'+2f=-2W$, with initial values $1,1+d$, gives
$$
f(s)\le F(s)=e^s(1+d(e^s-1))
-2\int_0^s(e^{2(s-u)}-e^{s-u})w(u)\,du.
$$
The kernel is nonnegative and $F\ge f>0$. Hence
$$
\alpha(G)\ge n\int_0^\infty\frac{ds}{F(s)}
\ge n\int_0^1 \frac{x\,dx}{d+(1-d)x}.
$$
The last integral is Shearer's function $(d\log d-d+1)/(d-1)^2$ by substitution $x=e^{-s}$, with continuous endpoint values. The second inequality is strict whenever $V_0+Q_0>0$. A strict real-valued improvement need not change an integer bound.

## What the last two vertices reveal

Take a uniform independent $k$-set, randomly order it and reveal the first $k-2$ vertices $P$. In $H=G-N[P]$ the last pair $u,v$ is a uniform nonedge. With $D=d_H(u)+d_H(v)$ and $C=c_{uv}(H)$ the final available order is
$$
X_k=|H|-2-D+C.
$$
Consequently
$$
\operatorname{Var}X_k=
\operatorname{Var}(\mathbb E[X_k\mid P])+
\mathbb E[\operatorname{Var}(D\mid P)+\operatorname{Var}(C\mid P)
-2\operatorname{Cov}(D,C\mid P)]. \tag{3}
$$
Prefixes are weighted by the number of completions. The raw second moment of $C$ is $|H|Q_0(H)$ divided by twice the number of nonedges of $H$. A four-cycle count cannot be added as an independent variance contribution.

## A growing block of final vertices

Assume the interior count profile (P) of the [fixed-size note](fixed-size-residuals.md) with $a=\alpha(G)$, $p=\log a/a$. Fix $0<u<v<1$. For all but $o(a)$ ranks $k\in[ua,va]$, take a uniform independent $k$-set $S$ and erase a uniformly chosen $m$-subset $B$ of it, where $1\le m\le C/\sqrt p$ for any fixed $C$. Put $P=S\setminus B$ and $X(A)=|G-N[A]|$. With $R=R_k=\mathbb E X(S)$,
$$
\boxed{\displaystyle
\mathbb E\left[(X(P)-X(S)-mpR)^2\right]=o(m^2p^2R^2).} \tag{4}
$$
In particular $\mathbb E\operatorname{Var}(X(S)\mid P)=o(m^2p^2R^2)$ by predicting $X(S)$ with $X(P)-mpR$. At the largest block scale this also follows from the earlier total variance restriction. For smaller blocks it is stronger. The restoration law itself includes control of simultaneous contacts.

### Moment preparation

Discard ranks where the relative variance at any of $k-4,\ldots,k+4$ is not $o(p)$, using (6) of the fixed-size note on a slightly larger interval. This discards $o(a)$ ranks by choosing a threshold tending to zero slowly. For the remaining ranks, (3) of that note and its edge moment bound give $R_{k+j}\sim R$ for $|j|\le4$. Here $R/a$ grows at least as a fixed positive power of $a$.

For $r=1,2,3,4$ put $j=k-r$ and take a **uniform** independent $j$-set with residual $H$ of order $X$. Then
$$
\mathbb E_j X^{r+1}\sim R^{r+1}.
$$
Indeed the mean number of ordered extensions of length $r+1$ is $\prod_{l=j}^k R_l\sim R^{r+1}$. It is bounded below by $\mathbb E_j(X-(r+1)(a+1))_+^{r+1}$. The triangle inequality for the $L^{r+1}$ norm gives the upper bound on the moment, and Jensen gives the lower bound. Thus $(X/R)^{r+1}$ is uniformly integrable since it converges in probability to one and its mean tends to one.

The localized contact inequality (5) of that note gives, except with probability $O(a^{-20})$,
$$
\Delta(H)\le C_{u,v}\,p\max(X,R).
$$
To see this, cover $X\le R$ by one bin with upper endpoint $R$ and $X>R$ by doubling bins up to $n$. Apply (5) with $\lceil\log a\rceil$ contacts at each endpoint $x$ and threshold $C_{u,v}px/2$. The expected exceptional count on a bin is at most $n(2/(eu C_{u,v})+o(1))^{\log a}$ by Stirling. Increase the constant as necessary. Polynomial quantities of degree at most ten in $a$ are unaffected by this exception at the scales below.

By (1) of the fixed-size note, $d(H)\sim pX$ and $\alpha(H)\sim a-j\sim X\log d(H)/d(H)$ in probability. Thus (1) here implies
$$
\sum_{z\ne w}c_{zw}(H)^2=o(X(pX)^3)
$$
in probability on typical graphs. To pass this estimate through moments of order $r+1$ we will use the sharper deterministic bound $\sum_{z\ne w} c_{zw}^2\le X\Delta(H)^3$ and, where needed, one further moment of $X$. In fact for all $r\le4$ the same ordered-extension argument gives $\mathbb E_j X^{r+2}\sim R^{r+2}$ and uniform integrability at that exponent, using also $R_{k+1}$.

### Erasing selected contacts

For nonempty $A\subseteq S$, let $Z_A$ count exterior vertices whose contacts with $S$ are exactly $A$. Then
$$
X(P)-X(S)=m+\sum_{\varnothing\ne A\subseteq B}Z_A.
$$
For a random $r$-subset $A$ of $S$, double-counting pairs $(S,A)$ gives
$$
\mathbb E Z_A=
\frac{\mathbb E_j\sum_z\binom{d_H(z)}r}{\binom kr i_k/i_j},\qquad
\mathbb E[Z_A(Z_A-1)]=
\frac{\mathbb E_j\sum_{z\ne w}\binom{c_{zw}(H)}r}{\binom kr i_k/i_j}. \tag{5}
$$
Indeed erase $A$ first. In the inverse count the vertices to reinsert belong to a neighborhood or a common neighborhood in $H$, hence are independent. The denominator is $\prod_{l=j}^{k-1}R_l/r!\sim R^r/r!$.

For $r=1$ the private-contact count has the degree law of a uniform marked surviving vertex at rank $k-1$. Degree concentration in the fixed-size note, the maximum-degree tail above and $\mathbb E_{k-1}X^3\sim R^3$ imply $\mathbb E(Z_A-pR)^2=o(p^2R^2)$. Summing over $m$ singleton choices costs at most $o(m^2p^2R^2)$ in squared norm, without assuming independence.

For $r=2,3$ the numerator of the second identity in (5) is bounded by $\mathbb E_j[\Delta(H)^{r-2}\sum c_{zw}^2]$. The four-cycle estimate and uniform integrability at exponent $r+2$ make this $o(p^{r+1}R^{r+2})$. The first identity gives $\mathbb E Z_A=O(p^r R)$, negligible compared with $p^{r+1}R^2$ since $pR\to\infty$. Thus $\mathbb E Z_A^2=o(p^{r+1}R^2)$. By Cauchy the sum over $\binom mr$ choices has second moment $o(m^{2r}p^{r+1}R^2)=o(m^2p^2R^2)$ since $m^2p$ is bounded.

For contacts of size at least four let $Z$ be the number restored. Equation (5) gives $\mathbb E Z_A=O(p^4R)$ for $r=4$. Each vertex with five or more contacts needs at least five prescribed vertices erased, of probability at most $(m/k)^5$. Since every restored exterior vertex touches $B$ and $\Delta(G)\le a$,
$$
\mathbb E Z^2\le ma\,\mathbb E Z
\le ma\left(O(m^4p^4 R)+n(m/k)^5\right)=o(m^2p^2R^2).
$$
Indeed after division the terms are $O(\sqrt p\,a/R)$ and $O(a^2/(R^2\log^4 a))$ using $n\le a(a+1)$. Finally $m=o(mpR)$. Adding the bounds in mean square proves (4).

## What remains open

The common-neighbor contribution cannot be treated as an uncancelled variance bonus. Near equality forces a small four-cycle count on the $nd^3$ scale, and typical ranks have predictable restoration even for growing blocks. Neither condition excludes sparse common-neighbor distributions. A contradiction still requires a lower bound incompatible with these conditions or a different restriction on the variance between prefixes. No improved Ramsey coefficient follows here.
