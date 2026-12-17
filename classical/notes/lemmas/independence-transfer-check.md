# Checking the off-diagonal Ramsey coefficient by random deletion

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

This is a second derivation of the asymptotic result. It uses the same common-neighbor restriction but dispenses with the piecewise potential and the induction on graph order. The only external mathematical input needed here is the clique-free independence theorem. The argument includes the triangle-free base case.

## A finite inequality

Let $G$ have $n>0$ vertices, average degree at most $U>0$, and at most $A$ common neighbors for each adjacent pair. Suppose that every nonempty induced subgraph $H$ satisfies

$$
\alpha(H)\ge |V(H)|\, b(d(H)),
$$

where $d(H)$ denotes average degree and $b$ is a nonnegative, decreasing (in the weak sense), convex function on $[0,\infty)$. For any $0<D\le U$,

$$
\boxed{\displaystyle
\alpha(G)\ge \frac{n}{U}e^{-(A+2)/D}
\left[\log(U/D)+D\,b(D+A+1)\right].} \tag{4}
$$

In particular $b=0$ is allowed. No degree cutoff is imposed on individual residual graphs.

### Proof

Run a continuous-time process. Each surviving vertex rings at rate one independently. When it rings select it and remove its closed neighborhood. At time $s$ let $H_s$ be the remaining graph. Define

$$
N(s)=\mathbb E|V(H_s)|,\quad M(s)=2\mathbb E|E(H_s)|,\quad q(s)=M(s)/N(s).
$$

The chain has finitely many states, and $N(s)>0$ at finite times since no ring has occurred with probability $e^{-ns}$. All derivatives below follow by conditioning on the current graph and summing the changes times their rates.

A vertex $v$ disappears at rate $1+d_v$. An edge $uv$ disappears at rate $|N[u]\cup N[v]|=d_u+d_v-|N(u)\cap N(v)|$, at least $d_u+d_v-A$. All degrees and neighborhoods here refer to the current graph. Consequently

$$
N'=-N-M,\qquad M'\le -2\mathbb E\sum_v d_v^2 + A M\le -2M^2/N+AM.
$$

The last inequality is Cauchy–Schwarz over pairs of outcomes and surviving vertices, with each vertex weighted by its outcome's probability. In particular $q$ is a ratio of expectations. We have

$$
q'\le -q^2+(A+1)q.
$$

Put $z(s)=U/(1+Us)$ and $y(s)=A+1+z(s)$. Then $y'=-z^2\ge -y^2+(A+1)y$ and $y(0)\ge q(0)$. Thus $q\le y$ by scalar comparison (the difference $q-y$ has derivative at most $(A+1-q-y)(q-y)$). Integrating $N'/N=-1-q$ gives

$$
N(s)\ge \frac{n e^{-(A+2)s}}{1+Us}.
$$

Stop at the deterministic time $T=1/D-1/U$. Each ring of a surviving vertex adds exactly one vertex to the selected set, so the expected number selected is

$$
\int_0^T N(s)\,ds\ge \frac nU e^{-(A+2)/D}\log(U/D).
$$

Every remaining vertex is nonadjacent to every selected vertex. Weighting outcomes by their residual orders, Jensen's inequality gives

$$
\mathbb E\alpha(H_T)\ge N(T)b(q(T))
\ge \frac{nD}{U} e^{-(A+2)/D} b(D+A+1).
$$

Empty outcomes have weight zero. Adding a maximum independent set of the remainder to the selected set works in each outcome. The expectation of the combined size is at most $\alpha(G)$, proving (4).

## Application and input check

For a strict improvement at each fixed clique size, OpenAI's Theorem 1.1 and the tangent continuation described below suffice. The stronger dependence on clique size uses the additional input cited below.

All logarithms are natural. For triangle-free graphs with $\alpha<t$, take $A=0$, $U=t$ (each neighborhood is independent), $D=\log t$ and $b=0$. Inequality (4) gives $\alpha\ge (1-o(1))n\log t/t$, establishing the coefficient $C_3=1$ directly.

For fixed $r\ge4$, [Davies et al., Theorem 1.7 and equation (1.4)](https://arxiv.org/pdf/2611.04297#page=6) give $b(x)=a_r f(x)$ for all nonempty $K_r$-free graphs, with $a_r\ge\kappa_1/r$ for an absolute $\kappa_1>0$. Their [equation (1.1)](https://arxiv.org/pdf/2611.04297#page=2) uses

$$
f(x)=\frac{x\log x-x+1}{(x-1)^2}
=\int_0^1\frac{1-u}{1-u+xu}\,du.
$$

Use $f(0)=1$ and $f(1)=1/2$. The integral shows positivity, monotonicity and convexity, and $f(x)\sim\log x/x$. Thus (4) can use the full constant $a_r$ from (1.4). For any coefficient $c_r$ satisfying only (1) in the original note, the same calculation works with $b$ equal to $c_r\log x/x$ above a sufficiently large fixed cutoff and its tangent below it. Indeed on the interval from $x_0$ to the cutoff the tangent is below the convex curve, and its intercept tends to zero, so the elementary independence bound covers $[0,x_0]$.

For a $K_r$-free graph with $\alpha<t$, bound degrees by the preceding Ramsey number and adjacent common neighborhoods by $A=R(r-2,t)-1=O_r(t^{r-3})$. Fix $\varepsilon>0$ and use

$$
U=(C_{r-1}+\varepsilon)t^{r-2}/(\log t)^{r-3},\qquad D=t^{r-3}(\log t)^2.
$$

The induction hypothesis makes $U$ valid for all sufficiently large $t$. Then $A/D=o(1)$, $D/U=o(1)$ and

$$
\frac{\log(U/D)}{\log t}\to1,\qquad
\frac{D b(D+A+1)}{\log t}\to (r-3)a_r,\qquad
e^{-(A+2)/D}\to1.
$$

Hence (4) applied at $n=R(r,t)-1$ yields

$$
\limsup_{t\to\infty}\frac{R(r,t)(\log t)^{r-2}}{t^{r-1}}
\le \frac{C_{r-1}+\varepsilon}{1+(r-3)a_r}.
$$

Take $\varepsilon\downarrow0$. For $r=4$, $A=t-1$ and the two terms inside the brackets of (4) are $\log t-3\log\log t+O_\varepsilon(1)$ and $(a_4+o(1))\log t$. There is no assumption that the graph's actual degree approaches $U$.

## Audit of the first proof

- The tangent below $D$ has slope greater than that of $c\log x/x$ by $(1-c)/D^2$. The displacement to the left is negative, giving the required minorant.
- Counting the loss of an edge by the union of closed neighborhoods gives the same mean loss as in the first proof. The covariance correction from irregular degrees helps since the potential is decreasing.
- In the deletion inequality the coefficient of $F'(d)$ is at most $-d(d-A-1)$. Multiplying by the negative derivative reverses this comparison. Empty residuals contribute zero to both the order and the tangent correction.
- Both methods use fixed $r$ and let $t$ grow. Neither supplies a uniform error bound as $r$ grows. The second derivation checks the transfer argument assuming the cited theorem. It does not reprove that theorem or establish priority.
