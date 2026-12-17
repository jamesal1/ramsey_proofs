# Compensating the triangle term during deletion

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Information lemma](edge-information.md) · Exponent calculation

**Mathematical draft.** This argument needs independent review and has
not been formalized. The numerical tests concern local identities and
constants. The proof uses the [finite powered estimate](powered-excess.md),
the [weighted clique count](sparse-clique-moment.md), and the [sparse
transfer](sparse-threshold.md). For very large $t$ it uses the existing
[half product](uniform-sparse.md#inductive-estimate).

## Claims

Write $Q=\binom{t+k-2}{k-1}$ and $B=1-1/e$. For all sufficiently
large $k$ we obtain
$$
 t\ge k^{5/3}(\log k)^2\quad\Longrightarrow\quad
 R(k,t)\le Q B^k \exp(-k/20000). \tag{1}
$$
In particular this covers $t\ge k^{1.88}$. Put
$$
 \tfrac53 a+e^{-a}=e,\qquad
 a=1.496640478\ldots,\qquad
 \tau=\frac{5a/3+1}{a+1}=1.399641168\ldots .
$$
For some absolute $c,K>0$ the consequence is
$$
 \begin{aligned}
 t&\ge K k^\tau(\log k)^{2a/(a+1)}
 \quad\Longrightarrow\\
 R(k,t)&\le Q B^k
 \exp\left[-c\min\left\{k,
 \frac{t^a}{k^{5a/3-1}(\log k)^{2a}}\right\}\right].
 \end{aligned} \tag{2}
$$
In particular $t\ge k^{1.4}$ suffices eventually. This uses the
[transfer proof](sparse-threshold.md#transfer-proof) with
$\sigma=5/3,\lambda=2,A_0=1,d=1/20000$. For clarity about the
parameter extension, that proof needs $1<a<1.5$, $1.4<b<1.5$
where $b=5a/3-1=e-1-e^{-a}$. In its quadratic error the term
$100(e^{-a}-b-1)+a^2/2+8$ is still negative, $20au<1$, and
$b+100(2b+1)u<2$ for $u\le10^{-5}$. All other estimates there
are unchanged. The threshold log power comes from the starting
log power 2 and the balance against $k^2/t$.

The previous [unweighted path](sparse-drift.md) encounters a positive
triangle term. We instead adjust the weights **on the surviving
vertices** at every selection. The proof bounds the accumulated
change for this new process. It does not bound the sum of positive
triangle excesses along every unweighted path.

A [later graph-free formulation](feature-information.md#recovering-the-ramsey-lemma)
permits $A_0 k^{5/3}(\log k)^{2/3}$ for the starting threshold with
a sufficiently large constant $A_0$. Equations (1) and (2) above
record the original version.

## Available density estimates

It suffices to consider $k^{5/3}(\log k)^2\le t\le k^3$, using the
half product above this. Suppose a graph with no blue $K_k$ and no
independent $t$-set has order
$$
 n=\lceil Q B^k e^{-k/20000}\rceil,\qquad
 q=k/(Bt),\qquad M=(e/q)^k\exp(k^{1/2}).
$$
Then $k^{-3}\le q=o(1)$ and $\log(M/n)=k/20000+o(k)$ uniformly.
For $1\le i\le .3k$ every $i$-clique has at most $Mq^i$ common
neighbors. Indeed the finite powered bound at $(k-i,t)$ costs
$20k^2/t+10\log k<k^{1/2}$ beyond the unshifted log expression,
and the tangent in the [old density calculation](sparse-drift.md#keeping-the-density-bounded-on-exponentially-small-subsets)
is unchanged.

Use the looped adjacency matrix $A$, so $A_{ii}=1$ and a pivot
deletes its closed neighborhood. We have two bounds.

1. The initial uniform density is at most $1.1q$. Use (3) of the
   old density calculation with $D=.0001,\alpha=.005,\beta=.5$.
   Its proof requires only the displayed link caps, $\log(1/q)\to
   \infty$, and $\log(M/n)=k/20000+o(k)$.
2. For a fixed constant $C$, all pairs of sets $U,V$ of size at
   least $ne^{-100k}$ have cross density at most $(C-1)q$. Indeed
   apply the same calculation with $D=101,\alpha=.3,\beta=.6$.
   Use uniform centers in $U$ and the uniform vertex law on $V$ in
   the [sampling inequality](sparse-clique-moment.md#sampling-centers).
   The atom and clique probability bounds use only $|V|$, and the
   common neighbor ratio uses only $|U|$. Both are large enough.
   The diagonal costs at most $e^{100k}/n=o(q)$. For example
   $C=e^{520}$ suffices. Only constancy in $k,t$ matters.

We need the second bound for distributions. Suppose
$\sum_x\mu(x)^2\le e^{20k}/n$. Then (1) of the
[information lemma](edge-information.md#statement) holds. In fact a
law $\nu\le e^{10k}\mu$ has squared mass at most $e^{40k}/n$.
If a set of exceptional centers has $\mu$-mass above $e^{-k}$,
condition $\mu$ on that set, obtaining squared mass at most
$e^{22k}/n$. For either law the mass at atoms above $e^{80k}/n$
is at most $e^{-40k}$. Discard those atoms and renormalize.
The remaining probabilities are at most $2e^{80k}/n$.
Such laws are mixtures of uniform distributions on sets of size
$\lceil ne^{-100k}\rceil$ by the extreme points of the simplex
with coordinate cap $1/\lceil ne^{-100k}\rceil$ (two intermediate
coordinates would admit a perturbation). Hence the original two
laws have cross density at most $(C-1)q+2e^{-40k}<Cq$, a contradiction.

## The adjusted selection

At a current vertex law $\mu$, write $p=\mathbb E A_{xy}$ for its
density and $d_x=\mathbb E_i A_{ix}$ for its degrees. All independent
draws here use $\mu$. Assume $\max d_x\le2q$ on the support and the
squared mass bound just proved sufficient. Use the functions $u_x$
of the information lemma, with $\eta=k^{-1/3}\log k$. Define
$$
 b_x(i)=d_x+u_x(i),\qquad
 c_x=\frac{\mathbb E_i A_{ix}b_x(i)}{1-d_x},\qquad
 f_x(i)=(1-A_{ix})(1+b_x(i)+c_x).
$$
We have $|b_x|\le (2+C)q$, $|c_x|=O(q^2)$ and hence $f_x\ge0$ for
large $k$. The centering of $u_x$ gives $\mathbb E_i f_x(i)=1$
exactly. Further
$$
 \mathbb E_i f_x(i)^2\le 1+3q
$$
since $\mathbb E_i(f_x-1)^2=d_x+O(q^2)$. Set
$m_i=\sum_x\mu(x)f_x(i)$, which is positive since $d_i\le2q$
and the second factor of $f$ is positive. The surviving probability
law is $\mu_i(x)=\mu(x)f_x(i)/m_i$.

For $R_x(i)=A_{ix}-b_x(i)$ write
$f_x(i)-1=-R_x(i)+e_x(i)$, where
$e_x(i)=(1-A_{ix})c_x-A_{ix}b_x(i)$. Pointwise
$$
 |R_x(i)|=O(A_{ix}+q),\qquad |e_x(i)|=O(q(A_{ix}+q)).
$$
Also
$$
 \mathbb E_{x,y,i} A_{xy}(A_{ix}+q)(A_{iy}+q)=O(q^3). \tag{3}
$$
For the triangle part, fix $x$ with $d_x>q^2$. The normalized
restriction of $\mu$ to its neighborhood is at most $q^{-2}\mu$.
Apply (1) of the information lemma to bound the codegree by
$Cqd_x$ except for $y$ of $\mu$-mass at most $e^{-k}$.
For $d_x\le q^2$ use the bound $q^2$. Multiply by the edge indicator
and average, using $p\le2q$. The other terms follow from the degree cap.

Expanding $f_x f_y$, the two linear changes vanish in expectation.
The product of the centered changes is controlled by the
[information lemma](edge-information.md#statement), and all terms
containing $e_x$ or $e_y$ in that product cost $O(q^4)$ by (3).
Thus
$$
 \mathbb E_i [m_i^2 p(\mu_i)]
 =\mathbb E_{x,y,i} A_{xy} f_x(i)f_y(i)
 \le p+O(\eta q^3+q^4). \tag{4}
$$
This is where the power improvement enters. We can afford this
error over $t$ moves, since
$$
 t q^2\eta=O(1/\log k),\qquad t q^3=o(1). \tag{5}
$$

## Paying for the concentration of weights

Use the potential at $j$ selected vertices
$$
 F_j(\mu)=p(\mu)+\lambda_j\sum_x\mu(x)^2,\qquad
 \lambda_j=n\exp(-10k-4qj).
$$
Initially $F_0\le1.1q+e^{-10k}$. Whenever $F_j\le1.4q$ and $j\le t$,
the squared mass is at most $e^{20k}/n$ since $qt=k/B$.
In particular the largest atom is $o(q)$.

If $d_v>2q$ at a vertex of positive mass $w$, delete just that vertex
and renormalize, without increasing $j$. The new potential is
$$
 \frac{F_j-2wd_v+w^2-\lambda_j w^2}{(1-w)^2}\le F_j
$$
by $F_j\le1.4q$ and $\lambda_j>1$. This trimming eventually ends,
since the support is finite and the squared mass bound precludes
collapse to one vertex.

Otherwise take the adjusted selection above. Since
$\lambda_{j+1}(1+3q)\le\lambda_j$, (4) gives
$$
 \mathbb E_i[m_i^2 F_{j+1}(\mu_i)]
 \le F_j(\mu)+O(\eta q^3+q^4).
$$
The mean of $m_i$ is one, so its mean square is at least one.
Some pivot of positive mass thus has
$F_{j+1}(\mu_i)\le F_j(\mu)+O(\eta q^3+q^4)$.
All constants here are independent of the history. By (5), the
total increase is $o(q)$, closing the induction below $1.4q$.
Each pivot deletes its closed neighborhood. Repeating $t$ times
gives an independent $t$-set, contradicting the hypothesis and
proving (1). No count of individual deletion paths is used.

## A separate derivation of the starting estimate

The same method gives a useful strengthening of (1). For **every
fixed** $d>0$ one may replace $1/20000$ by $d$ for large enough $k$
depending on $d$. Here the only Ramsey input in the range
$k^{5/3}(\log k)^2\le t\le k^3$ is the elementary binomial bound.
This also provides a check against circular dependence on the transfer.

Take $h=k/t$, $M_*=(e/h)^k\exp(k^{1/2})$ and
$n=\lceil Q B^k e^{-dk}\rceil$. Every $i$-clique for $i\le .3k$
has at most
$$
 \binom{t+k-i-2}{k-i-1}
 \le \left(\frac{e(t+k-i)}{k-i}\right)^{k-i}
 \le M_* h^i
$$
common neighbors. The last step uses the tangent to $v\log(et/v)$
and $k^2/t<k^{1/2}$. Now $\log(M_*/n)=(d-\log B+o(1))k$.
The center sampling calculation with $\alpha=.3,\beta=.6$ gives the
following implication for each fixed $D>0$ and all sufficiently large
$k$ depending on $D$,
$$
 |U|,|V|\ge M_* e^{-Dk}
 \quad\Longrightarrow\quad
 d_A(U,V)\le e^{5D+3}h .
$$
Indeed the same clique product bound uses $3h(t+r)/k\to3$,
and $\log(1/h)\to\infty$ absorbs the fixed log loss in the atom
condition. The diagonal remains negligible.

Choose $D_0=d+1$ and $P=e^{5D_0+3}$. **First** fix $q=P h$.
The starting density is then at most $q$. Use
$\lambda_j=n\exp(-10k-4qj)$ as before. Under the potential bound
the squared mass is at most $e^{Lk}/n$, $L=11+4P$.
**After** fixing $P$, use the displayed cross estimate once more
with $D=D_0+L+50$. The two laws in the diffuseness check now have
squared mass at most $e^{(L+20)k}/n$. Discard atoms above
$e^{(L+40)k}/n$ and repeat the mixture argument. This gives (1) of
the information lemma for a fixed $C$, for instance $e^{5D+4}$.
There is no requirement that $C$ be small compared with $P$.
In particular the pivot weight second moment is
$1+d_x+O_C(q^2)\le1+3q$ eventually, so $L$ does not have to be
increased after choosing $C$.

Both estimates in (5) still hold since $P$ is fixed. The rest of the
selection proof is unchanged. Above $k^3$ use the same half product.
This argument gives no effective threshold uniform in $d$.

## Checks and scope

The [edge experiment](edge-information.md#local-verification)
checks the algebra of one refinement and the selection update.
The rational calculation
brackets the root at $5/3$ between $1.496640478$ and $1.496640479$,
and the output power between $1.399641168$ and $1.399641169$
(job `comptransfer1216a`, exit 0).
The two numerical checks do not establish the uniform error estimates.
