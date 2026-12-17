# Conditioning first on a common column

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Proof flow · [Terminal information](terminal-edge-information.md) · [Ramsey application](common-column-divisor.md)

**Mathematical draft.** In the sparse graph experiment it helps to
observe a common neighbor before estimating how much information is
lost. A pair with many common neighbors starts the repeated experiment
with less information. A pair with few gets a cheaper normalization
in each observation. The two effects together remove the factor
$\sqrt{1+\log C}$ in the [previous edge estimate](terminal-edge-information.md#sparse-tables-and-diffuse-tests).

## Statement

Let $j\to\infty$, $2\le C\le j^b$ for fixed $b\ge1$. Work with two
finite nonnegative tables $a_x(i),b_y(i')\le j^b$ on row laws
$\mu,\nu$ and column laws $\lambda,\lambda'$. Require both row and
column means at most two. For each table require the diffuse condition
$$
 \lambda\{i:\mathbb E_{x\sim\mu'}a_x(i)>C\}\le e^{-j/2}
 \qquad(\mu'\le e^{10j}\mu),
$$
and similarly on the other side. Take the same separate predictors
as in the [terminal estimate](terminal-edge-information.md#proof-of-the-residual-estimate).
Write $\alpha,\beta$ for the original laws of $(X,Z),(Y,W)$ with
their labels, and $p_z,r_w$ for the posterior mean profiles clipped
above at $C$. Let $\xi$ be any coupling of the columns. Set
$$
 K=\langle\mathcal P_\lambda(a_X-p_Z),
           \mathcal P_{\lambda'}(b_Y-r_W)\rangle_\xi ,
$$
where $\mathcal P$ subtracts the column mean and the two functions
are lifted to the respective coordinates.

Let $\pi$ be a subprobability on labeled pairs with marginals
dominated by $\alpha,\beta$ and $\pi\le T(x,y)\,\alpha\otimes\beta$.
Assume $0\le T\le j^b$ and for some $D\ge1$,
$$
 \int T\,d(\mu'\otimes\nu')\le D
 \qquad(\mu'\le e^{3j/4}\mu,\ \nu'\le e^{3j/4}\nu)
$$
for probability laws. Then
$$
 \boxed{\displaystyle \int K_+\,d\pi
   \lesssim_b C\sqrt{\frac{\log j}{j}\big(1+\log_+(D/C)\big)} .} \tag{1}
$$
Here $\log_+ x=\max(0,\log x)$. The same bound holds for unlabeled
tests using the deterministic predictions averaged over each row's
own label, by independent labeling and Jensen. For adjacency $A$
with both tables dominated by $A/q$, degrees at most $2q$, and
the [graph diffuse bound](edge-information.md#statement), take
$T=A/(2q)$, $D=C$ as in the terminal estimate. Thus (1) gives
$O(C\sqrt{\log j/j})$ even for polynomially growing $C$.

## Profiles of equal mass

Replace each of $a_x,p_z,b_y,r_w$ by itself plus three minus
its own column mean, writing the results as $a,p,b',r$ respectively.
All four are at least one and have mean three. Because the old
predictions have mean at most two, this transformation is valid
also for them. The differences give exactly the centered residuals.
Write
$$
 H=\langle a,b'\rangle,\quad L=\langle a,r\rangle,\quad
 R=\langle p,b'\rangle,\quad G=\langle p,r\rangle,\qquad
 V=H+L+R+G,\quad K=H-L-R+G.
$$
All products are under $\xi$. Exclude pairs where the original
raw overlap exceeds $2C+1$, at exponentially small integral cost
by the [raw overlap argument](terminal-edge-information.md#proof-of-the-residual-estimate).
On remaining pairs $4\le V\le 50C$. Indeed $H\le2C+22$ and each
of $L,R,G$ is at most $3(C+3)$.

Restrict to $K>0$, and split into $U\le V<2U$ for dyadic $U$.
In a given part let $m$ be its mass and $P$ its normalized law.
Ignore parts with $m<e^{-j/8}$ at exponentially small total cost.
The following experiment is conditional on this part. Its length
$n$ will be the same for all parts.

## A first observation and the information it leaves

Sample $J$ with density $(a+p)(b'+r)/V$ relative to $\xi$.
Write $F_0=(Z,W,J)$. We claim
$$
 I_P(X;Y\mid F_0)
 \le \mathbb E_P\log T+\log\frac{100}{mU}. \tag{2}
$$
For a reference joint law on labeled pairs and $J$ take density
$(a+p)(b'+r)/Z_*$ relative to $\alpha\otimes\beta\otimes\xi$,
where $Z_*$ normalizes the law. For each column,
$\mathbb E_\alpha(a+p)\le10$ by the column mean bound, averaging
the posterior and padding by at most three twice. The same holds
on the other side. Thus $Z_*\le100$. Under this law the two
endpoints are independent given $F_0$. The density ratio of the
experiment to this law is at most $100T/(mU)$. Divergence bounds
the conditional mutual information from above, proving (2).
The term $-\log U$ will cancel the large test cost on high overlaps.

## Subsequent observations

Given both labels, use the following nonnegative products as
unnormalized observation masses. The first line is a density on
the original column pair space. The other three are distinct atoms.

| Outcome | First factor | Second factor |
|---|---:|---:|
| column pair under $\xi$ | $a$ | $b'$ |
| first extra atom | $2U-L$ | $1$ |
| second extra atom | $1$ | $2U-R$ |
| third extra atom | $G$ | $1$ |

Since $L$ uses only the first row and the known second label,
and $R$ only the second row and first label, every factor depends
on just one unknown endpoint. Each extra mass is positive on the
respective conditional marginal support by $V<2U$. This remains
true when the endpoints are recombined independently given a history.
The total mass is
$$
 D_{XY}=4U+K.
$$
For the product of the two endpoint posteriors given any history
$F_i$ consisting of $F_0$ and the first $i$ subsequent observations,
the mass is
$$
 \bar D_i=4U+
 \langle\mathbb E[a-p\mid F_i],\mathbb E[b'-r\mid F_i]\rangle.
$$
Use $n$ conditionally independent subsequent draws given the
labeled pair, normalized by $D_{XY}$. The [one-observation identity](square-root-information.md#a-one-observation-information-identity)
applies after dividing the reference measure by four and multiplying
the product densities by four. Since $0<K<2U$,
$\log(D_{XY}/(4U))\ge K/(6U)$ and
$\log(\bar D_i/(4U))\le(\bar D_i-4U)/(4U)$.
Telescope and use Jensen up to the final history $F_n$. With
$\Delta=I_P(X;Y|F_0)-I_P(X;Y|F_n)$ this gives
$$
 m\mathbb E_P K
 \le \frac{6mU}n\Delta+
 \frac{3m}4\left(\mathbb E_P\|\mathbb E[a-p|F_n]\|_2^2+
 \mathbb E_P\|\mathbb E[b'-r|F_n]\|_2^2\right). \tag{3}
$$
In particular the predicted means cost no factor of $U$.

## Terminal law and summation

Assume $n=O_b(\sqrt j)$. Each observation including $J$ has density
at most $j^{O_b(1)}$ relative to its fixed probability reference.
Use the two channel references and the observation references on
histories. The channel likelihood costs are each at most $j/8$.
The joint density of $(X,Y,F_n)$ relative to $\mu\otimes\nu$
times the history reference is at most
$m^{-1}j^b e^{j/4+O_b((1+n)\log j)}\le e^{3j/8+o(j)}$.
Except on histories of mass at most $e^{-j/8}$ the history density
is at least $e^{-j/8}$, so each endpoint posterior is dominated
by its row law times $e^{3j/4}$. Comparing the joint posterior
to the product tilted by $T$, exactly as in the
[terminal inequality](terminal-edge-information.md#a-general-information-inequality),
gives
$$
 I_P(X;Y\mid F_n)\ge \mathbb E_P\log T-\log(D+o(1)).
$$
On exceptional histories use the polynomial bound for the product
integral, then Jensen. Together with (2) this yields
$\Delta\le\log(200D/(mU))$. Consequently
$$
 \sum_U mU\Delta\ \lesssim\ C(1+\log_+(D/C)). \tag{4}
$$
For example, set $s=U/(50C)\le1$. Bound the log above by
$\log4+\log_+(D/C)+\log(1/s)+\log(1/m)$. Use $\sum m\le1$,
$s\log(1/s)\le1/e$, $m\log(1/m)\le1/e$ and $\sum_U s\le2$.
This avoids any loss for the number of scales.

For the predicted means use **one refinement for all parts**.
Given $(X,Z)$, simulate the retained subprobability of the partner,
using a failure flag for missing mass. On success append the scale,
the partner label and all observations. Use a fair flag, uniform
scale, original partner label marginal and the fixed observation
references. The additional log cost is $O_b((1+n)\log j)$ by the
pointwise test bound, the number of scales and the observation
bounds above. The same holds in the other direction. Thus the
[refinement inequality](terminal-edge-information.md#proof-of-the-residual-estimate)
bounds the sum of both squared terms in (3), weighted by $m$, by
$O_b(C(1+n)\log j/j)$. Indeed centering is contractive, and replacing
the clipped prior by the true prior costs an exponentially small
error after summing, by marginal domination.

We may cap $D$ at $j^b$. Choose
$n=\lceil\sqrt{j(1+\log_+(D/C))/\log j}\rceil$.
Combining (3) and (4) proves (1). The first observation and the
extra atoms are used only in proving the estimate. The survivor
weights themselves are unchanged.

## Cost of keeping the full transcript

There is a limitation specific to reporting these observation outcomes.
Take fixed $C$, $q=o(1)$, $1/q$ polynomial in $j$, the graph
hypotheses above, and the first raw table $a_x=A_{x\cdot}/q$.
Consider a retained part of mass $m\ge e^{-j/8}$ on which
$d_x=\mathbb E_i A_{xi}\ge c q$ for a fixed $c>0$. One may
restrict to those rows before forming the part. Then for
$n=O(\sqrt j)$ subsequent outcomes $O_1,\ldots,O_n$,
$$
 I_P(X;O_1,\ldots,O_n\mid F_0)
 \ \ge\ n\left(\frac{c}{300C}\log(1/q)-O_C(1)\right). \tag{7}
$$
Indeed at history $F_i$ test the event that $O_{i+1}$ is a column
pair and the first column is adjacent to $X$. Under the joint law
its conditional probability is at least $c/(300C)$, since
$b'\ge1$, the padded first row dominates $A_{x\cdot}/q$, and
$4U+K\le6U\le300C$. Under the product of the two conditional
marginals of $X$ and $O_{i+1}$, its probability is at most
$Cq+j^{O_b(1)}e^{-j}$ except on histories of mass at most $e^{-j/8}$.
This follows from the same posterior likelihood bound at every
prefix, the graph diffuse hypothesis, and the polynomial density
of the column part of the next observation. Apply the binary
divergence bound $p\log(1/p_0)-\log2$ for event probabilities
$p,p_0$, average and use the chain rule. The same proof works
with the second endpoint when its raw table is adjacency as well.

Thus a lossless report still carries order $\log j$ nats per
outcome at polynomial sparsity on such parts. This leaves open
a cheaper report preserving just the prediction gain, another
experiment, or weights that bypass these predictors.

Finite checks
cover the two likelihood comparisons, the normalizers and the
conditional telescoping inequality on small examples.
