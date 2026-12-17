# The fixed-dimensional input for slow incident rows

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Application](slow-incident-geometry.md)

## Scope and status

The cost slack in the application allows a growing number of
independent batches. This gives a direct reduction to the proof of
OpenAI's [Sharp Logarithmic Exponents for Fixed Off-Diagonal Ramsey Numbers, §§3–4](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/paper.pdf).
The source references below use that pinned revision. Its
Lemma 3.1 has power assumptions tied to a fixed parameter.
We use its geometric and moment arguments with their scale
comparisons checked below. There is no invocation of its theorem
with a varying exponent.

[Cinna Davis's sparse-pair note](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/sparse-pairs/)
motivated the scale audit and the two validation steps. The
constant-batch modification there is unnecessary here. This
is a mathematical reduction relying on the preprint's
arguments for the rich-line theorem, geometric decomposition
and moment enumeration. Those arguments are external inputs.
We checked the parameter dependence, without an independent proof
or formal verification of those inputs.

## The needed statement

Let $q$ be prime, $\sigma=\log q$, $Y=\log\sigma$,
$W\ge Y$, and
$$
 W^3\le K\le C\sigma W^{-13},\qquad P=K Y^3.
$$
Fix projective dimension $j\in\{2,3,4,5\}$. Suppose
$S\subseteq U$ and $T\subseteq V$ are nonempty sets in opposite
point systems, the domains $U,V$ known, and
$$
 |S||T|\ge q^{j+1}e^{-b},\quad 0\le b\le CK,\qquad
 \frac{e(S,T)}{|S||T|}\le\frac{\tau}{q},\quad
 0<\tau\le C W^{-3}.
$$
Put $x=\log(|U|/|S|)$, $y=\log(|V|/|T|)$. With fresh public
randomness and failure $e^{-\Omega(q)}$, one can describe
subsets of $U,V$ of sizes $O(q^{j+1}/|T|), O(q^{j+1}/|S|)$
capturing $.99$ of $S,T$ respectively. The cost is
$O(qP(x+y+Y))$ nats. All constants may depend on the fixed
$C$. They are independent of $W$ and the ambient dimension
before the recursion reached these four leaf dimensions.

## Scale substitution in the proof

Use an ambient dimension bound of five. In the notation of
[§4, equations (4.1)–(4.2), source label `learn:scale-use`](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/03-learning.tex),
take
$$
 R=2\lceil Y^2\rceil,\quad L=P/R,\quad
 p=2\lceil 5000\sigma/P\rceil,\quad
 \chi=P/100,\quad \xi=L/100,\quad t_*=(100p)^{-1}.
$$
Here $R$ counts independent Poisson batches, each with mean
$qL$, so $L$ need not be integral. The following comparisons
hold uniformly, including after fixed changes of the constants
in $b,\tau$.
$$
 \begin{aligned}
 P/\sigma&=O(W^{-10}),&
 p&\to\infty, & \log(p+2)&=O(Y)=o(R),\\
 L&\asymp KY,& Y/L&=O(1/K),&
 R\log(2L)/P&=O(Y/L),\\
 (b+P\tau)/L&=O(1/Y+Y^2/W^3)=o(1),&
 pP&\ge 10000\sigma,& R e^{-.95L}&=o(1).
 \end{aligned}
$$
Thus even the root selection in the original Lemma 4.5 applies
unchanged. The checks below specify where these comparisons are
used, including the reductions before (4.2) is invoked.

### Geometry

See [§3, Lemmas 3.1–3.3 and 3.6–3.8 and Propositions 3.4–3.5](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/02-geometry.tex).
Use the smaller side $n=|S|\le |T|$, exchanging roles if needed.
The one-sided conclusion sought first is a set of size $n e^{O(P)}$
in $U$ covering at least $c n$ points of $S$ for a fixed $c>0$,
with cost $O(qP(x+y+P))$.

* In `geom:validation`, `geom:produced-test` and
  `geom:projection`, mixing gives $q e^{-b}/O(1)\le n\le
  O(q^{(j+1)/2})$. The cut on the opposite side concentrates
  since $q/|T|=o(1)$. For $j=4,5$ the collision loss divided by
  $n$ is $O(q^{(3-j)/2})$. Each projection changes $b$ by
  $O(1)$ and $\tau$ by a constant factor. Repeated intersections
  have contraction at most $e^{O(P)}q^{(3-j)/4}\le
  q^{-1/4+o(1)}$. Thus only a bounded number of recursive calls
  occur. Validation uses $\tau=o(1)$ and $b=O(P)$.
* In `geom:preparation` enumeration for $n\le100qP$ costs
  $O(\sigma+n(x+1))$. In dimension three the large-cell branch
  passes to a plane, increasing $b$ and the domain gaps by at
  most $O(Y)$ and multiplying $\tau$ by a constant. Lifting
  pays a size factor $O(\sigma)e^b=e^{o(P)}$. The plane-list
  and residual branches give the prepared set $S'$ of size
  $n'\ge n/2$ with the original cell bounds. The number of bits
  for the list stays $O(q)$.
* For `geom:rich-lines`, `geom:radial`, `geom:overlap`,
  write $n=q^{1+v}$ and $g=(v-1/2)\sigma$. The rich-line step
  is needed only if $g>P/10000$ and the radial strength $a$
  exceeds $e^{-g/20}$. With $M=n'a/q$ the lower margins for
  $M/n^{1/3}$ and $M^2/K_p$ (the source plane cap $K_p$)
  are exponential in $g$, hence divergent. Also
  $g\le\sigma/2+O(1)$ by mixing and $a\le2$, giving
  $q/2\le n/M\le C q e^{g/20}\le C' q^{41/40}$. Thus the
  polynomial degree $O(\sqrt{n/M})$ is $o(q)$.
  The source's incidence counts then apply. Polynomial factors
  in $\sigma$ cost $e^{o(P)}$. For the stronger overlap bound,
  $\log(1/t_*)=O(Y)=o(P)$. When $(v-1)\sigma\ge-4P$
  this gives $g\ge\sigma/2-4P$ and $t_*\gg e^{-g/20}$.
  On the other side of that split the direct degree estimate
  suffices. In dimension two the overlaps are zero.

These are the prepared inputs (4.3)–(4.5) of §4. In particular,
with $B=q^j/n'$, $B^{-1}\le e^{-P}$ by mixing and $P=o(\sigma)$,
and $q/n'<1/(50P)$ whenever enumeration did not apply.

### Sampling

Use [§4, Proposition 4.1 and Lemmas 4.2–4.7](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/03-learning.tex).

* In `learn:regular-pencils` and `learn:empty-exceptional`,
  the static regularity error vanishes since $\xi\to\infty$.
  The signal has scale at least $c B e^{-b-8P\tau}$.
  The discarded $B e^{-.95L}$ is negligible against it,
  $R e^{-.96L}=o(1)$, and the bad-mass bound
  $O(\exp(b+8P\tau-10^{-4}P))$ is $o(e^{-8P\tau})$.
* For `learn:second-moment` the excess exponent
  $2\chi+O(R+Y)$ is $.02P+o(P)$ and $R\log(2L)=o(P)$.
  For `learn:high-moment` the singleton estimate uses
  $R/2\ge200$ and the same logarithmic budget. The residual
  root step loses at most $O(p R e^{-cR})=o(1)$ for fixed
  $c>0$. The direction and batch ledger in the original proof
  counts $O(p)$ entries, each with polynomial overhead in
  $p,\sigma,P,R$. The total overhead $e^{O(pY)}=e^{o(pP)}$
  leaves its normalized high moment bound $e^{-.1pP}$.
* In `learn:row-success`, the high-moment tail at the signal
  threshold is at most $\exp(-.1pP+O(p(b+8P\tau+1)))\le
  q^{-50}$. This pays for the union over the ambient points
  in dimensions two and three. The training-point error
  $e^{-\Omega(P)}$ is $o(e^{-8P\tau})$. These probabilities
  are subtracted from the probability of the good signal event.
  The resulting success probability is at least $c e^{-8P\tau}$.
  In `learn:implementation` the additional log proposal cost
  $O(P\tau+1)$ fits within $O(qP(x+1))$ for the sampled row
  of length at most $2qP$. Exponentially many proposals on this
  last cost scale yield failure $e^{-\Omega(q)}$.

This proves the stated one-sided intermediate conclusion by
the proof of Lemma 3.1. The power restrictions on $K_*$ and
$\tau$ enter that proof through the scale estimates above.
All recursion depths within these two source sections are
bounded independently of the original dimension.

### Removing the extra term in the message length

If $x+y<P$ use $A=U$. Otherwise use the one-sided description
as $A$. Either way $|A\cap S|\ge c|S|$,
$|A|/|A\cap S|\le e^{O(P)}$ and the cost to this point is
$O(qP(x+y+Y))$. Validate into $V$ with $C_1 q(y+Y)$ uniform
samples from $A\cap S$, encoding by rejection from $A$.
At a threshold of one fifth of the row length divided by $q$,
variance leaves $O(q^{j+1}/|S|)$ points with true hit probability
below $1/(2q)$, and the other expected survivors total
$|V|e^{-\Omega(C_1(y+Y))}=o(|T|)$. The expected fraction of
$T$ lost is $O(\tau/c)=o(1)$. Hence size and $.99$ capture
hold jointly with probability at least $.9$ for the ideal row.
The proposal index costs $O(qP(y+Y))$ with failure
$e^{-\Omega(q)}$. Reverse validation from this cap uses
$O(qP(x+Y))$ since its size ratio is $e^{O(b+1)}$.
The two tests give the requested leaf caps. The application
validates afresh from the first cap for its pointwise guarantees.
