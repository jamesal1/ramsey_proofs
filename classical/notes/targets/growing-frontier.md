# A smaller loss at a prescribed field in growing rows

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Growing rows](growing-flags.md#approaching-the-construction-ceiling) ·
[Binary proof](../lemmas/binary-flag-compression.md) ·
[Audit of the entropy argument](../lemmas/binary-compression-audit.md#checks-on-adaptive-choices-in-both-versions)

**Mathematical draft outside Lean.** Use natural logs. Write
$q=2^j\to\infty$, $\sigma=\log q$, $d\ge \sigma$,
$D=(d+1)\sigma$. Fix any real $a\ge1$. There are absolute
$A,C>0$ such that, for $q$ sufficiently large depending on $a$,
$$
 \begin{gathered}
 t\ge C(a+1)qD\log\sigma,\qquad
 h=\max\{\sigma,d/\sigma^a\}\\
 \Longrightarrow\qquad
 R(d+2,t)>
 \left\lfloor t q^{d-1}
    \exp\left(-\frac{A h}{(a+1)\log\sigma}\right)\right\rfloor .
 \tag{1}
 \end{gathered}
$$
At the indicated order the iid ordered nonincident list has
$\Pr(\alpha\ge t)<e^{-t}$. At a common admissible field and
threshold the earlier binary bound charged $O(d/\log\sigma)$
in log order below $tq^{d-1}$. For $d\gg\sigma$ the new charge
is smaller by a diverging factor. When $d$ is polynomial in
$\sigma$ one can get down to $O(\sigma/\log\sigma)$, with the
threshold constant depending on the polynomial degree.

For example let $k=d+2$ and $t\sim k^{1.4}$. Take the largest
power of two satisfying $C(a+1)qD\log\sigma\le t$ in the range
$\sigma\ge 3$. Then $q\asymp_a k^{.4}/(\log k\log\log k)$ and
$$
 R(k,t)\ge t q^{k-3}
    \exp\left(-O_a\left(\frac{k}{(\log k)^a\log\log k}\right)\right).
 \tag{2}
$$
This improves the multiplicative error at a specified field.
The threshold still contains $\log\log q$. In particular (2)
does not reduce the order of the optimized iterated-logarithm
divisor. Constants in the field choice matter when comparing
different values of $a$.

## Proof flow

Use the additive piece and sampling estimates of the binary proof.
Check explicitly how far its domain scale can be reduced while
allowing a polynomial number of bins in $\sigma$. Charge the
extra rounds to the permitted independence threshold, the affine
descriptions to the reduced scale, and the final records to the
number of positions actually recorded. Keep the order parameter
separate from the field choice. The point of the last step is to
obtain a quantitative error at a chosen field.

## A variable stopping scale

In fact take any $\sigma\le h\le d$ with $d/h\le\sigma^a$, put
$Z=(a+1)\log\sigma$ and assume $t\ge C qDZ$.
To handle even $t\gg qDZ$ keep all entropy costs proportional
to $t$ explicit. The per-slot error budget at the final scan is $h/Z$.

Suppose $\Pr(\alpha\ge t)\ge e^{-t}$ at the order in (1).
For a further selected subsequence $F$ of length $n$ under the
conditioned law, the [word bound](../lemmas/binary-flag-compression.md#3-invariant-and-temporary-scan)
gives
$$
 \mathcal H(F)\ge (D+Ah/Z)\mathbb E n-3t .
$$
Start with $\Delta=D$ and halve it while $K=\eta\Delta\ge h$,
for a sufficiently small absolute $\eta>0$. Keep a message of
length at most $(t/(CZ))\Delta$ nats giving the word length
and a domain of size $e^{D+\Delta}$ for every slot. Initially
these can be fixed deterministically.

The following bounds are uniform over these scales for each
fixed $a$:
$$
 \frac{D}{K}\le 2\sigma^{a+1},\qquad
 \log(qD)=O(K),\qquad Z^2=o(h).
$$
For the middle estimate write $d\le \sigma^a h$, so
$\log(qD)\le\sigma+(a+1)\log\sigma+\log h+O(1)$.
All implicit constants here can be absolute for large enough
$q$ depending on $a$.

### Piece tests and simultaneous errors

The [piece argument](../lemmas/binary-flag-compression.md#1-describing-samples-from-a-sparse-pair)
uses $K\ge\sigma$ for its energy lower bound and the fixed
characteristic covering estimate. The other dependence on the
ambient dimension there is the $O(D^2)$ description of a space.
In the [domain filter](../lemmas/binary-flag-compression.md#2-filtering-a-known-domain)
take $\lceil C_2 Z\rceil$ batches and
$\lceil C_3 q(g+K)/\lceil C_2 Z\rceil\rceil$ samples per batch,
with $g$ the inherited log gap. With $C_2,C_3$ sufficiently
large absolute constants its cap remains $b e^{O(K)}$ for an
opposite domain parameter $b$. Its pointwise miss probability
on a sparse target is at most $e^{-5Z}$ and its description costs
$$
 O(D^2 Z+qK(g+K)).
$$
Indeed a sparse target fails a batch with probability below $.01$
by the conditional incidence average and Markov. The majority
tail is $e^{-\Omega(C_2Z)}$. Outside the union of the low-rate
exceptions the majority pass probability is at most
$2^{O(C_2Z)}e^{-\Omega(C_3(g+K))}$, enough to charge overflow
to $e^{-2K}$ by the inherited domain cap since $Z=o(K)$.
The public rejection sampling tables fit since
$\log(qD)=O(K)$ and $K\ge h$. Thus even a chain of
$O(D/K+1)$ tests costs $o(1/Z)$ per target in failure probability.

### Exposure and replacement

In the [scan and two passes](../lemmas/binary-flag-compression.md#4-exposure-and-the-choice-of-tests)
use the unchanged $4\lceil qK\rceil$ positions per block and
$K$-wide bins. The temporary scan records at most $4qD$ slots.
Its masks cost $O(t)$ and the expected joint deficit in (7)
of that proof is now at most
$$
 B=O\big((t/(CZ)+qD)\Delta+t\big)
  =O\big(t\Delta/(CZ)\big).
$$
Here $CZ=o(h)$ for fixed $C,a$. Consequently the bad blocks
and failures of sparsity cost $O(B/K)=O_\eta(t/(CZ))$ in
expectation in both passes combined. The scan, incomplete
blocks and reserved blocks cost $O(qD)$, within this allowance.
The audit of conditional exposures applies with this $B$ by
linearity. Discarding filter failures costs another $o(t/Z)$.

Use the [telescoping gaps](../lemmas/binary-flag-compression.md#5-passing-a-smaller-message)
in either direction. The product log cap is $D+O(K)$,
and the replacement message costs
$$
 O\left(qDK+\frac{D^3 Z}{K}+t\log(2+D/K)\right)
 =O(tK/(CZ)).
$$
Indeed the ratio of the affine cost to $qDK$ is at most
$4\sigma^{2a+2}Z/q=o(1)$ and the slot cost divided by
$tK/(CZ)$ is $O(CZ^2/h)=o(1)$. For a very large $t$ the
length field costs $O(\log(t+1))$ within the slot term.
This is the step allowing the smaller terminal scale.
All constants in the product cap and message bound are absolute
eventually. Choose $\eta$ small to obtain the invariant at
$\Delta/2$.

The number of rounds is at most $O(1+\log(D/h))=O(Z)$.
Hence choosing the absolute $C$ large after $\eta$ leaves
$\mathbb E n\ge t/2$. At termination $\Delta<h/\eta$.
Store the final message and the final scan records using the
current domains. The excess beyond $D\mathbb E n$ is at most
$$
 (t/(CZ)+4qD)\Delta+O(t)\le 5th/(C\eta Z)+O(t).
$$
This contradicts the word bound for sufficiently large absolute
$A$, since $h/Z\to\infty$. The usual triangular evaluation
matrix excludes $K_{d+2}$ deterministically, proving (1).

The scale can also be varied continuously. Taking
$h=\max(\sigma,d/f)$ with $1\le f\le\sigma^a$ and
$Z=1+\log(\sigma f)$ gives the same conclusion with $Z$
replacing $(a+1)\log\sigma$ throughout, since
$D/K\le2\sigma f$ and $\log(D/h)\le\log(2\sigma f)$.
For example $f=\exp(\sqrt{\log\sigma})$ increases the
threshold scale $\log\sigma$ by a relative $o(1)$ while
reducing the log loss by a factor of order $f$ whenever
$d\ge\sigma f$.
