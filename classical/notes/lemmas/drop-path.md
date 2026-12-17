# Keeping sparse projections accurate along a path

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. This improves the geometric
cost in [the varying mesh](thin-scales.md). Use [small-domain
projections](balanced-projections.md) (BP), [the projection
tree](slow-projection-cost.md) (PC) and [the validation
argument](slow-incident-geometry.md#1-the-static-geometric-lemma) (SI).

Let $q$ be prime, $\sigma=\log q$, $Y=\log\sigma$, $2\le d\le\sigma$.
For a slowly diverging $w\le\log Y$ take
$$
 Y\le K\le C\sigma/w^{12},\qquad P=Kw,\qquad 0<\tau\le C/w.
$$
For nonempty hidden sets $S\subseteq U,T\subseteq V$ in opposite
point systems of $\mathrm{PG}(d,q)$ suppose
$$
 |S||T|\ge q^{d+1}e^{-CK},\qquad e(S,T)\le\tau |S||T|/q.
$$
Write $x=\log(|U|/|S|)$, $y=\log(|V|/|T|)$,
$a=1+\max(x,y)/\sigma$, $b=1+\min(x,y)/\sigma$. Both BP
costs hold with the present $P$. Thus either of
$$
 O(qP(x+y+Y)ab),\qquad O(qP\sigma ab(1+\log(a/b)))
$$
nats suffices to describe subsets of $U,V$ of sizes
$O(q^{d+1}/|T|), O(q^{d+1}/|S|)$ covering at least
$1-O(\tau)$ of each hidden set. Public table failure is
$e^{-\Omega(q)}$. For a fixed point of either domain with
hit rate at most $c_*/q$ on the opposite hidden support, for
a sufficiently small absolute $c_*>0$, rejection by a produced
test has probability at most $\sigma^{-100}$.

## Fixed input

Use [Cinna Davis's constant-batch sparse-pair estimate](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/sparse-pairs/)
from [the fixed-row project](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/)
only in dimensions two through five, with its $\lambda=w$.
Its stated range gives precisely the $K,P$ above and accepts
relative incidence $O(1/w)$ in units of $1/q$. We use only
its cap sizes and $.99$ coverage, with fresh validations.
This is an external mathematical input, including the
[OpenAI geometric and moment arguments](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/paper.pdf).

One can also check the change directly in [the growing-batch
audit](sparse-pair-input.md). In Lemma 4.5 of the pinned preprint
the residual vertices each have $m=\lfloor R/800\rfloor$ distinct
witnesses with different directions. As in Davis's alteration,
choose initial roots independently with probability $.05$, then
include every vertex with fewer than two chosen witnesses. The
expected root fraction is bounded by
$.05+.95^m+.05m(.95)^{m-1}<.1$ for sufficiently large fixed even
$R$. Every remaining nonroot has two initial roots in distinct
directions. Select a successful outcome before enumerating the
static certificates. No probability multiplier for root selection
is needed and the old requirement $pR e^{-cR}=o(1)$ drops out.
With $L=P/R$ and even $p\in[10000\sigma/P,10000\sigma/P+2)$ the
other scale checks use $P=o(\sigma)$, $Y+K+P/w=o(L)$,
$R\log(2L)=o(P)$ and $pP\ge10000\sigma$, all uniform here.

## Propagating two degree bounds

A constant coverage loss on a first lift at every node could raise
the density along every second-child step. Put $\epsilon=Y^{-2}$.
Trim the original pair **once** by removing points on both sides
of degree above $\eta/q$ times their original opposite size, with
$\eta=10^{-3}$. This removes at most $\tau/\eta$ on each side.
Keep the original known domains. Each relative maximum degree
in units of $1/q$ is now at most $2\eta$. The average relative
incidence is still $O(\tau)$. The trim is private to the encoder.

Use BP's two initial single-child projections and PC's subsequent
two-child steps. In dimension $j$ write $S,T$ for the current
hidden sets. Maintain the common degree bound $h/q$ on both
fractions, starting at $h=2\eta$, increasing $h$ by a factor
$1+O(\epsilon)$ per step. Maintain the average relative incidence
with the same multiplicative allowance.

In a projection of vector center dimension $m>0$,
$Q=|T|q^{-m}\ge q^{5/4}$ by the BP or PC choice of $m$.
For every fixed $s\in S$ its degree into the random cut of $T$
has mean at most $h Q/q$ and variance at most its mean. The
cut probability is $(q^{j+1-m}-1)/(q^{j+1}-1)$ and distinct
survival indicators have nonpositive covariance. Therefore the
probability of exceeding $(1+\epsilon)h Q/q$ is
$O(\epsilon^{-2}q^{-1/4})$. Discard such exceptional first points
from the hidden support only. By Markov the chance of losing
more than $\epsilon|S|$ this way is $o(\epsilon)$.

Require also the BP or PC cut sizes to relative error $\epsilon$,
and at most $\epsilon|S|$ projection losses in the applicable
singleton test. Both failure probabilities are $o(\epsilon)$ by
the same variance estimate and the $O(q^{-1/4})$ expected fractional
loss there. For a second projection count singleton losses only on
$S\cap A_1$, where $A_1$ is the first lift. At either projection
the incidence count before deletions into the cut has expectation
at most $q^{-m} e(S,T)$, so the bound $(1+\epsilon)q^{-m}e(S,T)$
holds with probability $\Omega(\epsilon)$, including for no hits.
Choose a center meeting all requirements.

The first child uses surviving first points and the cut of $T$.
The second uses survivors inside $A_1$ and a fresh cut, starting
from the same parent sets. In the first PC projection one can
keep just singleton fibers of the hidden support, using the entire
projected domain for decoding. In each case the first set keeps
$1-O(\epsilon)$ of its size, since $A_1$ also covers
$1-O(\epsilon)$ as verified below. Thus degrees of the projected
first points obey the updated bound by the cut test, and degrees
on the cut side do so by the size of the surviving first set
and preservation of incidence. The average density bound follows
by division. The domain gaps and product deficit increase by
$O(\epsilon)$ per edge. Depth is $O(Y)$ by BP, so $h<3\eta$
throughout and the average hypothesis of the fixed input persists.

## Returning from each projection

At every node require coverage at least $1-\epsilon$ on each
current support. Apply both fresh SI validations, starting with
the $.99$ leaf cap or the lifted cap at an internal node.
The latter has coverage at least $.9$ by the projection losses
and the child guarantee. Indeed the first PC lift covers
$1-O(\epsilon)$ before choosing the second center, and the
second loses only another $O(\epsilon)$ since its fibers in
$A_1$ are singletons. BP's initial steps each use a single
singleton lift. This induction uses only the immediate children's
coverage. Cap sizes before validation are the same as in BP.

Every opposite hidden point now has true hit rate at most
$3\eta/(.9q)$ on the validation source. The SI binomial tail
therefore bounds the expected missed fraction by $\sigma^{-110}$
with a sufficiently large row constant. Demanding $1-\epsilon$
coverage in addition to the size cap still leaves success probability
at least $.9$. This proves the induction, including for the first
child whose lift defines $A_1$. The center choices are valid
after fixing that lift. Equivalently the forward bounds apply to
all histories up to the first failed validation, at which point
the construction aborts.

Finally revalidate in the original domains against the **untrimmed**
sets using the trimmed root cap. Its coverage is at least $.9$.
Each expected missed fraction is $O(\tau)$ by Markov on the
number of hits, so we may require loss at most $C'\tau$ for a
large fixed $C'$. These last tests give the advertised pointwise
bound by SI. Their cost $O(qK(x+y+Y))$ fits either budget.
The trim adds $O(1)$ to the initial gaps and deficit. All other
node charges, counts and public failure estimates follow BP
unchanged, since exceptional points are removed only from hidden
sets and the new validation requirements have constant success
probability. In particular no list of discarded points is sent.
