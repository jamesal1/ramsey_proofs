# Ramsey proofs

This repository collects mathematical drafts and two Lean projects in Ramsey theory. Each Lean project has its own build instructions and pins Lean and Mathlib to v4.36.0.

## [Classical Ramsey bounds](classical/README.md)

**Research draft · 17 December 2026.** Six chapters compare lower constructions and upper bounds from fixed clique sizes through the diagonal. They include proof outlines, the underlying technical notes and a replay of the dense numerical estimates. The index distinguishes previously formalized statements, new arguments awaiting review and conditional refinements.

[Two-sided estimates](classical/comparison.md) · [Constructions](classical/constructions.md) · [Deletion](classical/deletion.md) · [Sparse bounds](classical/sparse.md) · [Diagonal](classical/diagonal.md) · [Structural results](classical/structure.md)

## [Off-diagonal Ramsey numbers](off-diagonal/README.md)

For each fixed $k \ge 3$, as $t \to \infty$,

$$
R(k,t) \le (1+o(1))\frac{t^{k-1}}{(k-2)!\,(\log t)^{k-2}}.
$$

Jie Ma and Fulin Yang first established the fixed-$k$ bound. This project gives two proofs using random deletion. It also proves bounds for growing $k$, an explicit error estimate for $R(5,t)$ and independent-set estimates under degree and codegree assumptions.

[Proof ideas](off-diagonal/README.md#two-proofs-by-random-deletion) · [Priority and attribution](off-diagonal/README.md#priority-and-independent-discovery) · [Lean statements](off-diagonal/Discard.lean) · [Build](off-diagonal/README.md#checking-the-proofs)

## [Ramsey multiplicity of seven-cliques](c89d/README.md)

Let $c_7$ be the limiting minimum fraction of monochromatic seven-vertex sets in a red-blue colouring of a complete graph. The formalized bound is

$$
c_7 \ge \frac{2231}{100000000000} = 2.231 \times 10^{-8}.
$$

The proof compares three neighbourhood counts on the same monochromatic clique using certificates by Lluís Eriksson and Ricardo Pinho. The finite checks use `native_decide`. A separate Python/C++ replay uses exact arithmetic. OpenAI Codex assisted with this project. Independent review is pending.

[Proof](c89d/PROOF.md) · [Lean statement](c89d/lean/Statement.lean) · [Build and trust assumptions](c89d/lean/README.md#build-and-trust) · [Replay](c89d/README.md#reproduce-the-finite-checks)
