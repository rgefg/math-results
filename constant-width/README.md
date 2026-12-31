# Limiting volume radii of bodies of constant width in Euclidean and spherical spaces

[Paper · 4 pages](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/) · [Index](../README.md)

This answers the existence part of Schramm’s Problem 2. Among bodies of width two in $\mathbb R^n$, take the infimum of the $n$th root of the ratio of volume to unit-ball volume. This sequence converges. On the sphere $S^m$, use the $m$th root of the ratio to a cap of radius $w/2$ for any fixed width $0<w<\pi$.

The Euclidean limit value and monotonicity remain open. The spherical Lean theorem uses sectors and the cosine of the width. The paper supplies the geometric interpretation via polarity and radial integration, and cites the previously known right-angle case.

## Proof guide

| Statement | Lean declaration |
|---|---|
| Euclidean convergence | [`schramm_problem_2_existence`](lean/SLFinal.lean#L11) |
| Normalized spherical sector limit | [`spherical_blaschke_lebesgue`](lean/SpFinal.lean#L31) |

These 36 modules have a self-contained [build order](lean/modules) for the project sources. The external dependencies are Lean 4.19.0 and the matching Mathlib. See the [build instructions](../README.md#verification) and the [axiom report](lean/axioms.txt).

```bash
lake env bash "$REPO/verify.sh" constant-width
```

[Full local Lean build log](build.txt) · [Checksums](SHA256SUMS) · [Rebuild instructions](../README.md#verification)
