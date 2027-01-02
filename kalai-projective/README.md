# The dimension of diameter representations of real projective space

[Paper · 4 pages](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/) · [Index](../README.md)

A continuous map from real projective $(n-1)$-space must take each orthogonal pair of lines to a pair realizing the positive diameter of the image. Under this requirement the smallest possible Euclidean target dimension is $n(n+1)/2-1$ for every $n\ge2$.

For $4\mid n$, the even sign cube already forces quadratic target dimension without a continuity assumption. The finite result is a lower bound on the order of growth. The exact formula above concerns the continuous problem.

## Proof guide

| Statement | Lean declaration |
|---|---|
| The exact optimum using even maps on the sphere | [`optimum`](lean/DCheck.lean#L169) |
| The quotient-space formulation | [`exactLines`](lean/Independent.lean#L66) |
| An explicit finite lower bound | [`hadamard_bound`](lean/ReviewLeaf.lean#L10) |

These 27 modules have a self-contained [build order](lean/modules) for the project sources. The external dependencies are Lean 4.19.0 and the matching Mathlib. See the [build instructions](../README.md#verification) and the [axiom report](lean/axioms.txt).

```bash
lake env bash "$REPO/verify.sh" kalai-projective
```

[Full local Lean build log](build.txt) · [Checksums](SHA256SUMS) · [Rebuild instructions](../README.md#verification)
