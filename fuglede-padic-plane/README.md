# Fuglede's conjecture in the p-adic plane and the product spectral set problem

[Paper · 17 pages](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/) · [Index](../README.md)

For every prime $p$ and every $d\ge2$, there are compact-open subsets of $\mathbb Q_p^d$ of both types. One is spectral and does not tile by translations. The other tiles by translations and has no spectrum. Together with the one-dimensional theorem of Fan, Fan, Liao and Shi, this gives the sharp dimension threshold.

For nonempty compact-open products, spectrality forces both factors to be spectral for all choices of the two sets exactly when one of their positive dimensions is one. The paper also gives the measure extension for a compact-open line factor. It credits the earlier finite cyclic-factor result to Fan, Shi and Zhang.

## Proof guide

| Statement | Lean declaration |
|---|---|
| Both examples in every dimension at least two | [`all_dimensions_both`](lean/ADimensionBoth.lean#L9) |
| Countably many translates with almost-everywhere uniqueness | [`both_countable`](lean/ACountableTile.lean#L28) |
| Positive factor dimensions and the sharp product boundary | [`product_dimension_dichotomy`](lean/AProductDichotomy.lean#L15) |
| A line factor and a nonzero finite measure | [`line_and_arbitrary_measure`](lean/AFinalMeasureTheorem.lean#L11) |

These 115 modules have a self-contained [build order](lean/modules) for the project sources. The external dependencies are Lean 4.19.0 and the matching Mathlib. See the [build instructions](../README.md#verification) and the [axiom report](lean/axioms.txt).

```bash
lake env bash "$REPO/verify.sh" fuglede-padic-plane
```
