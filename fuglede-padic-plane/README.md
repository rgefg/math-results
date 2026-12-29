# Fuglede's conjecture in the p-adic plane and the product spectral set problem

[Paper · 17 pages](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/) · [Index](../README.md)

For every prime $p$ and every $d\ge2$, there are compact-open subsets of $\mathbb Q_p^d$ of both types. One is spectral and does not tile by translations. The other tiles by translations and has no spectrum. Together with the one-dimensional theorem of Fan, Fan, Liao and Shi, this gives the sharp dimension threshold.

For nonempty compact-open products, spectrality forces both factors to be spectral for all choices of the two sets exactly when one of their positive dimensions is one. The paper also gives the measure extension for a compact-open line factor. It credits the earlier finite cyclic-factor result to Fan, Shi and Zhang.

## Proof guide

| Statement | Lean declaration |
|---|---|
| Theorem 1(i) · spectral non-tile in $\mathbb Z/p^{38}\mathbb Z\times\mathbb Z/p^3\mathbb Z$ | [`uniform_ranktwo_ST_complex`](lean/UniversalUniformExponent.lean#L44) |
| Theorem 1(ii) · non-spectral tile in $\mathbb Z/p^{19}\mathbb Z\times\mathbb Z/p^3\mathbb Z$ | [`universal_ranktwo_TS_complex`](lean/UniversalTSComplex.lean#L72) |
| Both square-group examples | [`universal_square_both`](lean/UniversalSquareFinal.lean#L43) |
| Corollary 2 · the plane written as a pair of fields | [`all_prime_plane_bidirectional`](lean/BPlaneBoth.lean#L11) |
| Both examples in every dimension at least two | [`all_dimensions_both`](lean/ADimensionBoth.lean#L9) |
| Countably many translates with almost-everywhere uniqueness | [`both_countable`](lean/ACountableTile.lean#L28) |
| Positive factor dimensions and the sharp product boundary | [`product_dimension_dichotomy`](lean/AProductDichotomy.lean#L15) |
| A line factor and a nonzero finite measure | [`line_and_arbitrary_measure`](lean/AFinalMeasureTheorem.lean#L11) |

These 115 modules have a self-contained [build order](lean/modules) for the project sources. The external dependencies are Lean 4.19.0 and the matching Mathlib. See the [build instructions](../README.md#verification) and the [axiom report](lean/axioms.txt).

```bash
lake env bash "$REPO/verify.sh" fuglede-padic-plane
```

## Reading the formal statements

In [the group definition](lean/UniversalLayers.lean#L11-L12), the first modulus is `p^4 * L`. The two constructions use `L = p^34` and `L = p^15`, respectively. Each prime gives two different sets. The exponents are sufficient bounds. The one-dimensional positive theorem used for the dimension threshold is due to [Fan, Fan, Liao and Shi](https://arxiv.org/abs/1512.08904). Their §6.4 states the planar question. The compact-open reduction is also described by [Kadir](https://arxiv.org/abs/2607.21020).

## Citation

mingyu, *Fuglede's conjecture in the p-adic plane and the product spectral set problem*, preprint (2026). [First public source snapshot](https://github.com/rgefg/math-results/tree/84b53928eadf055fa9a9ca0bbbf705fc857ac1df/fuglede-padic-plane) · [Paper at that revision](https://github.com/rgefg/math-results/blob/84b53928eadf055fa9a9ca0bbbf705fc857ac1df/fuglede-padic-plane/paper.pdf).

[Full local Lean build log](build.txt) · [Checksums](SHA256SUMS) · [Rebuild instructions](../README.md#verification)
