# A counterexample to Kalai's weak Borsuk conjecture

[Paper · 2 pages](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/) · [Index](../README.md)

Let $m(P)$ count the facets of a polytope and $b(P)$ be the least number of smaller-diameter sets covering it. For the metric polytope on $n=4p$ labels, with $p$ prime, the facet count is at most $4\binom n3$ while $b(P)$ grows at least exponentially in $n$. This disproves Conjecture 4.3 and every fixed polynomial relaxation in the number of facets.

For $n=244$ the paper counts unordered triples and obtains at most 9,565,776 facets and at least 188,600,036,561,153 pieces. The formal construction duplicates ordered coordinates and uses the weaker sufficient bound of 58,107,136 facets. The lower bound on the number of pieces is the same.

## Proof guide

| Statement | Lean declaration |
|---|---|
| A concrete metric polytope on 244 labels | [`quantitative`](lean/KMain.lean#L12) |
| Failure of the proposed bound | [`kalai_4_3_false`](lean/KMain.lean#L25) |
| A family with polynomial facet count and exponential covering number | [`family`](lean/ReviewLeaf.lean#L51) |

These 12 modules have a self-contained [build order](lean/modules) for the project sources. The external dependencies are Lean 4.19.0 and the matching Mathlib. See the [build instructions](../README.md#verification) and the [axiom report](lean/axioms.txt).

```bash
lake env bash "$REPO/verify.sh" kalai-facets
```

## Source credits

[Lucas’s theorem](lean/KLucas.lean) by Gareth Ma and [Extreme sets](lean/KExtreme.lean) by Yaël Dillies and Bhavik Mehta are included from Mathlib under the [Apache License 2.0](lean/LICENSE-mathlib). Their source notices have been retained.

[Full local Lean build log](build.txt) · [Checksums](SHA256SUMS) · [Rebuild instructions](../README.md#verification)
