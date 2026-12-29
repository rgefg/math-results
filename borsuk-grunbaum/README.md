# An exponential gap between Borsuk partitions and equal-diameter ball covers

[Paper · 5 pages](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/) · [Index](../README.md)

In every sufficiently large dimension $n$, at most $1.16039^n$ parts of strictly smaller diameter suffice for any bounded set of positive diameter. Some finite sets of diameter one in the same space require more than $1.160434^n$ closed balls of radius $1/2$. The ratio exceeds $1.000037^n$ even when both costs are minimized on the same finite set.

The paper uses a three-letter lower bound adapted from Arman, Bondarenko, Prymak and Radchenko. Stronger ball-covering lower bounds are known. The new comparison uses the partition upper bound. It leaves open whether the Borsuk number itself grows exponentially.

## Proof guide

| Statement | Lean declaration |
|---|---|
| Universal partition bound and finite covering obstruction | [`exponential_separation`](lean/GGap.lean#L5) |
| Comparison of the two minima on the same set | [`least_gap`](lean/Consequences.lean#L7) |
| A permutation-invariant three-letter example | [`three_letters`](lean/Consequences.lean#L16) |

These 75 modules have a self-contained [build order](lean/modules) for the project sources. The external dependencies are Lean 4.19.0 and the matching Mathlib. See the [build instructions](../README.md#verification) and the [axiom report](lean/axioms.txt).

```bash
lake env bash "$REPO/verify.sh" borsuk-grunbaum
```

[Full local Lean build log](build.txt) · [Checksums](SHA256SUMS) · [Rebuild instructions](../README.md#verification)
