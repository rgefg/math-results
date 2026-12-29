# A uniform improvement of the Bourgain–Lindenstrauss bound for Euclidean ball covers

[Paper · 12 pages](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/) · [Index](../README.md)

There is an absolute $d\in(0,1/4)$ such that for each fixed $0<b\le1$, in all sufficiently large dimensions $n$, every bounded set of positive diameter $D$ in Euclidean space has a cover by at most

$$
(b^{-2}+1/2-d)^{n/2}
$$

open balls of radius $(b/2-db^3)D$. The dimension threshold can depend on $b$. At $b=1$ this strictly improves the classical exponential base. As $b$ decreases to zero, the coefficient of $b$ in the upper bound on the base falls below $1/4$. The exact optimal base remains open.

## Proof guide

| Statement | Lean declaration |
|---|---|
| Uniform coefficient for closed balls | [`prescribed_diameter_uniform`](lean/SOFinal.lean#L9) |
| Open balls and the cubic radius margin | [`open_cubic_margin`](lean/Audit.lean#L79) |
| Two finite laws with a cross-distance constraint | [`mixed`](lean/SOMix.lean#L54) |
| Mixed spherical cap obstruction | [`cross`](lean/DPBCross.lean#L9) |

These 122 modules have a self-contained [build order](lean/modules) for the project sources. The external dependencies are Lean 4.19.0 and the matching Mathlib. See the [build instructions](../README.md#verification) and the [axiom report](lean/axioms.txt).

```bash
lake env bash "$REPO/verify.sh" diameter-covering
```

[Full local Lean build log](build.txt) · [Checksums](SHA256SUMS) · [Rebuild instructions](../README.md#verification)
