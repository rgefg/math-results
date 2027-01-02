# [Midnight Proofs](https://rgefg.github.io/math-results/)

Each paper comes with a standalone LaTeX source, a guide to the main theorems and the corresponding Lean files. Select a title to see the precise hypotheses and the formal statement.

| Paper | Result | Files |
|---|---|---|
| [Fuglede in the p-adic plane](fuglede-padic-plane/README.md) | Both implications fail for every prime, already on compact-open subsets of the plane. | [PDF](fuglede-padic-plane/paper.pdf) · [TeX](fuglede-padic-plane/paper.tex) · [Lean](fuglede-padic-plane/lean/) |
| [Euclidean ball covers](diameter-covering/README.md) | The exponential base falls below √(3/2) at equal diameter. One constant improves the whole range of prescribed diameters. | [PDF](diameter-covering/paper.pdf) · [TeX](diameter-covering/paper.tex) · [Lean](diameter-covering/lean/) |
| [Kalai’s Conjecture 4.3](kalai-facets/README.md) | No polynomial in the number of facets bounds the number of smaller-diameter pieces. | [PDF](kalai-facets/paper.pdf) · [TeX](kalai-facets/paper.tex) · [Lean](kalai-facets/lean/) |
| [Constant-width bodies](constant-width/README.md) | The infimal normalized volume radius converges in Euclidean space and on the sphere at every fixed width. | [PDF](constant-width/paper.pdf) · [TeX](constant-width/paper.tex) · [Lean](constant-width/lean/) |
| [Borsuk and Grünbaum numbers](borsuk-grunbaum/README.md) | On the same finite set, the cost of an equal-diameter ball cover can exceed the partition cost by a factor greater than 1.000037ⁿ. | [PDF](borsuk-grunbaum/paper.pdf) · [TeX](borsuk-grunbaum/paper.tex) · [Lean](borsuk-grunbaum/lean/) |
| [Kalai’s Problem 2.7](kalai-projective/README.md) | The continuous minimum is exactly n(n+1)/2 − 1. A finite set of lines already forces quadratic dimension. | [PDF](kalai-projective/paper.pdf) · [TeX](kalai-projective/paper.tex) · [Lean](kalai-projective/lean/) |

## Verification

[GitHub Actions](https://github.com/rgefg/math-results/actions/workflows/check.yml) checks the manifests on each push. Maintainers can also run the workflow manually with a paper directory such as `fuglede-padic-plane` to recompile its Lean sources on Ubuntu. The automatic file check alone does not certify a proof.

**Quick file check.** In the repository root, run `python3 check.py` with Python 3.8 or newer. This checks the files against their SHA-256 manifests and compares the module lists with the saved build logs. It does not run Lean.

**Rebuild from source.** Start in an empty directory with Git, Bash and [Elan](https://github.com/leanprover/elan) installed. The commands below use Lean 4.19.0 and the official [Mathlib v4.19.0 revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). The Mathlib cache download requires several GB of disk space.

```bash
git clone https://github.com/rgefg/math-results.git
REPO="$PWD/math-results"
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git
cd mathlib4
test "$(git rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b || exit 1
lake exe cache get
lake env bash "$REPO/verify.sh" fuglede-padic-plane
```

If you already have a built Mathlib v4.19.0 checkout, set `REPO` to the absolute path of this repository and run the last command there. To rebuild every released paper from the same Mathlib checkout, run

```bash
for manifest in "$REPO"/*/lean/modules; do
  paper=$(basename "$(dirname "$(dirname "$manifest")")")
  lake env bash "$REPO/verify.sh" "$paper" || exit 1
done
```

The [verification script](verify.sh) checks the paper and source hashes, copies one paper into a fresh temporary directory and compiles its modules in dependency order. Each paper has a separate module namespace on disk. No compiled project files are required. The final line for a successful run is `PASS` followed by the directory name.

Each paper directory includes a full local compiler transcript (`build.txt`), including linter warnings. The `lean/axioms.txt` files contain the output of `#print axioms` for the named declarations. The reported dependencies are drawn from `propext`, `Classical.choice` and `Quot.sound`. Each guide identifies the precise statements formalized, including any differences in normalization between the article and the code. The papers supply the interpretation and the references.

## Typesetting

Each paper compiles independently with pdfLaTeX and a standard TeX Live installation. From its directory run

```bash
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

## Zenodo records

- Fuglede's conjecture in the p-adic plane and the product spectral set problem · [doi:10.5281/zenodo.25754025](https://doi.org/10.5281/zenodo.25754025)
- A uniform improvement of the Bourgain–Lindenstrauss bound for Euclidean ball covers · [doi:10.5281/zenodo.25761660](https://doi.org/10.5281/zenodo.25761660)
- A counterexample to Kalai's weak Borsuk conjecture · [doi:10.5281/zenodo.25805593](https://doi.org/10.5281/zenodo.25805593)
- Limiting volume radii of bodies of constant width in Euclidean and spherical spaces · [doi:10.5281/zenodo.25844476](https://doi.org/10.5281/zenodo.25844476)
- An exponential gap between Borsuk partitions and equal-diameter ball covers · [doi:10.5281/zenodo.25879461](https://doi.org/10.5281/zenodo.25879461)
- The dimension of diameter representations of real projective space · [doi:10.5281/zenodo.25903926](https://doi.org/10.5281/zenodo.25903926)
