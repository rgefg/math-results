# [Midnight Proofs](https://rgefg.github.io/math-results/)

Each paper comes with a standalone LaTeX source, a guide to the main theorems and the corresponding Lean files. Select a title to see the precise hypotheses and the formal statement.

| Paper | Result | Files |
|---|---|---|
| [Fuglede in the p-adic plane](fuglede-padic-plane/README.md) | Both implications fail for every prime, already on compact-open subsets of the plane. | [PDF](fuglede-padic-plane/paper.pdf) · [TeX](fuglede-padic-plane/paper.tex) · [Lean](fuglede-padic-plane/lean/) |

## Verification

Start in a **built Mathlib v4.19.0 checkout** with Lean 4.19.0. The environment must include the compiled Mathlib modules and their dependencies. Set the absolute path to this repository, then choose a paper.

```bash
REPO="/absolute/path/to/math-results"
lake env bash "$REPO/verify.sh" fuglede-padic-plane
```

To check every paper, run the following loop in the same Mathlib directory.

```bash
for manifest in "$REPO"/*/lean/modules; do
  paper=$(basename "$(dirname "$(dirname "$manifest")")")
  lake env bash "$REPO/verify.sh" "$paper" || exit 1
done
```

The script checks the source hashes, copies one paper into a fresh temporary directory and compiles its modules in dependency order. Each paper has a separate module namespace on disk. No compiled project files are required. The final line for a successful run is `PASS` followed by the directory name.

The `lean/axioms.txt` files contain the output of `#print axioms` for the named declarations. The reported dependencies are drawn from `propext`, `Classical.choice` and `Quot.sound`. Each guide identifies the precise statements formalized, including any differences in normalization between the article and the code. The papers supply the interpretation and the references.

## Typesetting

Each paper compiles independently with pdfLaTeX and a standard TeX Live installation. From its directory run

```bash
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```
