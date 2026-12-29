"""Check local files and manifests without downloading Lean or Mathlib."""
import hashlib
import re
from pathlib import Path

root = Path(__file__).resolve().parent

def check(folder, files):
    expected = set(files)
    for line in (folder / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split(None, 1)
        if name not in expected:
            raise SystemExit(f"Unexpected or duplicate entry in {folder}: {name}")
        expected.remove(name)
        if hashlib.sha256((folder / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Checksum mismatch: {folder / name}")
    if expected:
        raise SystemExit(f"Unlisted files in {folder}: {sorted(expected)}")

papers = sorted(p.parent for p in root.glob("*/paper.pdf"))
if not papers or len(papers) != int((root / "docs/count.txt").read_text()):
    raise SystemExit("Paper count differs from the website")
for paper in papers:
    lean = paper / "lean"
    check(paper, ["paper.pdf", "paper.tex", "README.md", "lean/modules",
                  "lean/SHA256SUMS", "lean/axioms.txt", "build.txt"] +
          ["lean/" + f.name for f in lean.glob("LICENSE*")])
    mods = (lean / "modules").read_text().splitlines()
    sources = {p.stem for p in lean.glob("*.lean")}
    if not sources or len(mods) != len(sources) or set(mods) != sources:
        raise SystemExit(f"Missing or duplicate module in {paper}")
    check(lean, [m + ".lean" for m in mods])
    log = (paper / "build.txt").read_text()
    if (re.findall(r"^Checking (\w+)\.lean$", log, re.M) != mods or
        not log.rstrip().endswith("PASS " + paper.name) or "sorryAx" in log):
        raise SystemExit(f"Review build log for {paper}")
    print(f"OK {paper.name} ({len(mods)} Lean sources)")
