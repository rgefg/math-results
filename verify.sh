#!/usr/bin/env bash
# From a compiled Mathlib v4.19.0 checkout run lake env bash /path/to/verify.sh <slug>.
set -euo pipefail
repo="$(cd "$(dirname "$0")" && pwd)"
if [[ $# -ne 1 || ! "$1" =~ ^[a-z0-9-]+$ || ! -f "$repo/$1/lean/modules" ]]; then
    echo "Usage: bash verify.sh PAPER-DIRECTORY" >&2
    exit 2
fi
src="$repo/$1/lean"
verify_hashes() {
  if command -v sha256sum >/dev/null; then
    sha256sum -c SHA256SUMS
  else
    shasum -a 256 -c SHA256SUMS
  fi
}
(cd "$repo/$1" && verify_hashes)
compiler="$(command -v "${LEAN:-lean}")"
if [[ "$compiler" != /* ]]; then compiler="$PWD/$compiler"; fi
"$compiler" --version | grep -F 'version 4.19.0,'
: "${LEAN_PATH:?Run from a built Mathlib v4.19.0 checkout via lake env}"
IFS=: read -r -a entries <<< "$LEAN_PATH"
paths=""
for entry in "${entries[@]}"; do
  [[ -n "$entry" ]] || continue
  if [[ "$entry" != /* ]]; then entry="$PWD/$entry"; fi
  paths="$paths:$entry"
done
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp "$src"/*.lean "$src"/SHA256SUMS "$scratch/"
cd "$scratch"
verify_hashes
export LEAN_PATH="$scratch$paths" LEAN_NUM_THREADS=1
while IFS= read -r mod; do
  [[ "$mod" =~ ^[A-Za-z0-9_]+$ ]] || exit 2
  echo "Checking $mod.lean"
  "$compiler" -j1 -s131072 -o "$mod.olean" "$mod.lean"
done < "$src/modules"
echo "PASS $1"
