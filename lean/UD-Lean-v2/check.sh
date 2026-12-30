#!/usr/bin/env bash
# Run from an extracted copy of the complete archive.
set -euo pipefail
cd "$(dirname "$0")"
case "$#" in
  0) cached=no ;;
  1) if [[ "$1" != "--cached" ]]; then echo "Usage: bash check.sh [--cached]" >&2; exit 2; fi
     cached=yes ;;
  *) echo "Usage: bash check.sh [--cached]" >&2; exit 2 ;;
esac
if ! command -v lean >/dev/null || ! command -v lake >/dev/null || ! command -v git >/dev/null; then
  echo "Install Git and Lean via Elan, then reopen your terminal. See README.md." >&2
  exit 1
fi
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
out=.lake/verification
mkdir -p "$out"
lean --version
if [[ "$cached" == no ]]; then
  lake exe cache get $(cat cache-modules.txt)
fi
lake build | tee "$out/build.txt"
for file in PlainCheck QuantCheck; do
  lake env lean -DwarningAsError=true "$file.lean" | tee "$out/$file.txt"
  expected=$(grep -c '^#print axioms ' "$file.lean")
  actual=$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/$file.txt" || true)
  if [[ "$actual" != "$expected" ]] || grep -Eq 'sorryAx|error:' "$out/$file.txt"; then
    echo "Unexpected axiom report. Inspect $out/$file.txt." >&2
    exit 1
  fi
  echo "$file passed $actual axiom checks."
done
lake env lean --run BatchReplay.lean $(cat modules.txt) | tee "$out/kernel-replay.txt"
grep -Fxq 'Kernel replay succeeded.' "$out/kernel-replay.txt"
echo "All three statements checked. Kernel replay passed."
