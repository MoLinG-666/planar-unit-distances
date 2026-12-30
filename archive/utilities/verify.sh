#!/bin/bash
set -euo pipefail
cd /root/unit-distance
source utilities/leanenv
out=/root/unit-distance/reports/"${1:-v1}"
mkdir -p "$out"
cd "$WORK"
lean --version | tee "$out/version.txt"
for file in QuantCheck PlainCheck; do
 lean -j 2 -DwarningAsError=true "$file.lean" | tee "$out/$file.txt"
 expected=$(grep -c '^#print axioms ' "$file.lean")
 actual=$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/$file.txt" || true)
 if [[ "$actual" != "$expected" ]] || grep -Eq 'sorryAx|error:' "$out/$file.txt"; then
    echo "Unexpected axiom report. Inspect $out/$file.txt." >&2
    exit 1
 fi
 echo "$file passed $actual axiom checks."
done
lean -j 2 --run BatchReplay.lean $(cat modules.txt) | tee "$out/kernel-replay.txt"
grep -Fxq 'Kernel replay succeeded.' "$out/kernel-replay.txt"
echo "Lean replay and axiom checks passed."
