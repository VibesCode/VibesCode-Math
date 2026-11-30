#!/usr/bin/env bash
# Builds the large kernel proofs that check.sh leaves out (VibesCodeMathLarge). Each piece file needs about 10 GB of
# memory and one to two minutes, so the files are built one at a time. About 70 minutes in all on a 4-core machine.
set -euo pipefail
cd "$(dirname "$0")"
L=VibesCodeMathLarge.Erdos1056UpTo16
lake build "$L.Core"
for f in VibesCodeMathLarge/Erdos1056UpTo16/P*.lean; do m=$(basename "$f" .lean); echo "building $m"; lake build "$L.$m" >/dev/null; done
out=$(lake build "$L.Challenge" "$L.Verify" 2>&1) || { echo "$out" | grep -E "error"; exit 1; }
for t in erdos1056_up_to_sixteen_check Erdos1056UpTo16.second_translation_holds; do
  [[ "$out" == *"'$t' depends on axioms: [propext, Classical.choice, Quot.sound]"* ]] && echo "$t: ok, standard axioms only" || { echo "$t: unexpected axioms"; exit 1; }
done
echo "All large checks passed."
