#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN="${LEAN:-lean}" LEAN_PATH=.
"$LEAN" --version
for mod in Geometry Examples Vertices Finite Fixed Arrangement Transfer Rigidity AllAngles Octagon Symmetries Normalization; do
  echo "Checking $mod"
  "$LEAN" -j1 -o "$mod.olean" "$mod.lean"
done
python3 verify_centres.py
"$LEAN" -j1 -o Main.olean Main.lean
"$LEAN" -j1 -o Reduction.olean Reduction.lean
python3 verify_boxes.py
python3 paper_checks/check_runner_up.py
python3 paper_checks/check_winner.py
