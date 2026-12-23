#!/bin/sh
# Rebuild all proof modules from source (no network, no Mathlib).
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
LEAN=${LEAN:-lean}
export LEAN
"$LEAN" --version
for m in Model Frame Cut JoinBase JoinMixed JoinShell Growth Drawing Coordinates KernelCore; do
  "$LEAN" -o "Great/$m.olean" "Great/$m.lean"
done
# POSIX shell; set JOBS=1 to reduce memory use. Modules are independent.
printf '%s\n' KB14 KB13 KB12 KB11 KB10 KB9 KB8 KB7 KB6 KB5 KShell KClear | xargs -P "${JOBS:-2}" -I % sh -c '"$LEAN" -j 1 -o "Great/%.olean" "Great/%.lean"'
"$LEAN" -o Great/KernelTheorem.olean Great/KernelTheorem.lean
