#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
mods=(Sowing Collision Padding Rectangle Hands Single Cutoff Consequences)
for mod in "${mods[@]}"; do cp "$root/$mod.lean" "$dir/"; done
cd "$dir"
export LEAN_PATH=.
lean --version
for mod in "${mods[@]}"; do
  printf 'Checking %s.lean\n' "$mod"
  lean -o "$mod.olean" "$mod.lean"
done
printf 'All eight modules compiled successfully.\n'
