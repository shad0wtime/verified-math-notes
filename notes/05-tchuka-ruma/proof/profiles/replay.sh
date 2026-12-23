#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$src"/*.lean "$work"
cd "$work"
export LEAN_PATH=.
lean --version
for m in Sowing Winning K1 K2 Padding Profile1 Profile2 Inverse OneSeedPattern Collision CarryBounds Packed Chunk Metric Seed3L01 Seed3L02 Seed3L03 Seed3L04 Seed3L05 Seed3L06 Seed3L07 Seed3L08 Seed3L09 Seed3L10 Seed3L11 Seed3L12 Seed3L13Data Seed3L13Slice00 Seed3L13Slice01 Seed3L13Slice02 Seed3L13Slice03 Seed3L13Slice04 Seed3L13Slice05 Seed3L13Slice06 Seed3L13Slice07 Seed3L13Slice08 Seed3L13Slice09 Seed3L13Slice10 Seed3L13Slice11 Seed3L13Slice12 Seed3L13Slice13 Seed3L13Slice14 Seed3L13Slice15 Seed3L13Slice16 Seed3L13 Seed3L14 Min3L01 Min3L02 Min3L03 Min3L04 Min3L05 Min3L06 Min3L07 Min3L08 Min3L09 Min3L10 Min3L11 Min3L12 Min3L13 Profile3 NegativeControls Audit12 AuditFinal; do
  printf 'Checking %s
' "$m"
  lean -j1 -s 65536 -o "$m.olean" "$m.lean"
done
