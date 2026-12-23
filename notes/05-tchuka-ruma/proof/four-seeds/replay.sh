#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$src"/*.lean "$work/"
cd "$work"
export LEAN_PATH=.
lean --version
for m in Sowing Packed Chunk CarryBounds Winning FourthObstruction FourSeedData FourSeedSlice00 FourSeedSlice01 FourSeedSlice02 FourSeedSlice03 FourSeedSlice04 FourSeedSlice05 FourSeedSlice06 FourSeedSlice07 FourSeedSlice08 FourSeedSlice09 FourSeedSlice10 FourSeedSlice11 FourSeedConclusion EmitA26; do
  echo "Checking $m"
  lean -j1 -s 65536 -o "$m.olean" "$m.lean"
done
lean --run EmitA26.lean > exported-rows.txt
cmp exported-rows.txt "$src/native/lean-a26-rows.txt"
echo 'All rows agree with saved native input.'
