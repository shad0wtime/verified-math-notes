#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp "$here"/*.lean "$out/"
cd "$out"
export LEAN_PATH=.
lean --version
for f in Sowing Collision Rectangle Hands Single Cutoff Periodic Sources Uniform Finite; do
  lean -j1 -o "$f.olean" "$f.lean"
done
