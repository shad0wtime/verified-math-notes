#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD${LEAN_PATH:+:${LEAN_PATH}}"
lean --version
case "$(lean --version)" in *"version 4.37.1,"*) ;; *) echo 'Requires Lean 4.37.1' >&2; exit 1;; esac
for module in Parking BlockProduct Cut Counting PhysicalCounting Geometry AssemblyBase Assembly Repeated Schedule Compact; do
  echo "+ lean -DwarningAsError=true -o $module.olean $module.lean"
  lean -DwarningAsError=true -o "$module.olean" "$module.lean"
  echo "+ leanchecker -v $module"
  leanchecker -v "$module"
done
work=$(mktemp -d)
trap 'rm -f "$work/check.export"; rmdir "$work"' 0
for module in Parking Compact Repeated; do
  if [ "$module" = Parking ]; then
    set -- FrustratedParking.original_joint_law FrustratedParking.direct_block_canonical
  elif [ "$module" = Compact ]; then
    set -- FrustratedParking.Compact.original_binomial_product FrustratedParking.Assembly.dimension_parameter
  else
    set -- FrustratedParking.consecutive_tie_not_lucky
  fi
  echo "+ leanexport $module -- $*"
  leanexport "$module" -- "$@" > "$work/check.export"
  echo "+ leanchecker-paranoid --from-export [proof object]"
  leanchecker-paranoid --from-export "$work/check.export"
  echo "+ lean4lean --import [proof object]"
  lean4lean --import "$work/check.export"
done
echo 'All strict elaboration, module replay, paranoid replay, and independent Lean-in-Lean checks passed.'
