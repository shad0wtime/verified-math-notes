#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for mod in FrogsRing FrogsUnequal FrogsSingleton; do
  echo "+ lean -DwarningAsError=true -o $mod.olean $mod.lean"
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
echo 'All three source builds and kernel checks: exit 0.'
echo '+ leanchecker -v FrogsRing FrogsUnequal FrogsSingleton'
leanchecker -v FrogsRing FrogsUnequal FrogsSingleton
echo 'Module replay: exit 0.'
cert=$(mktemp)
trap 'rm -f "$cert"' EXIT
echo '+ leanexport FrogsSingleton -- <eleven theorem names listed in script>'
leanexport FrogsSingleton -- FrogsRing.balanced_spectrum FrogsRing.dudeney_twelve \
 FrogsRing.problem_48_exact FrogsRing.start_is_paper_start FrogsRing.paper_white_slot \
 FrogsRing.paper_black_slot FrogsRing.near_spectrum FrogsRing.singleton_spectrum \
 FrogsRing.singleton_white_spectrum FrogsRing.singleton_windings FrogsRing.mirror_attainablePQ > "$cert"
echo '+ leanchecker-paranoid --from-export <certificate>'
leanchecker-paranoid --from-export "$cert"
echo 'Paranoid kernel replay: exit 0.'
echo '+ lean4lean --import <certificate>'
lean4lean --import "$cert"
echo 'Independent Lean-in-Lean recheck: exit 0.'

