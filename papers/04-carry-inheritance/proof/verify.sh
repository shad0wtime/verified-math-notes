#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean --version
modules='SymmetricCarries PositionalNumerals CarryInheritance Recognition Segments Shells Automaton NumeralLink FamilyDecision OuterDigits AllResults'
for mod in $modules; do
  echo "+ lean -DwarningAsError=true -o $mod.olean $mod.lean"
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
for mod in $modules; do
  echo "+ leanchecker -v $mod"
  leanchecker -v "$mod"
done
cert=$(mktemp)
trap 'rm -f "$cert"' 0
echo '+ leanexport AllResults -- (exact list in verify.sh)'
leanexport AllResults -- CarryInheritance.columns_are_canonical CarryInheritance.identified_carry_word CarryInheritance.fixed_carry_lift CarryInheritance.actual_numeral_lift CarryInheritance.columns_from_finite CarryInheritance.witness_products CarryInheritance.witness_words CarryInheritance.good_lower CarryInheritance.bad_lower CarryInheritance.counterexample_in_every_lifted_base CarryInheritance.equal_upper_multiplier_lower_base_not_sufficient CarryInheritance.outer_columns CarryInheritance.same_ends_force_same_multiplier CarryInheritance.numerals_same_ends_same_multiplier CarryInheritance.Recognition.upper_pair_formulas CarryInheritance.Recognition.lower_next_iff CarryInheritance.Recognition.reachDecider CarryInheritance.Recognition.actual_family_iff CarryInheritance.Recognition.reach_iff_result CarryInheritance.Recognition.state_bound CarryInheritance.Recognition.familyQuery CarryInheritance.Recognition.someInheritsDecider CarryInheritance.Recognition.everyInheritsDecider > "$cert"
echo '+ leanchecker-paranoid --from-export <export>'
leanchecker-paranoid --from-export "$cert"
echo '+ lean4lean --import <export>'
lean4lean --import "$cert"
echo '+ lean -DwarningAsError=true Examples.lean (actual executable decision procedure)'
lean -DwarningAsError=true Examples.lean
echo '+ python3 check_inheritance.py (independent finite corroboration, not a proof of the universal theorems)'
python3 check_inheritance.py
echo 'PASS: all elaborations, module replay, paranoid kernel, independent Lean-in-Lean replay, executable decision regressions, Python enumeration.'
