#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD${LEAN_PATH:+:${LEAN_PATH}}"
lean --version
echo '+ lean -DwarningAsError=true -o SymmetricCarries.olean SymmetricCarries.lean'
lean -DwarningAsError=true -o SymmetricCarries.olean SymmetricCarries.lean
echo '+ lean -DwarningAsError=true -o PositionalNumerals.olean PositionalNumerals.lean'
lean -DwarningAsError=true -o PositionalNumerals.olean PositionalNumerals.lean
echo 'Both elaborations and kernel checks: exit 0.'
echo '+ leanchecker -v SymmetricCarries PositionalNumerals'
leanchecker -v SymmetricCarries PositionalNumerals
echo 'Module replay: exit 0.'
cert=$(mktemp)
trap 'rm -f "$cert"' 0
echo '+ leanexport PositionalNumerals -- [the fourteen theorem names below]'
leanexport PositionalNumerals -- SymmetricCarries.symmetric_forces_units \
 SymmetricCarries.base_divisible_forces_symmetry SymmetricCarries.symmetric_iff_dvd \
 SymmetricCarries.every_carry_divisible SymmetricCarries.carry_is_zero_or_max \
 SymmetricCarries.adjacent_units_digits SymmetricCarries.digits_primitive \
 SymmetricCarries.unit_pair_gcd_one SymmetricCarries.exists_symmetric_iff \
 SymmetricCarries.one_digit_impossible SymmetricCarries.columns_imply_reversal_product \
 SymmetricCarries.reversal_product_gives_columns SymmetricCarries.numeral_symmetric_iff_dvd \
 SymmetricCarries.numeral_carries_and_digits > "$cert"
echo '+ leanchecker-paranoid --from-export <export>'
leanchecker-paranoid --from-export "$cert"
echo 'Paranoid kernel replay: exit 0.'
echo '+ lean4lean --import <export>'
lean4lean --import "$cert"
echo 'Independent Lean-in-Lean recheck: exit 0.'
