import Assembly
import Schedule

/-! The compact all-size binomial law for the literal physical simulator and
the exact, positive rise/tie/lucky event named by a block specification. -/
namespace FrustratedParking.Compact
open Cut Assembly BlockProduct Schedule

theorem original_binomial_product (shapes : List (List Group)) (h : Nat)
    (nonempty : ∀ g ∈ shapes, g ≠ []) :
    original (carCount shapes) h (requirements (gapAt (rows shapes)) (luckAt (rows shapes))) =
      binom (dim (specBlocks shapes)+h) h * binomialFactors (specBlocks shapes) := by
  rw [← groupedPairs_original,grouped_binomial_product shapes h nonempty]

end FrustratedParking.Compact
#print axioms FrustratedParking.Compact.original_binomial_product
