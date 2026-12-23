import FourSeedSlice00
import FourSeedSlice01
import FourSeedSlice02
import FourSeedSlice03
import FourSeedSlice04
import FourSeedSlice05
import FourSeedSlice06
import FourSeedSlice07
import FourSeedSlice08
import FourSeedSlice09
import FourSeedSlice10
import FourSeedSlice11
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sowing.Packed.Fourth
private theorem allRows : FrontRegion A26 31 marked 0 marked.n := (joinFront (joinFront (joinFront good0 (joinFront good1 good2)) (joinFront good3 (joinFront good4 good5))) (joinFront (joinFront good6 (joinFront good7 good8)) (joinFront good9 (joinFront good10 good11))))
/-- For this concrete 28,116-state machine, every possible last-step input is
blocked. No earlier automaton computation is assumed by this theorem. -/
theorem concrete_last_layer {x y} (acc : Accept A26 0 x) : ¬Backward 31 1 x y 0 := by
  intro step
  have no := frontierBlocks allRows step rfl 0 (by decide +kernel) (by decide +kernel)
  exact no acc

/-- The *one remaining premise* states precisely what is not kernel-certified for
load four: every reachable 26-score word belongs to the concrete input machine. -/
def EarlierCoverage : Prop := ∀ n b, Play 4 n 26 b → Accept A26 0 b.reverse

theorem conditional_ceiling (coverage : EarlierCoverage) {n r b} (play : Play 4 n r b) : r ≤ 26 := by
  by_cases h : r≤26
  · exact h
  · obtain ⟨w,hp⟩ := prefix_play play 27 (by omega)
    cases hp with
    | score prev last =>
      exact (concrete_last_layer (coverage n _ prev) ((actual_reverse_turn prev).mp last)).elim

#print axioms concrete_last_layer
#print axioms conditional_ceiling
end Sowing.Packed.Fourth
