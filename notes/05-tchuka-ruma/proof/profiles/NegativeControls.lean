import K1
import Winning
open Sowing
namespace NegativeControls

/-- Remove the required exit from the looping portion of the seven-score automaton. -/
def omittedExit : Graph := K1.a7.set! 2 ⟨false,[(2,1)]⟩
theorem missing_exit_is_detected : tableOK K1.a6 omittedExit K1.t7 = false := by decide +kernel

/-- Falsely raise the asserted minimum length at the root from 11 to 12. -/
def inflatedDistance := K1.d.set! 0 12
theorem bad_distance_is_detected : distOK K1.a7 inflatedDistance = false := by decide +kernel

/-- Alter the first recorded carry of the genuine 26-score witness by one. -/
def damage : Trace → Trace
 | (w,h::hs)::ts => (w,(h+1)::hs)::ts
 | t => t
theorem bad_carry_is_detected :
  traceOK (List.replicate 35 4) (damage Winning.trace4) = false := by decide +kernel

#print axioms missing_exit_is_detected
#print axioms bad_distance_is_detected
#print axioms bad_carry_is_detected
end NegativeControls
