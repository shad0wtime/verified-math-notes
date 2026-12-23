import Transfer
import tests.At0
import tests.At1
import tests.At2
import tests.At3
import tests.At4
import tests.At5
import tests.At6
import tests.At7
import tests.At8
import tests.At9
import tests.At10
import tests.At11
import tests.At12
import tests.At13
import tests.At14
import tests.At15
import tests.At16
import tests.At17
import tests.At18
import tests.At19
import tests.At20
import tests.At21
import tests.At22
import tests.At23
import tests.At24
import tests.At25
import tests.At26
import tests.At27
import tests.At28
import tests.At29
import tests.At30
import tests.At31
import tests.At32
import tests.At33
import tests.At34
import tests.At35
import tests.At36
import tests.At37
import tests.At38
import tests.At39
import tests.At40
import tests.At41
import tests.At42
import tests.At43
import tests.At44
import tests.At45
import tests.At46
import tests.At47
import tests.At48
import tests.At49
import tests.At50
import tests.At51

namespace Crescents
open Std Lean.Grind
set_option maxRecDepth 20000
theorem every_listed (v : Vtx) (hv : v∈listed) : scan (poolAt v) 5 0 0=true := by
  simp only [listed,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [poolOk0]; exact scanOk0
  · rw [poolOk1]; exact scanOk1
  · rw [poolOk2]; exact scanOk2
  · rw [poolOk3]; exact scanOk3
  · rw [poolOk4]; exact scanOk4
  · rw [poolOk5]; exact scanOk5
  · rw [poolOk6]; exact scanOk6
  · rw [poolOk7]; exact scanOk7
  · rw [poolOk8]; exact scanOk8
  · rw [poolOk9]; exact scanOk9
  · rw [poolOk10]; exact scanOk10
  · rw [poolOk11]; exact scanOk11
  · rw [poolOk12]; exact scanOk12
  · rw [poolOk13]; exact scanOk13
  · rw [poolOk14]; exact scanOk14
  · rw [poolOk15]; exact scanOk15
  · rw [poolOk16]; exact scanOk16
  · rw [poolOk17]; exact scanOk17
  · rw [poolOk18]; exact scanOk18
  · rw [poolOk19]; exact scanOk19
  · rw [poolOk20]; exact scanOk20
  · rw [poolOk21]; exact scanOk21
  · rw [poolOk22]; exact scanOk22
  · rw [poolOk23]; exact scanOk23
  · rw [poolOk24]; exact scanOk24
  · rw [poolOk25]; exact scanOk25
  · rw [poolOk26]; exact scanOk26
  · rw [poolOk27]; exact scanOk27
  · rw [poolOk28]; exact scanOk28
  · rw [poolOk29]; exact scanOk29
  · rw [poolOk30]; exact scanOk30
  · rw [poolOk31]; exact scanOk31
  · rw [poolOk32]; exact scanOk32
  · rw [poolOk33]; exact scanOk33
  · rw [poolOk34]; exact scanOk34
  · rw [poolOk35]; exact scanOk35
  · rw [poolOk36]; exact scanOk36
  · rw [poolOk37]; exact scanOk37
  · rw [poolOk38]; exact scanOk38
  · rw [poolOk39]; exact scanOk39
  · rw [poolOk40]; exact scanOk40
  · rw [poolOk41]; exact scanOk41
  · rw [poolOk42]; exact scanOk42
  · rw [poolOk43]; exact scanOk43
  · rw [poolOk44]; exact scanOk44
  · rw [poolOk45]; exact scanOk45
  · rw [poolOk46]; exact scanOk46
  · rw [poolOk47]; exact scanOk47
  · rw [poolOk48]; exact scanOk48
  · rw [poolOk49]; exact scanOk49
  · rw [poolOk50]; exact scanOk50
  · rw [poolOk51]; exact scanOk51

theorem marks_bits (Q : List Nat) (m j : Nat) :
    (InsMask Q m).testBit j = (m.testBit j || decide (j ∈ Q)) := by
  induction Q generalizing m with
  | nil => simp [InsMask]
  | cons i is ih =>
    change (InsMask is (m ||| (1 <<< i))).testBit j = _
    rw [ih,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
    simp [List.mem_cons,Bool.or_assoc,eq_comm]

theorem named_of_mark {Q : Layout} (known : listedMask (markMask Q) = true) :
    ∃ P ∈ (copies ++ orbit winner), ∀ i, i∈Q ↔ i∈P := by
  have h := List.contains_iff_mem.mp known
  obtain ⟨P,hP,eqP⟩ := List.mem_map.mp h
  refine ⟨P,hP,?_⟩
  intro i
  have e := congrArg (fun m : Nat => m.testBit i) eqP
  change (InsMask P 0).testBit i = (InsMask Q 0).testBit i at e
  simpa [marks_bits,eq_comm] using e.symm

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-- Fixed-orientation end-to-end theorem. A legal five-queen covering admitting an actual
area-29 carpet with half-diagonal (7,3), at any field-valued translation, is on the
named list of four candidate runner-up orbits or is on the excluded winning orbit. -/
theorem classified_fixed_orientation {Q : Layout} {h k : R}
    (board : Q.Sublist (List.range 64)) (five : Q.length=5) (dom : dominates Q=true)
    (fit : CarpetFits Q 7 3 h k) :
    ∃ P ∈ (copies ++ orbit winner), ∀ i, i∈Q ↔ i∈P := by
  obtain ⟨v,hv,tiles⟩ := fixed_to_finite board fit
  exact named_of_mark (scan_at board five dom tiles (every_listed v hv))

#print axioms every_listed
#print axioms classified_fixed_orientation
#print axioms runner_constructions
#print axioms four_distinct_orbits
end Crescents
