import Geometry

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

namespace Crescents
open Std Lean.Grind
abbrev Layout := List Nat

def queen (i j : Nat) : Bool :=
  let x := i % 8; let y := i / 8; let u := j % 8; let v := j / 8
  x == u || y == v || x+y == u+v || x+v == u+y

def dominates (Q : Layout) : Bool := (List.range 64).all fun j => Q.any fun i => queen i j

def rot (i : Nat) : Nat := 8*(i%8)+(7-i/8)
def mir (i : Nat) : Nat := 8*(i/8)+(7-i%8)
def rotations (Q : Layout) := [Q, Q.map rot, (Q.map rot).map rot, ((Q.map rot).map rot).map rot]
def insertTile (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j::js => if i ≤ j then i::j::js else j::insertTile i js
def orderTiles : List Nat → List Nat
  | [] => []
  | i::is => insertTile i (orderTiles is)
def orbit (Q : Layout) := ((rotations Q ++ rotations (Q.map mir)).map orderTiles).eraseDups

def reps : List Layout := [[2,15,31,40,53],[9,15,39,40,60],[9,22,39,40,60],[3,14,31,32,60]]
def winner : Layout := [1,8,47,54,61]
def copies := (reps.flatMap orbit).eraseDups

theorem four_distinct_orbits :
    reps.length = 4 ∧ copies.length = 32 ∧ (reps.all fun q => (orbit q).length == 8) = true ∧
    (copies.all fun q => dominates q && !(orbit winner).contains q) = true := by decide +kernel

/-- All representatives are sets of five distinct legal tile indices and dominate all 64 tiles. -/
theorem representatives_dominate : (reps.all fun q =>
    q.length == 5 && q.eraseDups.length == 5 && q.all (· < 64) && dominates q) = true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

def tileX (i : Nat) : R := (2 : R) * ((i%8 : Nat) : R) - 7
def tileY (i : Nat) : R := (2 : R) * ((i/8 : Nat) : R) - 7

def CarpetFits (Q : Layout) (p q h k : R) : Prop :=
  (∀ u v, CarpetPoint p q h k u v → -8 ≤ u ∧ u ≤ 8 ∧ -8 ≤ v ∧ v ≤ 8) ∧
    ∀ i ∈ Q, ¬ ∃ u v, CarpetInterior p q h k u v ∧ TileInterior (tileX i) (tileY i) u v

theorem carpet1 : CarpetFits [2,15,31,40,53] (7:R) 3 (-1) ((-3/5)) := by
  constructor
  · intro u v hs
    apply board_containment (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hs
  · intro i hi
    apply separator_sound (by grind) (by grind) (by grind)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · unfold Separator
      right; right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; right; right; right; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
theorem carpet2 : CarpetFits [9,15,39,40,60] (7:R) 3 ((-3/4)) ((1/2)) := by
  constructor
  · intro u v hs
    apply board_containment (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hs
  · intro i hi
    apply separator_sound (by grind) (by grind) (by grind)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · unfold Separator
      right; right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; right; right; right; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
theorem carpet3 : CarpetFits [9,22,39,40,60] (7:R) 3 ((-23/29)) ((15/29)) := by
  constructor
  · intro u v hs
    apply board_containment (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hs
  · intro i hi
    apply separator_sound (by grind) (by grind) (by grind)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · unfold Separator
      right; right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; right; right; right; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
theorem carpet4 : CarpetFits [3,14,31,32,60] (7:R) 3 ((-1/5)) (0) := by
  constructor
  · intro u v hs
    apply board_containment (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hs
  · intro i hi
    apply separator_sound (by grind) (by grind) (by grind)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · unfold Separator
      right; right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; right; right; right; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
theorem carpet5 : CarpetFits [1,8,47,54,61] (8:R) 0 (0) (0) := by
  constructor
  · intro u v hs
    apply board_containment (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hs
  · intro i hi
    apply separator_sound (by grind) (by grind) (by grind)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · unfold Separator
      right; right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
    · unfold Separator
      right; right; right; right; left; simp only [tileX,tileY,NormalA,NormalB]; grind
theorem runner_constructions (Q : Layout) (hQ : Q ∈ reps) :
    ∃ h k : R, CarpetFits Q 7 3 h k ∧ ((7:R)*7+3*3)/2=29 := by
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl|rfl|rfl
  · exact ⟨_,_,carpet1,by grind⟩
  · exact ⟨_,_,carpet2,by grind⟩
  · exact ⟨_,_,carpet3,by grind⟩
  · exact ⟨_,_,carpet4,by grind⟩

#print axioms representatives_dominate
#print axioms four_distinct_orbits
#print axioms runner_constructions
#print axioms carpet5
end Crescents
