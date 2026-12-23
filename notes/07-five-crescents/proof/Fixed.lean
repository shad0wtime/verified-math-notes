import Finite
import Vertices
namespace Crescents
open Std Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

theorem mask_bits (Q : List Nat) (m j : Nat) (legal : ∀ i ∈ Q, i<64) (hj : j<64) :
    (hitMask Q m).testBit j = (m.testBit j || Q.any fun i => queen i j) := by
  induction Q generalizing m with
  | nil => simp [hitMask]
  | cons i is ih =>
    have hi : i<64 := legal i (by simp)
    have htail : ∀ k ∈ is, k<64 := by intro k hk; exact legal k (by simp [hk])
    change (hitMask is (m ||| att i)).testBit j = _
    rw [ih _ htail,Nat.testBit_or,att_spec ⟨i,hi⟩ ⟨j,hj⟩]
    simp [Bool.or_assoc]

theorem full_dom (Q : List Nat) (legal : ∀ i ∈ Q, i<64) (dom : dominates Q=true) :
    (hitMask Q 0 &&& full)=full := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  unfold full
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hj : j<64
  · have h := List.all_eq_true.mp dom j (List.mem_range.mpr hj)
    rw [mask_bits Q 0 j legal hj,h]
    simp
  · simp [hj]

theorem scan_at {v : Vtx} {Q : List Nat} (board : Q.Sublist (List.range 64))
    (five : Q.length=5) (dom : dominates Q=true) (tiles : ∀ i ∈ Q, permitted v i=true)
    (cert : scan (poolAt v) 5 0 0=true) : listedMask (markMask Q)=true := by
  have sub := board.filter (permitted v)
  rw [List.filter_eq_self.mpr tiles] at sub
  have h := scan_sound sub 0 0 (five ▸ cert) (full_dom Q (by intro i hi; exact List.mem_range.mp (board.subset hi)) dom)
  exact h

/-- Every tile actually disjoint from an area-29 square at the admitted positive
orientation has a signed separator. The eight triangles of its square-plus-tile
Minkowski octagon are checked constructively, over any linearly ordered field. -/
theorem fixed_complete {h k x y : R}
    (disj : ¬ ∃ u v, CarpetInterior 7 3 h k u v ∧ TileInterior x y u v) :
    Separator 7 3 h k x y := by
  apply Classical.byContradiction
  intro no
  let X := x-h; let Y := y-k
  have hs : ¬ (8 ≤ X ∨ 8 ≤ -X ∨ 8 ≤ Y ∨ 8 ≤ -Y ∨ 72 ≤ 4*X+10*Y ∨ 72 ≤ -(4*X+10*Y) ∨ 72 ≤ 10*X-4*Y ∨ 72 ≤ -(10*X-4*Y)) := by
    dsimp [X,Y]; grind [Separator,NormalA,NormalB]
  have cones : (0 ≤ (8)*Y-(4)*X ∧ 0 ≤ (8)*X-(-2)*Y) ∨ (0 ≤ (-2)*Y-(8)*X ∧ 0 ≤ (8)*X-(-4)*Y) ∨ (0 ≤ (-4)*Y-(8)*X ∧ 0 ≤ (-2)*X-(-8)*Y) ∨ (0 ≤ (-8)*Y-(-2)*X ∧ 0 ≤ (-4)*X-(-8)*Y) ∨ (0 ≤ (-8)*Y-(-4)*X ∧ 0 ≤ (-8)*X-(2)*Y) ∨ (0 ≤ (2)*Y-(-8)*X ∧ 0 ≤ (-8)*X-(4)*Y) ∨ (0 ≤ (4)*Y-(-8)*X ∧ 0 ≤ (2)*X-(8)*Y) ∨ (0 ≤ (8)*Y-(2)*X ∧ 0 ≤ (4)*X-(8)*Y) := by grind (branches := 32)
  rcases cones with hc | hc | hc | hc | hc | hc | hc | hc
  · let l : R := ((8)*X-(-2)*Y)/72
    let m : R := ((8)*Y-(4)*X)/72
    have hlm : 0 ≤ l ∧ 0 ≤ m ∧ l+m < 1 := by dsimp only [l,m]; grind
    apply disj
    refine ⟨h+(7)*l+(-3)*m,k+(3)*l+(7)*m,?_,?_⟩
    · refine ⟨(1)*l+(1)*m,(1)*l+(-1)*m,?_⟩
      grind
    · unfold TileInterior
      dsimp only [l,m,X,Y] at *; grind
  · let l : R := ((8)*X-(-4)*Y)/16
    let m : R := ((-2)*Y-(8)*X)/16
    have hlm : 0 ≤ l ∧ 0 ≤ m ∧ l+m < 1 := by dsimp only [l,m]; grind
    apply disj
    refine ⟨h+(-3)*l+(-3)*m,k+(7)*l+(7)*m,?_,?_⟩
    · refine ⟨(1)*l+(1)*m,(-1)*l+(-1)*m,?_⟩
      grind
    · unfold TileInterior
      dsimp only [l,m,X,Y] at *; grind
  · let l : R := ((-2)*X-(-8)*Y)/72
    let m : R := ((-4)*Y-(8)*X)/72
    have hlm : 0 ≤ l ∧ 0 ≤ m ∧ l+m < 1 := by dsimp only [l,m]; grind
    apply disj
    refine ⟨h+(-3)*l+(-7)*m,k+(7)*l+(-3)*m,?_,?_⟩
    · refine ⟨(1)*l+(-1)*m,(-1)*l+(-1)*m,?_⟩
      grind
    · unfold TileInterior
      dsimp only [l,m,X,Y] at *; grind
  · let l : R := ((-4)*X-(-8)*Y)/16
    let m : R := ((-8)*Y-(-2)*X)/16
    have hlm : 0 ≤ l ∧ 0 ≤ m ∧ l+m < 1 := by dsimp only [l,m]; grind
    apply disj
    refine ⟨h+(-7)*l+(-7)*m,k+(-3)*l+(-3)*m,?_,?_⟩
    · refine ⟨(-1)*l+(-1)*m,(-1)*l+(-1)*m,?_⟩
      grind
    · unfold TileInterior
      dsimp only [l,m,X,Y] at *; grind
  · let l : R := ((-8)*X-(2)*Y)/72
    let m : R := ((-8)*Y-(-4)*X)/72
    have hlm : 0 ≤ l ∧ 0 ≤ m ∧ l+m < 1 := by dsimp only [l,m]; grind
    apply disj
    refine ⟨h+(-7)*l+(3)*m,k+(-3)*l+(-7)*m,?_,?_⟩
    · refine ⟨(-1)*l+(-1)*m,(-1)*l+(1)*m,?_⟩
      grind
    · unfold TileInterior
      dsimp only [l,m,X,Y] at *; grind
  · let l : R := ((-8)*X-(4)*Y)/16
    let m : R := ((2)*Y-(-8)*X)/16
    have hlm : 0 ≤ l ∧ 0 ≤ m ∧ l+m < 1 := by dsimp only [l,m]; grind
    apply disj
    refine ⟨h+(3)*l+(3)*m,k+(-7)*l+(-7)*m,?_,?_⟩
    · refine ⟨(-1)*l+(-1)*m,(1)*l+(1)*m,?_⟩
      grind
    · unfold TileInterior
      dsimp only [l,m,X,Y] at *; grind
  · let l : R := ((2)*X-(8)*Y)/72
    let m : R := ((4)*Y-(-8)*X)/72
    have hlm : 0 ≤ l ∧ 0 ≤ m ∧ l+m < 1 := by dsimp only [l,m]; grind
    apply disj
    refine ⟨h+(3)*l+(7)*m,k+(-7)*l+(3)*m,?_,?_⟩
    · refine ⟨(-1)*l+(1)*m,(1)*l+(1)*m,?_⟩
      grind
    · unfold TileInterior
      dsimp only [l,m,X,Y] at *; grind
  · let l : R := ((4)*X-(8)*Y)/16
    let m : R := ((8)*Y-(2)*X)/16
    have hlm : 0 ≤ l ∧ 0 ≤ m ∧ l+m < 1 := by dsimp only [l,m]; grind
    apply disj
    refine ⟨h+(7)*l+(7)*m,k+(3)*l+(3)*m,?_,?_⟩
    · refine ⟨(1)*l+(1)*m,(1)*l+(1)*m,?_⟩
      grind
    · unfold TileInterior
      dsimp only [l,m,X,Y] at *; grind
#print axioms fixed_complete
#print axioms scan_at
end Crescents
