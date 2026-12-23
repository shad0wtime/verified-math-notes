import Main
import Octagon
import AllAngles
import Rigidity
namespace Crescents
open Std Lean.Grind Boxes
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def dx (i j : Nat) : Int := Int.ofNat (i%8)-Int.ofNat (j%8)
def dy (i j : Nat) : Int := Int.ofNat (i/8)-Int.ofNat (j/8)
def aa (i j : Nat) := dx i j+dy i j-2
def ba (i j : Nat) := dy i j-dx i j
def ab' (i j : Nat) := dx i j-dy i j-2
def bb (i j : Nat) := dx i j+dy i j
def shortI (a b : Int) : Prop :=
  a.toNat*a.toNat+b.toNat*b.toNat≤58
/-- The exact finite integer comparison performed on an opposed pair.  'i' is the
positive-side tile; reversing the pair represents the other order. -/
def collision (f : Nat → Side) (i j : Nat) : Prop :=
  (f i=.gp ∧ f j=.gm ∧ shortI (aa i j) (ba i j)) ∨
  (f i=.jp ∧ f j=.jm ∧ shortI (ab' i j) (bb i j))

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

def actual (p q h k : R) (i : Nat) (z : Side) : Prop :=
  let X := (tileX i:R)-h; let Y := (tileY i:R)-k
  threshold z (p+1) (p*p+q*q+2*p) ≤ sel z X Y (NormalA p q X Y) (NormalB p q X Y)

/-- Precise interface for the outstanding global census: every geometrically
valid assignment on the given board/box contains an opposite decisive pair. -/
def Forces (Q : Layout) (p q h k : R) : Prop :=
  ∀ f : Nat→Side, (∀ i ∈ Q, actual p q h k i (f i)) →
    ∃ i ∈ Q, ∃ j ∈ Q, collision f i j

theorem presentation {p q h k : R} {i : Nat} :
    Separator p q h k (tileX i) (tileY i) → ∃ z : Side, actual p q h k i z := by
  intro v
  rcases v with w|w|w|w|w|w|w|w
  · exact ⟨.xp,w⟩
  · exact ⟨.xm,w⟩
  · exact ⟨.yp,w⟩
  · exact ⟨.ym,w⟩
  · exact ⟨.gp,w⟩
  · exact ⟨.gm,w⟩
  · exact ⟨.jp,w⟩
  · exact ⟨.jm,w⟩

private theorem clipped (a : Int) : (a:R) ≤ (a.toNat:R) := by
  have cap : a ≤ Int.ofNat a.toNat := Int.self_le_toNat a
  have h : 0 ≤ Int.ofNat a.toNat - a := by omega
  have v := OrderedRing.nonneg_intCast_of_nonneg (R:=R) _ h
  rw [Ring.intCast_sub,Int.ofNat_eq_natCast,Ring.intCast_natCast] at v
  grind

theorem contacts_force {p q h k : R} {i j : Nat} {f : Nat→Side} (q0:0≤q) (ord:q≤p)
    (large:58≤p*p+q*q) (ai:actual p q h k i (f i)) (aj:actual p q h k j (f j))
    (c:collision f i j) : p=7 ∧ q=3 ∧ (p*p+q*q)/2=29 := by
  have hp : 0≤p := by grind
  rcases c with ⟨z,w,n⟩|⟨z,w,n⟩
  · rw [z] at ai; rw [w] at aj
    have ha : 2*(aa i j:R) = (tileX i-tileX j)+(tileY i-tileY j)-4 := by
      simp only [aa,dx,dy,tileX,tileY,Ring.intCast_sub,Ring.intCast_add,Int.ofNat_eq_natCast,Ring.intCast_natCast]; grind
    have hb : 2*(ba i j:R) = (tileY i-tileY j)-(tileX i-tileX j) := by
      simp only [ba,dx,dy,tileX,tileY,Ring.intCast_sub,Ring.intCast_add,Int.ofNat_eq_natCast,Ring.intCast_natCast]; grind
    exact forced_orientation hp q0 ord large (opposeA ai aj ha hb) (clipped _) (clipped _) n
  · rw [z] at ai; rw [w] at aj
    have ha : 2*(ab' i j:R) = (tileX i-tileX j)-(tileY i-tileY j)-4 := by
      simp only [ab',dx,dy,tileX,tileY,Ring.intCast_sub,Ring.intCast_add,Int.ofNat_eq_natCast,Ring.intCast_natCast]; grind
    have hb : 2*(bb i j:R) = (tileX i-tileX j)+(tileY i-tileY j) := by
      simp only [bb,dx,dy,tileX,tileY,Ring.intCast_sub,Ring.intCast_add,Int.ofNat_eq_natCast,Ring.intCast_natCast]; grind
    exact forced_orientation hp q0 ord large (opposeB ai aj ha hb) (clipped _) (clipped _) n

/-- End-to-end mathematical reduction, with ONE explicit, unproved-in-Lean
forcing hypothesis. This theorem is *not* an unconditional proof of the all-angle result. -/
theorem classification_of_forcing {Q : Layout} {p q h k:R}
    (board : Q.Sublist (List.range 64)) (five : Q.length=5) (dom : dominates Q=true)
    (q0:0≤q) (ord:q≤p) (large:58≤p*p+q*q) (fit:CarpetFits Q p q h k)
    (cert:Forces Q p q h k) :
    p=7 ∧ q=3 ∧ (p*p+q*q)/2=29 ∧ ∃ P ∈ (copies ++ orbit winner), ∀ i, i∈Q ↔ i∈P := by
  classical
  have hp : 0<p := by
    apply Classical.byContradiction; intro hn
    have e : p=0 ∧ q=0 := by grind
    rw [e.1,e.2] at large
    exact (by grind : ¬((58:R)≤0*0+0*0)) large
  have choose (i:Nat) : ∃ z : Side, i∈Q → actual p q h k i z := by
    by_cases hi : i∈Q
    · obtain ⟨z,v⟩ := presentation (separator_complete hp q0 ord (fit.2 i hi))
      exact ⟨z,fun _=>v⟩
    · exact ⟨.xp,fun h=>False.elim (hi h)⟩
  let f := fun i => Classical.choose (choose i)
  have hf : ∀ i ∈ Q, actual p q h k i (f i) := fun i hi=>Classical.choose_spec (choose i) hi
  obtain ⟨i,hi,j,hj,c⟩ := cert f hf
  obtain ⟨rfl,rfl,ar⟩ := contacts_force q0 ord large (hf i hi) (hf j hj) c
  exact ⟨rfl,rfl,ar,classified_fixed_orientation board five dom fit⟩
#print axioms contacts_force
#print axioms classification_of_forcing
end Crescents
