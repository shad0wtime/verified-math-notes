import Std

/-! Doubled board coordinates: the board is [-8,8]² and a tile has halfwidth 1.
A carpet with centre (h,k) has half-diagonals (p,q) and (-q,p), with 0 ≤ q ≤ p.
Its area in original tile units is (p²+q²)/2.  The lemmas are stated over every
linearly ordered field, not just rational test points. -/
namespace Crescents
open Std Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Parametrization by the two perpendicular sides; both parameters are open. -/
def CarpetInterior (p q h k u v : R) : Prop :=
  ∃ a b : R, -1 < a ∧ a < 1 ∧ -1 < b ∧ b < 1 ∧
    2*(u-h) = (p-q)*a+(p+q)*b ∧
    2*(v-k) = (p+q)*a-(p-q)*b

def TileInterior (x y u v : R) : Prop :=
  -1 < u-x ∧ u-x < 1 ∧ -1 < v-y ∧ v-y < 1

def CarpetPoint (p q h k u v : R) : Prop :=
  ∃ a b : R, -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 ∧
    2*(u-h) = (p-q)*a+(p+q)*b ∧
    2*(v-k) = (p+q)*a-(p-q)*b

def NormalA (p q x y : R) := (p-q)*x+(p+q)*y
def NormalB (p q x y : R) := (p+q)*x-(p-q)*y

def Separator (p q h k x y : R) : Prop :=
  let X := x-h
  let Y := y-k
  let n := p*p+q*q+2*p
  p+1 ≤ X ∨ p+1 ≤ -X ∨ p+1 ≤ Y ∨ p+1 ≤ -Y ∨
  n ≤ NormalA p q X Y ∨ n ≤ -(NormalA p q X Y) ∨
  n ≤ NormalB p q X Y ∨ n ≤ -(NormalB p q X Y)

theorem scaleBounds {a x : R} (ha : 0 ≤ a) (hx : -1 ≤ x) (hx' : x ≤ 1) :
    -a ≤ a*x ∧ a*x ≤ a := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hx ha
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hx' ha
  grind

theorem strictScale {a x : R} (ha : 0 < a) (hx : -1 < x) (hx' : x < 1) :
    -a < a*x ∧ a*x < a := by
  have h₁ := OrderedRing.mul_lt_mul_of_pos_left hx ha
  have h₂ := OrderedRing.mul_lt_mul_of_pos_left hx' ha
  grind

theorem carpet_box {p q h k u v : R} (hp : q ≤ p) (hq : 0 ≤ q)
    (hc : CarpetPoint p q h k u v) :
    h-p ≤ u ∧ u ≤ h+p ∧ k-p ≤ v ∧ v ≤ k+p := by
  obtain ⟨a,b,a₀,a₁,b₀,b₁,eqx,eqy⟩ := hc
  have hA : 0 ≤ p-q := by grind
  have hB : 0 ≤ p+q := by grind
  have := scaleBounds hA a₀ a₁
  have := scaleBounds hA b₀ b₁
  have := scaleBounds hB a₀ a₁
  have := scaleBounds hB b₀ b₁
  grind

theorem board_containment {p q h k u v : R} (hp : q ≤ p) (hq : 0 ≤ q)
    (hl : -8+p ≤ h) (hr : h ≤ 8-p) (kb : -8+p ≤ k) (kt : k ≤ 8-p)
    (hc : CarpetPoint p q h k u v) : -8 ≤ u ∧ u ≤ 8 ∧ -8 ≤ v ∧ v ≤ 8 := by
  have := carpet_box hp hq hc
  grind

/-- If a separator in the calculated octagon holds, the open interiors really
cannot meet. This is not a definition of non-overlap. -/
theorem separator_sound {p q h k x y : R} (hp : q ≤ p) (hq : 0 ≤ q) (hpos : 0 < p)
    (hs : Separator p q h k x y) : ¬ ∃ u v, CarpetInterior p q h k u v ∧ TileInterior x y u v := by
  intro ⟨u,v,⟨a,b,a₀,a₁,b₀,b₁,eqx,eqy⟩,hx₀,hx₁,hy₀,hy₁⟩
  have hA : 0 ≤ p-q := by grind
  have hB : 0 < p+q := by grind
  have npos : 0 < p*p+q*q := by
    have := OrderedRing.sq_pos (a := p) (by grind)
    have := OrderedRing.sq_nonneg (a := q)
    grind
  have aA := scaleBounds hA (le_of_lt a₀) (le_of_lt a₁)
  have bA := scaleBounds hA (le_of_lt b₀) (le_of_lt b₁)
  have aB := strictScale hB a₀ a₁
  have bB := strictScale hB b₀ b₁
  have xA := scaleBounds hA (le_of_lt hx₀) (le_of_lt hx₁)
  have yA := scaleBounds hA (le_of_lt hy₀) (le_of_lt hy₁)
  have xB := strictScale hB hx₀ hx₁
  have yB := strictScale hB hy₀ hy₁
  have aN := strictScale npos a₀ a₁
  have bN := strictScale npos b₀ b₁
  have px : 2*NormalA p q (u-h) (v-k) = 2*((p*p+q*q)*a) := by
    have e₁ := congrArg (fun z : R => (p-q)*z) eqx
    have e₂ := congrArg (fun z : R => (p+q)*z) eqy
    grind [NormalA]
  have py : 2*NormalB p q (u-h) (v-k) = 2*((p*p+q*q)*b) := by
    have e₁ := congrArg (fun z : R => (p+q)*z) eqx
    have e₂ := congrArg (fun z : R => (p-q)*z) eqy
    grind [NormalB]
  unfold Separator at hs
  rcases hs with ha|ha|ha|ha|ha|ha|ha|ha <;> grind [NormalA, NormalB]

/-- The key all-angle bound and rigidity: an opposed pair supplying a vector
in the closed radius-√58 disk forces (p,q) to equal that vector. -/
theorem decisive {p q a b : R} (large : 58 ≤ p*p+q*q)
    (opposed : p*p+q*q ≤ a*p+b*q) (short : a*a+b*b ≤ 58) :
    p*p+q*q = 58 ∧ p=a ∧ q=b := by
  have sx := OrderedRing.sq_nonneg (a := p-a)
  have sy := OrderedRing.sq_nonneg (a := q-b)
  have xp : p=a := by
    apply Classical.byContradiction
    intro h
    have := OrderedRing.sq_pos (a := p-a) (by grind)
    grind
  have yq : q=b := by
    apply Classical.byContradiction
    intro h
    have := OrderedRing.sq_pos (a := q-b) (by grind)
    grind
  grind

/-- In either carpet-normal direction, opposite signed contacts cancel the centre. -/
theorem opposeA {p q h k x₁ y₁ x₂ y₂ a b : R}
    (h₁ : p*p+q*q+2*p ≤ NormalA p q (x₁-h) (y₁-k))
    (h₂ : p*p+q*q+2*p ≤ -NormalA p q (x₂-h) (y₂-k))
    (ha : 2*a = (x₁-x₂)+(y₁-y₂)-4) (hb : 2*b = (y₁-y₂)-(x₁-x₂)) :
    p*p+q*q ≤ a*p+b*q := by
  have ea := congrArg (fun z : R => z*p) ha
  have eb := congrArg (fun z : R => z*q) hb
  grind [NormalA]

theorem opposeB {p q h k x₁ y₁ x₂ y₂ a b : R}
    (h₁ : p*p+q*q+2*p ≤ NormalB p q (x₁-h) (y₁-k))
    (h₂ : p*p+q*q+2*p ≤ -NormalB p q (x₂-h) (y₂-k))
    (ha : 2*a = (x₁-x₂)-(y₁-y₂)-4) (hb : 2*b = (x₁-x₂)+(y₁-y₂)) :
    p*p+q*q ≤ a*p+b*q := by
  have ea := congrArg (fun z : R => z*p) ha
  have eb := congrArg (fun z : R => z*q) hb
  grind [NormalB]

#print axioms board_containment
#print axioms separator_sound
#print axioms decisive
#print axioms opposeA
#print axioms opposeB
end Crescents
