import Geometry
set_option linter.unusedSectionVars false
namespace Crescents.Boxes
open Std Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

structure I (R : Type) where
  lo : R
  hi : R
def In (a : I R) (x : R) := a.lo ≤ x ∧ x ≤ a.hi
def negI (a : I R) : I R := ⟨-a.hi,-a.lo⟩
def sumI (a b : I R) : I R := ⟨a.lo+b.lo,a.hi+b.hi⟩
def subI (a b : I R) := sumI a (negI b)
def pt (x : R) : I R := ⟨x,x⟩
def mx (a b : R) := if a≤b then b else a
/-- Product interval for a nonnegative first factor. -/
def product (a x : I R) : I R :=
  ⟨if 0≤x.lo then a.lo*x.lo else a.hi*x.lo,
   if 0≤x.hi then a.hi*x.hi else a.lo*x.hi⟩
theorem in_neg {a:I R} {x:R} (h:In a x) : In (negI a) (-x) := by grind [In,negI]
theorem in_sum {a b:I R} {x y:R} (h:In a x) (k:In b y) : In (sumI a b) (x+y) := by grind [In,sumI]
theorem in_sub {a b:I R} {x y:R} (h:In a x) (k:In b y) : In (subI a b) (x-y) := by grind [In,subI,sumI,negI]
theorem in_pt (x:R) : In (pt x) x := by grind [In,pt]
theorem in_prod {a b:I R} {x y:R} (h:In a x) (k:In b y) (nx:0≤x) :
    In (product a b) (x*y) := by
  have L := OrderedRing.mul_le_mul_of_nonneg_left k.1 nx
  have U := OrderedRing.mul_le_mul_of_nonneg_left k.2 nx
  constructor
  · by_cases s : 0≤b.lo
    · have t := OrderedRing.mul_le_mul_of_nonneg_right h.1 s
      grind [product]
    · have sn : b.lo≤0 := by grind
      have t := OrderedRing.mul_le_mul_of_nonpos_right h.2 sn
      grind [product]
  · by_cases s : 0≤b.hi
    · have t := OrderedRing.mul_le_mul_of_nonneg_right h.2 s
      grind [product]
    · have sn : b.hi≤0 := by grind
      have t := OrderedRing.mul_le_mul_of_nonpos_right h.1 sn
      grind [product]
theorem mono_square {a b:R} (h:0≤a) (hle:a≤b) : a*a≤b*b := by
  have hb : 0≤b := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hle h
  have := OrderedRing.mul_le_mul_of_nonneg_right hle hb
  grind

inductive Side where | xp | xm | yp | ym | gp | gm | jp | jm
def sel (z : Side) (x y g j : R) := match z with
  | .xp => x | .xm => -x | .yp => y | .ym => -y
  | .gp => g | .gm => -g | .jp => j | .jm => -j
def selI (z : Side) (x y g j : I R) := match z with
  | .xp => x | .xm => negI x | .yp => y | .ym => negI y
  | .gp => g | .gm => negI g | .jp => j | .jm => negI j
def threshold (z : Side) (axis oblique : R) := match z with
  | .xp | .xm | .yp | .ym => axis | _ => oblique

def optBox (P Q H K : I R) (x y : R) (z : Side) : Prop :=
  let A : I R := ⟨mx 0 (P.lo-Q.hi),P.hi-Q.lo⟩
  let B := sumI P Q
  let X := subI (pt x) H; let Y := subI (pt y) K
  let G := sumI (product A X) (product B Y)
  let J := subI (product B X) (product A Y)
  threshold z (P.lo+1) (mx 58 (P.lo*P.lo+Q.lo*Q.lo)+2*P.lo) ≤ (selI z X Y G J).hi

/-- No feasible signed option for a real parameter can be discarded by the
closed-box upper/lower interval arithmetic used in the independent all-angle
certificate. A carpet of area ≥ 29 satisfies the 'large' premise. -/
theorem option_sound {P Q H K:I R} {p q h k x y:R} (z:Side)
    (p0:0≤P.lo) (q0:0≤Q.lo) (oq:q≤p)
    (hp:In P p) (hq:In Q q) (hh:In H h) (hk:In K k)
    (large:58≤p*p+q*q)
    (sep: threshold z (p+1) (p*p+q*q+2*p) ≤
      sel z (x-h) (y-k) (NormalA p q (x-h) (y-k)) (NormalB p q (x-h) (y-k))) :
    optBox P Q H K x y z := by
  let A : I R := ⟨mx 0 (P.lo-Q.hi),P.hi-Q.lo⟩
  let B := sumI P Q
  let X := subI (pt x) H; let Y := subI (pt y) K
  have ia : In A (p-q) := by dsimp only [A]; grind [In,mx]
  have ib : In B (p+q) := in_sum hp hq
  have ix : In X (x-h) := in_sub (in_pt x) hh
  have iy : In Y (y-k) := in_sub (in_pt y) hk
  have a0 : 0≤p-q := by grind
  have b0 : 0≤p+q := by grind [In]
  have G := in_sum (in_prod ia ix a0) (in_prod ib iy b0)
  have J := in_sub (in_prod ib ix b0) (in_prod ia iy a0)
  have pp := mono_square p0 hp.1; have qq := mono_square q0 hq.1
  have lT : mx 58 (P.lo*P.lo+Q.lo*Q.lo)+2*P.lo ≤ p*p+q*q+2*p := by grind [mx,In]
  change _ ≤ _ at sep
  dsimp only [optBox]
  change threshold z _ _ ≤ (selI z X Y (sumI (product A X) (product B Y)) (subI (product B X) (product A Y))).hi
  cases z <;> grind [threshold,sel,selI,In,negI,NormalA,NormalB]

/-- The fixed rational search root [5,8]×[0,8]×[0,3]² is a genuine enclosure
for first-quadrant normalised configurations of area at least 29. -/
theorem root_range {p q h k : R} (oq:0≤q ∧ q≤p) (large:58≤p*p+q*q)
    (hb:0≤h ∧ h≤8-p) (kb:0≤k ∧ k≤8-p) :
    (5≤p ∧ p≤8) ∧ (0≤q ∧ q≤8) ∧ (0≤h ∧ h≤3) ∧ (0≤k ∧ k≤3) := by
  have ps : 5≤p := by
    apply Classical.byContradiction; intro hp
    have pl : p≤5 := by grind
    have ql : q≤5 := by grind
    have p0 : 0≤p := by grind
    have := mono_square p0 pl
    have := mono_square oq.1 ql
    grind
  grind
#print axioms option_sound
#print axioms root_range
end Crescents.Boxes
