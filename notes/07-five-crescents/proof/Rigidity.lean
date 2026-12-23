import Geometry
namespace Crescents
open Std Lean.Grind
theorem nat58 {a b : Nat} (sq : a*a+b*b=58) (ord : b≤a) : a=7 ∧ b=3 := by
  have a8 : a<8 := by
    by_cases h:8≤a
    · have := Nat.mul_le_mul h h; omega
    · omega
  have b8 : b<8 := by omega
  have t : ∀ i j : Fin 8, i.val*i.val+j.val*j.val=58 → j.val≤i.val → i.val=7 ∧ j.val=3 := by decide +kernel
  exact t ⟨a,a8⟩ ⟨b,b8⟩ sq ord

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast
/-- Integer certificate semantics. A selected opposed pair with clipped norm
at most 58 forces the single admitted orientation and exact area, not merely an upper bound. -/
theorem forced_orientation {p q a b : R} {A B:Nat} (pn:0≤p) (qn:0≤q) (ord:q≤p)
    (large:58≤p*p+q*q) (opposed:p*p+q*q≤a*p+b*q)
    (clipa:a≤(A:R)) (clipb:b≤(B:R)) (small:A*A+B*B≤58) :
    p=7 ∧ q=3 ∧ (p*p+q*q)/2=29 := by
  have ca := OrderedRing.mul_le_mul_of_nonneg_right clipa pn
  have cb := OrderedRing.mul_le_mul_of_nonneg_right clipb qn
  have sb := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ small
  have castN : ((A*A+B*B:Nat):R)=(A:R)*A+B*B := by rw [Semiring.natCast_add,Semiring.natCast_mul,Semiring.natCast_mul]
  have n58 : ((58:Nat):R)=58 := by grind
  rw [castN,n58] at sb
  have de := decisive large (a:=(A:R)) (b:=(B:R)) (by grind) sb
  have ge : (58:R) ≤ ((A*A+B*B:Nat):R) := by rw [castN]; grind
  have ni := OrderedRing.le_of_natCast_le_natCast (R:=R) 58 (A*A+B*B) (by simpa [n58] using ge)
  have no := OrderedRing.le_of_natCast_le_natCast (R:=R) B A (by grind)
  have ne : A*A+B*B=58 := by omega
  obtain ⟨rfl,rfl⟩ := nat58 ne no
  grind
#print axioms nat58
#print axioms forced_orientation
end Crescents
