import Symmetries
import AllAngles
namespace Crescents
open Std Lean.Grind
set_option linter.unusedSectionVars false
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Selecting the other diagonal does not rotate the physical carpet. -/
theorem rotate_diagonal {Q : Layout} {p q h k:R} (fit:CarpetFits Q p q h k) :
    CarpetFits Q (-q) p h k := by
  constructor
  · intro u v ⟨a,b,aa,ab,ba,bb,e1,e2⟩
    exact fit.1 u v ⟨b,-a,by grind⟩
  · intro i hi ⟨u,v,⟨a,b,aa,ab,ba,bb,e1,e2⟩,tile⟩
    exact fit.2 i hi ⟨u,v,⟨b,-a,by grind⟩,tile⟩

/-- Genuine orientation/centre normalization: choosing a diagonal, reflecting
the marked board at most once, and rotating it at most three quarter turns suffices.
The unrestricted physical position is not assumed in the pre-normalized sector. -/
theorem normalize_geometry {Q:Layout} {p q h k:R} (legal:∀i∈Q,i<64) (fit:CarpetFits Q p q h k) :
    ∃ P ∈ rotations Q ++ rotations (Q.map mir), ∃ a b H K:R,
      0≤b ∧ b≤a ∧ 0≤H ∧ 0≤K ∧ a*a+b*b=p*p+q*q ∧ CarpetFits P a b H K := by
  have gR {T:Layout} (g:∀i∈T,i<64) : ∀i∈T.map rot,i<64 := by
    intro j hj; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact (index_symmetries ⟨i,g i hi⟩).1
  have gM : ∀i∈Q.map mir,i<64 := by
    intro j hj; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact (index_symmetries ⟨i,legal i hi⟩).2.1
  have quad {T:Layout} {a b x y:R} (g:∀i∈T,i<64) (f:CarpetFits T a b x y) :
      ∃ P ∈ rotations T, ∃ H K:R, 0≤H ∧ 0≤K ∧ CarpetFits P a b H K := by
    have d : (0≤x ∧ 0≤y) ∨ (0≤-y ∧ 0≤x) ∨ (0≤-x ∧ 0≤-y) ∨ (0≤-(-y) ∧ 0≤-x) := by grind
    have f1 := rotate_fit g f
    have f2 := rotate_fit (gR g) f1
    have f3 := rotate_fit (gR (gR g)) f2
    rcases d with w|w|w|w
    · exact ⟨_,by simp [rotations],x,y,w.1,w.2,f⟩
    · exact ⟨_,by simp [rotations],-y,x,w.1,w.2,f1⟩
    · exact ⟨_,by simp [rotations],-x,-y,w.1,w.2,f2⟩
    · exact ⟨_,by simp [rotations],-(-y),-x,w.1,w.2,f3⟩
  have toSector {a b:R} (w:-a≤b ∧ b≤a) (al:a*a+b*b=p*p+q*q) (u:CarpetFits Q a b h k) :
      ∃ P ∈ rotations Q ++ rotations (Q.map mir), ∃ a b H K:R,
        0≤b ∧ b≤a ∧ 0≤H ∧ 0≤K ∧ a*a+b*b=p*p+q*q ∧ CarpetFits P a b H K := by
    by_cases B:0≤b
    · obtain ⟨P,hP,H,K,v,t,s⟩ := quad legal u
      exact ⟨P,List.mem_append_left _ hP,a,b,H,K,B,w.2,v,t,al,s⟩
    · obtain ⟨P,hP,H,K,v,t,s⟩ := quad gM (mirror_fit legal u)
      exact ⟨P,List.mem_append.mpr (Or.inr hP),a,-b,H,K,by grind,by grind,v,t,by grind,s⟩
  have d : (-p≤q ∧ q≤p) ∨ (-(-q)≤p ∧ p≤-q) ∨ (-(-p)≤-q ∧ -q≤-p) ∨ (-(-(-q))≤-p ∧ -p≤-(-q)) := by grind
  rcases d with v|v|v|v
  · exact toSector v rfl fit
  · exact toSector v (by grind) (rotate_diagonal fit)
  · exact toSector v (by grind) (rotate_diagonal (rotate_diagonal fit))
  · exact toSector v (by grind) (rotate_diagonal (rotate_diagonal (rotate_diagonal fit)))

theorem board_bounds_of_fit {Q:Layout} {p q h k:R} (f:CarpetFits Q p q h k) :
    (-8+p≤h ∧ h≤8-p) ∧ (-8+p≤k ∧ k≤8-p) := by
  have a := f.1 (h+p) (k+q) ⟨1,1,by grind⟩
  have b := f.1 (h-p) (k-q) ⟨-1,-1,by grind⟩
  have c := f.1 (h-q) (k+p) ⟨1,-1,by grind⟩
  have d := f.1 (h+q) (k-p) ⟨-1,1,by grind⟩
  grind

theorem all_angles_to_root {Q:Layout} {p q h k:R} (legal:∀i∈Q,i<64) (fit:CarpetFits Q p q h k)
    (large:58≤p*p+q*q) :
    ∃ P ∈ rotations Q ++ rotations (Q.map mir), ∃ a b H K:R,
      (5≤a ∧ a≤8) ∧ (0≤b ∧ b≤8) ∧ b≤a ∧ (0≤H ∧ H≤3) ∧ (0≤K ∧ K≤3) ∧
      H≤8-a ∧ K≤8-a ∧ a*a+b*b=p*p+q*q ∧ CarpetFits P a b H K := by
  classical
  obtain ⟨P,hP,a,b,H,K,v,t,s,u,ar,f⟩ := normalize_geometry legal fit
  have box := board_bounds_of_fit f
  have rr := Boxes.root_range ⟨v,t⟩ (by rw [ar];exact large) ⟨s,box.1.2⟩ ⟨u,box.2.2⟩
  exact ⟨P,hP,a,b,H,K,rr.1,rr.2.1,t,rr.2.2.1,rr.2.2.2,box.1.2,box.2.2,ar,f⟩

/-- In original unit-tile coordinates the squared side length is the area
of this square: adjacent perpendicular sides are the quarter-rotated versions
of ((p+q)/2,(q-p)/2). -/
theorem area_from_sides (p q:R) :
  (((p+q)/2)*((p+q)/2)+((q-p)/2)*((q-p)/2)=(p*p+q*q)/2) ∧
  (((p+q)/2)*((p-q)/2)+((q-p)/2)*((p+q)/2)=0) := by grind
#print axioms area_from_sides
#print axioms all_angles_to_root
#print axioms normalize_geometry
end Crescents
