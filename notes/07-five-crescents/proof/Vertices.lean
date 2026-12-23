import Geometry
namespace Crescents
open Std Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Halfplane a*x+b*y ≤ c. -/
structure Halfplane (R : Type) where
  a : R
  b : R
  c : R

def Halfplane.atPt (l : Halfplane R) (x y : R) := l.a*x + l.b*y
def Feasible (ls : List (Halfplane R)) (x y : R) := ∀ l ∈ ls, l.atPt x y ≤ l.c

private theorem leastSome {T : Type} (xs : List T) (P : T → Prop) (f : T → R)
    (H : ∃ x ∈ xs, P x) :
    ∃ x ∈ xs, P x ∧ ∀ y ∈ xs, P y → f x ≤ f y := by
  induction xs with
  | nil => simp at H
  | cons x xs ih =>
    by_cases ht : ∃ y ∈ xs, P y
    · obtain ⟨z,hz,zp,zm⟩ := ih ht
      by_cases hx : P x ∧ f x ≤ f z
      · exact ⟨x,by simp,hx.1,by intro y hy py; rcases List.mem_cons.mp hy with rfl|h'; exact Std.le_refl _; exact Std.le_trans hx.2 (zm y h' py)⟩
      · refine ⟨z,by simp [hz],zp,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl|h'
        · grind
        · exact zm y h' py
    · obtain ⟨y,hy,py⟩ := H
      have yx : y=x := by grind
      refine ⟨x,by simp,yx ▸ py,?_⟩
      intro z hz pz
      have zz : z=x := by grind
      rw [zz]
      exact Std.le_refl _

/-- Slide along any ray blocked by at least one plane until an actual first contact,
even if the initial point is on another boundary or the feasible set is a segment. -/
theorem slide {ls : List (Halfplane R)} {x y u v : R} (H : Feasible ls x y)
    (B : ∃ l ∈ ls, 0 < l.atPt u v) :
    ∃ t : R, 0 ≤ t ∧ Feasible ls (x+t*u) (y+t*v) ∧
      ∃ l ∈ ls, 0 < l.atPt u v ∧ l.atPt (x+t*u) (y+t*v)=l.c := by
  let f := fun l : Halfplane R => (l.c-l.atPt x y) / l.atPt u v
  obtain ⟨L,hL,dL,least⟩ := leastSome ls (fun l => 0<l.atPt u v) f B
  let t := f L
  have linear (l : Halfplane R) : l.atPt (x+t*u) (y+t*v) = l.atPt x y + t*l.atPt u v := by grind [Halfplane.atPt]
  have time_id (l : Halfplane R) (d : 0 < l.atPt u v) : f l * l.atPt u v = l.c - l.atPt x y := by
    have he := Field.inv_mul_cancel (a := l.atPt u v) (Preorder.ne_of_gt d)
    dsimp [f]; rw [Field.div_eq_mul_inv,Semiring.mul_assoc,he,Semiring.mul_one]
  have hit : t * L.atPt u v = L.c - L.atPt x y := time_id L dL
  have ht : 0 ≤ t := by
    have h0 := H L hL
    apply Classical.byContradiction
    intro hn
    have hn' : t < 0 := by grind
    have := OrderedRing.mul_neg_of_neg_of_pos hn' dL
    grind
  refine ⟨t,ht,?_,L,hL,dL,?_⟩
  · intro l hl
    have h0 := H l hl
    rw [linear]
    by_cases d : 0 < l.atPt u v
    · have hu : t ≤ f l := least l hl d
      have := OrderedRing.mul_le_mul_of_nonneg_right hu (Std.le_of_lt d)
      have := time_id l d
      grind
    · have hd : l.atPt u v ≤ 0 := by grind
      have := OrderedRing.mul_le_mul_of_nonneg_left hd ht
      grind
  · rw [linear]; grind

/-- Every nonempty intersection of finitely many closed halfplanes, including
the upper x- and y-boundaries of a box, contains a point at two nonparallel
active boundaries. This suffices for a bounded centre square; lower boundaries
need not be named to prove this direction. -/
theorem vertex_principle {ls : List (Halfplane R)} {x y xmax ymax : R}
    (hX : (⟨1,0,xmax⟩ : Halfplane R) ∈ ls) (hY : (⟨0,1,ymax⟩ : Halfplane R) ∈ ls)
    (H : Feasible ls x y) :
    ∃ X Y : R, Feasible ls X Y ∧ ∃ l ∈ ls, ∃ m ∈ ls,
       l.a*m.b-l.b*m.a ≠ 0 ∧ l.atPt X Y=l.c ∧ m.atPt X Y=m.c := by
  have hx : ∃ l ∈ ls, 0 < l.atPt (1:R) 0 := ⟨_,hX,by grind [Halfplane.atPt]⟩
  obtain ⟨t,_,h1,l,hl,dl,eq1⟩ := slide H hx
  have hlp : 0 < l.a := by grind [Halfplane.atPt]
  have hy : ∃ m ∈ ls, 0 < m.atPt (-l.b) l.a := ⟨_,hY,by grind [Halfplane.atPt]⟩
  obtain ⟨s,_,h2,m,hm,dm,eq2⟩ := slide h1 hy
  refine ⟨_,_,h2,l,hl,m,hm,?_,?_,eq2⟩ <;> grind [Halfplane.atPt]

#print axioms vertex_principle
end Crescents
