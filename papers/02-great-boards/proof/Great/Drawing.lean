import Great.Model
namespace Great

/- Read the four printed diameters as ordered lists. Along a fixed ray, k=0
is the nearest hole, and increasing k adds two rings (doubling radius).
The opposite ray is turned two quarter-turns. The slot successor below
is the immediate next hole along the full drawn diameter, not on a grid. -/
inductive Slot | neg (k : Nat) | center | pos (k : Nat) deriving Repr
def Slot.next : Slot → Slot
  | .neg 0 => .center
  | .neg (k+1) => .neg k
  | .center => .pos 0
  | .pos k => .pos (k+1)
def rayHole (p : Bool) (j k : Nat) : Nat := v (pIndex p + 2*k) (j+3*k)
def lineAt (p : Bool) (j : Nat) : Slot → Nat
  | .center => 0
  | .pos k => rayHole p j k
  | .neg k => rayHole p (j+2) k
def threeOnLine (p : Bool) (j : Nat) (z : Slot) : Triple :=
  ⟨lineAt p j z, lineAt p j z.next, lineAt p j z.next.next⟩
def sideOfSquare (r j : Nat) : Triple := ⟨v (r+1) j,v r (j+1),v (r+1) (j+1)⟩
def DrawnForward (m : Triple) : Prop :=
  (∃ r j, m = sideOfSquare r j) ∨ ∃ p j z, m = threeOnLine p j z
def Drawn (m : Triple) : Prop := DrawnForward m ∨ DrawnForward m.rev

@[simp] theorem rev_rev (m : Triple) : m.rev.rev=m := by cases m; rfl
theorem drawn_rev {m : Triple} (g : Drawn m) : Drawn m.rev := by
  rcases g with hf|hb
  · exact Or.inr (by simpa using hf)
  · exact Or.inl hb
theorem geom_rev {m : Triple} (g : Geom m) : Geom m.rev := by
  rcases g with ⟨p,H|H⟩ <;> subst m
  · exact ⟨p,Or.inr rfl⟩
  · exact ⟨p,Or.inl (rev_rev _)⟩

/-- Positive-ray triples really do advance to the immediate next two slots. -/
theorem line_pos (p : Bool) (j k : Nat) :
    threeOnLine p j (.pos k) = (Pattern.radial (pIndex p+2*k) (j+3*k)).pts := by
  simp only [threeOnLine,lineAt,Slot.next,rayHole,Pattern.pts,Triple.mk.injEq,v]
  simp
  constructor <;> omega

theorem line_neg_long (p : Bool) (j k : Nat) :
    threeOnLine p j (.neg (k+2)) = (threeOnLine p (j+2) (.pos k)).rev := by
  rfl

theorem drawn_pattern (p : Pattern) : Drawn p.pts := by
  apply Or.inl
  cases p with
  | side r j => exact Or.inl ⟨r,j,rfl⟩
  | radial r j =>
    let p' := decide (r%2=1)
    let k := r/2
    have h : pIndex p' + 2*k = r := by
      by_cases H:r%2=1
      · simp [p',k,pIndex,H]; omega
      · simp [p',k,pIndex,H]; omega
    refine Or.inr ⟨p',j+k,.pos k,?_⟩
    rw [line_pos,h]; simp only [Pattern.pts,Triple.mk.injEq,v]; simp <;> omega
  | across p j =>
    refine Or.inr ⟨p,j+2,.neg 0,?_⟩
    simp only [threeOnLine,lineAt,Slot.next,rayHole,Pattern.pts,Triple.mk.injEq,v]; simp <;> omega
  | central p j =>
    refine Or.inr ⟨p,j,.center,?_⟩
    simp only [threeOnLine,lineAt,Slot.next,rayHole,Pattern.pts,Triple.mk.injEq,v]; simp <;> omega

theorem geom_line (p : Bool) (j : Nat) (s : Slot) : Geom (threeOnLine p j s) := by
  cases s with
  | pos k => exact ⟨_,Or.inl (line_pos ..)⟩
  | center =>
    refine ⟨.central p j, Or.inl ?_⟩
    simp [threeOnLine,lineAt,Slot.next,rayHole,Pattern.pts]
  | neg k =>
    cases k with
    | zero =>
      refine ⟨.across p (j+2),Or.inl ?_⟩
      simp only [threeOnLine,lineAt,Slot.next,rayHole,Pattern.pts,Triple.mk.injEq,v]; simp <;> omega
    | succ k =>
      cases k with
      | zero =>
        refine ⟨.central p (j+2),Or.inr ?_⟩
        simp [threeOnLine,lineAt,Slot.next,rayHole,Pattern.pts,Triple.rev]
      | succ k =>
        rw [line_neg_long]
        exact geom_rev ⟨_,Or.inl (line_pos ..)⟩

/-- Exactly the same triples arise by scanning the sides and the four drawn
diameters in order. On a finite board occupancy additionally checks all
three holes are present. -/
theorem geom_iff_drawn (m : Triple) : Geom m ↔ Drawn m := by
  constructor
  · rintro ⟨p,H|H⟩ <;> subst m
    · exact drawn_pattern p
    · exact drawn_rev (drawn_pattern p)
  · have ofForward {t : Triple} (h : DrawnForward t) : Geom t := by
      rcases h with ⟨r,j,rfl⟩|⟨p,j,z,rfl⟩
      · exact ⟨.side r j,Or.inl rfl⟩
      · exact geom_line .. 
    intro E; rcases E with h|h
    · exact ofForward h
    · simpa using geom_rev (ofForward h)

/-- Every allowed jump visits three *different* holes. -/
theorem geom_distinct {m : Triple} (g : Geom m) : m.a≠m.b ∧ m.b≠m.c ∧ m.a≠m.c := by
  rcases g with ⟨p,H|H⟩ <;> subst m <;> cases p <;>
    simp only [Pattern.pts,Triple.rev,v] <;> omega

inductive DrawnPlay (A : State) : State → State → Prop where
  | nil (s) : DrawnPlay A s s
  | cons {m s t} : Drawn m → Enabled A s m → DrawnPlay A (toggled m s) t → DrawnPlay A s t
theorem Play.on_drawing {A s t : State} (h : Play A s t) : DrawnPlay A s t := by
  induction h with
  | nil => exact .nil _
  | cons hg he _ hi => exact .cons ((geom_iff_drawn _).mp hg) he hi
end Great
