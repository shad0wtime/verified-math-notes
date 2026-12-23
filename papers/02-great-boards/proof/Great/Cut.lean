import Great.Frame
namespace Great
@[simp] theorem on_v {k r j : Nat} : onRing k (v r j) ↔ r=k := by
  have H := Nat.mod_lt j (by decide : 0<4)
  unfold onRing v; omega
@[simp] theorem center_not_on (r : Nat) : ¬onRing r 0 := by unfold onRing; omega

/-- Removing two pegs cannot remove two members of the same *ring*. -/
theorem Geom.not_both {m : Triple} (g : Geom m) (r : Nat) :
    ¬ (onRing r m.a ∧ onRing r m.b) := by
  rcases g with ⟨p,H|H⟩ <;> subst m <;> cases p <;>
    simp [Triple.rev,Pattern.pts] <;> omega

def HasPeg (r : Nat) (s : State) := ∃ x, onRing r x ∧ s x = true
def Two (r : Nat) (s : State) := ∃ x y, onRing r x ∧ onRing r y ∧ s x=true ∧ s y=true ∧ x≠y
def UniqueAt (r x : Nat) (s : State) :=
  onRing r x ∧ s x=true ∧ ∀ i, onRing r i → s i=true → i=x

theorem unique_of_has {r s} (hn : HasPeg r s) (h2 : ¬Two r s) :
    ∃ x, UniqueAt r x s := by
  obtain ⟨x,rx,sx⟩ := hn
  refine ⟨x,rx,sx,?_⟩
  intro i ri si
  exact Classical.byContradiction (fun h => h2 ⟨i,x,ri,rx,si,sx,h⟩)

theorem has_after {r A s m} (h : Two r s) (e : Enabled A s m) (g : Geom m) :
    HasPeg r (toggled m s) := by
  obtain ⟨x,y,rx,ry,sx,sy,diff⟩ := h
  have obs := g.not_both r
  rcases e with ⟨_,_,_,_,_,sc⟩
  have H : (m.a≠x ∧ m.b≠x ∧ m.c≠x) ∨ (m.a≠y ∧ m.b≠y ∧ m.c≠y) := by grind
  rcases H with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · exact ⟨x,rx,by simp [toggled,h1,h2,h3,sx]⟩
  · exact ⟨y,ry,by simp [toggled,h1,h2,h3,sy]⟩

theorem Play.cut {A s t : State} (p : Play A s t) (r : Nat)
    (h : HasPeg r s) (last : ¬Two r t) :
    ∃ u x, Play A s u ∧ UniqueAt r x u ∧ Play A u t := by
  induction p with
  | nil =>
    obtain ⟨x,hx⟩ := unique_of_has h last; exact ⟨_,x,.nil _,hx,.nil _⟩
  | @cons m s t g e tail ih =>
    by_cases h2 : Two r s
    · obtain ⟨u,x,first,ux,rest⟩ := ih (has_after h2 e g) last
      exact ⟨u,x,.cons g e first,ux,rest⟩
    · obtain ⟨x,hx⟩ := unique_of_has h h2
      exact ⟨_,x,.nil _,hx,.cons g e tail⟩

theorem vacancy_has {A : State} {r : Nat} (h : ∀ i, onRing r i → A i=true) (s : Nat) :
    HasPeg r (vacancy A s) := by
  have h0 : onRing r (v r 0) := on_v.mpr rfl
  have h1 : onRing r (v r 1) := on_v.mpr rfl
  by_cases H:s=v r 0
  · have d : s≠v r 1 := by rw [H]; simp [v]
    exact ⟨_,h1,by simp [vacancy,peg,h _ h1,d]⟩
  · exact ⟨_,h0,by simp [vacancy,peg,h _ h0,H]⟩
theorem not_two_peg (r t : Nat) : ¬Two r (peg t) := by
  rintro ⟨x,y,_,_,hx,hy,h⟩
  simp [peg] at hx hy; omega
end Great
