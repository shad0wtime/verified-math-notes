import Great.Model
namespace Great
def Below (A B : State) : Prop := ∀ i, A i = true → B i = true
def Disj (A B : State) : Prop := ∀ i, A i = true → B i = false
def add (s t : State) : State := fun i => s i || t i
def dual (A s : State) : State := fun i => A i && !(s i)
def onRing (r i : Nat) : Prop := 4*r+1 ≤ i ∧ i < 4*r+5
instance (r i : Nat) : Decidable (onRing r i) := inferInstanceAs (Decidable (_ ∧ _))

theorem add_comm (s t : State) : add s t = add t s := by funext i; simp [add,Bool.or_comm]
theorem add_assoc (s t u : State) : add (add s t) u = add s (add t u) := by
  funext i; simp [add,Bool.or_assoc]
theorem Play.mono {A B s t : State} (p : Play A s t) (inc : Below A B) : Play B s t := by
  induction p with
  | nil => exact .nil _
  | cons g e _ ih =>
    rcases e with ⟨a,b,c,d,f,h⟩
    exact .cons g ⟨inc _ a,inc _ b,inc _ c,d,f,h⟩ ih

/-- Replay in the presence of fixed pegs outside the legal region. -/
theorem Play.frame {A s t : State} (p : Play A s t) (q : State) (h : Disj A q) :
    Play A (add s q) (add t q) := by
  induction p with
  | nil => exact .nil _
  | @cons m s t g e rest ih =>
    rcases e with ⟨a,b,c,d,f,l⟩
    have ha := h _ a; have hb := h _ b; have hc := h _ c
    apply Play.cons g (m:=m) ⟨a,b,c,by simp [add,d],by simp [add,f],by simp [add,l,hc]⟩
    have he : toggled m (add s q) = add (toggled m s) q := by
      funext i
      by_cases h1:m.a=i
      · subst i; simp [add,toggled,ha]
      by_cases h2:m.b=i
      · subst i; simp [add,toggled,hb]
      by_cases h3:m.c=i
      · subst i; simp [add,toggled,hc]
      · simp [add,toggled,h1,h2,h3]
    rw [he]; exact ih

theorem Play.unchanged {A s t : State} (p : Play A s t) {i} (h : A i=false) : t i=s i := by
  induction p with
  | nil => rfl
  | @cons m s t _ e _ ih =>
    rw [ih]; rcases e with ⟨a,b,c,_⟩
    have h1:m.a≠i := by intro E; subst i; simp_all
    have h2:m.b≠i := by intro E; subst i; simp_all
    have h3:m.c≠i := by intro E; subst i; simp_all
    simp [toggled,h1,h2,h3]

theorem toggled_at_a (m : Triple) (s : State) : toggled m s m.a = !(s m.a) := by simp [toggled]
theorem toggled_at_b (m : Triple) (s : State) : toggled m s m.b = !(s m.b) := by simp [toggled]
theorem toggled_at_c (m : Triple) (s : State) : toggled m s m.c = !(s m.c) := by simp [toggled]

theorem Play.dualize {A s t : State} (p : Play A s t) : Play A (dual A t) (dual A s) := by
  induction p with
  | nil => exact .nil _
  | @cons m s t g e _ ih =>
    rcases e with ⟨a,b,c,d,f,l⟩
    apply ih.append
    have ee : Enabled A (dual A (toggled m s)) m :=
      ⟨a,b,c,by simp [dual,toggled_at_a,a,d],by simp [dual,toggled_at_b,b,f],
       by simp [dual,toggled_at_c,c,l]⟩
    apply Play.cons g ee
    have he : toggled m (dual A (toggled m s)) = dual A s := by
      funext i
      by_cases h1:m.a=i
      · subst i; simp [dual,toggled,a]
      by_cases h2:m.b=i
      · subst i; simp [dual,toggled,b]
      by_cases h3:m.c=i
      · subst i; simp [dual,toggled,c]
      · simp [dual,toggled,h1,h2,h3]
    rw [he]; exact .nil _

theorem dual_peg (A : State) (t : Nat) : dual A (peg t) = vacancy A t := rfl
theorem dual_vacancy {A : State} {s : Nat} (h : A s=true) : dual A (vacancy A s)=peg s := by
  funext i; by_cases e:s=i
  · subst i; simp [dual,vacancy,peg,h]
  · cases H:A i <;> simp [dual,vacancy,peg,H,e]

def shift (k : Nat) (S : State) : State := fun i => if 4*k ≤ i then S (i-4*k) else false
def Triple.transl (k : Nat) (m : Triple) : Triple := ⟨4*k+m.a,4*k+m.b,4*k+m.c⟩
@[simp] theorem shift_value (k i : Nat) (s : State) : shift k s (4*k+i)=s i := by
  simp [shift]
@[simp] theorem shift_v (k r j : Nat) : 4*k+v r j = v (k+r) j := by unfold v; omega
theorem geom_translate {k : Nat} {m : Triple} (g : Geom m) (h1 : m.a≠0) (h2 : m.b≠0) (h3 : m.c≠0) :
    Geom (m.transl k) := by
  rcases g with ⟨p, H|H⟩ <;> subst m <;> cases p with
  | side r j => exact ⟨.side (k+r) j,by simp [Triple.transl,Triple.rev,Pattern.pts, Nat.add_assoc, ←shift_v]⟩
  | radial r j => exact ⟨.radial (k+r) j,by simp [Triple.transl,Triple.rev,Pattern.pts, Nat.add_assoc, ←shift_v]⟩
  | across p j => simp [Pattern.pts,Triple.rev] at h2
  | central p j => simp_all [Pattern.pts,Triple.rev]

theorem Play.shift_out {k : Nat} {A s t : State} (p : Play A s t) (h0 : A 0=false) :
    Play (shift k A) (shift k s) (shift k t) := by
  induction p with
  | nil => exact .nil _
  | @cons m s t g e _ ih =>
    rcases e with ⟨a,b,c,d,f,l⟩
    have h1 : m.a≠0 := by intro e; rw [e,h0] at a; contradiction
    have h2 : m.b≠0 := by intro e; rw [e,h0] at b; contradiction
    have h3 : m.c≠0 := by intro e; rw [e,h0] at c; contradiction
    apply Play.cons (geom_translate (k:=k) g h1 h2 h3)
    · simp [Enabled,Triple.transl,a,b,c,d,f,l]
    · have E : toggled (m.transl k) (shift k s) = shift k (toggled m s) := by
        funext i
        by_cases H : 4*k ≤ i
        · have i1 : 4*k+m.a=i ↔ m.a=i-4*k := by omega
          have i2 : 4*k+m.b=i ↔ m.b=i-4*k := by omega
          have i3 : 4*k+m.c=i ↔ m.c=i-4*k := by omega
          simp [toggled,shift,Triple.transl,H,i1,i2,i3]
        · have i1 : 4*k+m.a≠i := by omega
          have i2 : 4*k+m.b≠i := by omega
          have i3 : 4*k+m.c≠i := by omega
          simp [toggled,shift,Triple.transl,H,i1,i2,i3]
      rw [E]; exact ih

theorem shift_shell (k a n : Nat) : shift k (shell a n) = shell (k+a) n := by
  funext i; by_cases H : 4*k≤i
  · have E : (4*a+1 ≤ i-4*k ∧ i-4*k < 4*(a+n)+1) ↔ (4*(k+a)+1 ≤ i ∧ i < 4*(k+a+n)+1) := by omega
    simp only [shift,shell,reg,if_pos H,E]
  · have E : ¬ (4*(k+a)+1 ≤ i ∧ i < 4*(k+a+n)+1) := by omega
    simp [shift,shell,reg,H,E]
theorem shift_add (k : Nat) (s t : State) : shift k (add s t) = add (shift k s) (shift k t) := by
  funext i; simp only [shift,add]; split <;> simp
theorem shift_peg (k t : Nat) : shift k (peg t) = peg (4*k+t) := by
  funext i; simp only [shift,peg]; split <;> simp_all <;> try omega <;> trace_state
theorem shift_vacancy (k s : Nat) (A : State) :
    shift k (vacancy A s) = vacancy (shift k A) (4*k+s) := by
  funext i; by_cases H:4*k ≤ i
  · have E : (s=i-4*k) ↔ 4*k+s=i := by omega
    simp [shift,vacancy,peg,H,E]
  · simp [shift,vacancy,peg,H]
end Great
