import CarryInheritance

/-!
Fixing the multiplier and base in a two-ended, finite-state recognizer.
The generic finite reachability decision used here is extracted: no
noncomputable/classical decider is used. States are the paper's high and low
upper carries, plus either a lower high/low carry pair or the failed state.
-/

namespace CarryInheritance.Recognition
open SymmetricCarries

abbrev Digit (b d : Int) := 0 ≤ d ∧ d < b

def upperPair (k G a z p q H L : Int) : Prop :=
  k*H+z=L+G*q ∧ k*L+p=H+G*a

/-- The two paired equations, and not just one of them, are equivalent to
the two forced upper numerators. -/
theorem upper_pair_formulas {k G a z p q H L : Int} (hk : 2 ≤ k) :
    upperPair k G a z p q H L ↔
      (k*k-1)*L=G*(k*a+q)-(k*p+z) ∧
      (k*k-1)*H=G*(k*q+a)-(k*z+p) := by
  constructor
  · rintro ⟨h,l⟩
    have h' := congrArg (fun x : Int => k*x) h
    have l' := congrArg (fun x : Int => k*x) l
    grind
  · rintro ⟨lo,hi⟩
    have pos : 0 < k*k-1 := by
      have := Int.mul_pos (show 0<k-1 by omega) (show 0<k+1 by omega)
      grind
    have lo' := congrArg (fun x : Int => k*x) lo
    have hi' := congrArg (fun x : Int => k*x) hi
    have h : (k*k-1)*(k*H+z-L-G*q)=0 := by grind
    have l : (k*k-1)*(k*L+p-H-G*a)=0 := by grind
    have h' := Int.mul_eq_zero.mp h
    have l' := Int.mul_eq_zero.mp l
    constructor <;> omega

abbrev Q (k G : Int) (first : Bool) (a z p q H L : Int) : Prop :=
  Digit G H ∧ Digit G L ∧ (first=true → 0 < H ∧ 0 < L) ∧
  upperPair k G a z p q H L

def lowerNext (m b : Int) (first : Bool) (v u p q : Int) : Option (Int × Int) :=
  let v' := p+b*v-m*q
  let u' := (m*p+u-q)/b
  if Digit b p ∧ Digit b q ∧ (first=true → 0<p ∧ 0<q) ∧
     Digit m v' ∧ Digit m u' ∧ m*p+u=q+b*u' then some (v',u') else none

/-- The proposed finite-state update of the lower carries succeeds exactly
when the two true grade-school columns have the indicated inner carries. -/
theorem lower_next_iff {m b v u p q v' u' : Int} {first : Bool} (hb : 0 < b) :
    lowerNext m b first v u p q = some (v',u') ↔
      Q m b first v u v' u' p q ∧ Digit m v' ∧ Digit m u' := by
  unfold lowerNext
  dsimp only
  split
  next ok =>
    rcases ok with ⟨dp,dq,fp,dv,du,he⟩
    have hv : m*q+(p+b*v-m*q)=p+b*v := by omega
    constructor
    · intro r
      cases r
      exact ⟨⟨dp,dq,fp,he,hv⟩,dv,du⟩
    · rintro ⟨⟨_,_,_,e₁,e₂⟩,_,_⟩
      have ev : p+b*v-m*q=v' := by omega
      have e : m*p+u-q=b*u' := by omega
      have eu : (m*p+u-q)/b=u' := by rw [e, Int.mul_ediv_cancel_left _ (by omega)]
      rw [ev,eu]
  next no =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨⟨dp,dq,fp,e₁,e₂⟩,dv,du⟩
    have ev : p+b*v-m*q=v' := by omega
    have e : m*p+u-q=b*u' := by omega
    have eu : (m*p+u-q)/b=u' := by rw [e, Int.mul_ediv_cancel_left _ (by omega)]
    apply no
    exact ⟨dp,dq,fp,ev.symm ▸ dv,eu.symm ▸ du,eu.symm ▸ e₁⟩

/-- A nonempty path in a directed graph, with optional zero-length path at
a goal. Allows repeated vertices, with no preimposed length bound. -/
inductive CanReach {α : Type} (edge : α → α → Prop) (goal : α → Prop) : α → Prop
  | stop {s} : goal s → CanReach edge goal s
  | step {s t} : edge s t → CanReach edge goal t → CanReach edge goal s

/-- Backward saturation computes an exact answer by a finite search. Each
recursive step erases one actual pending state. The returned certificate is
about unrestricted reachability, with no cutoff on accepted word lengths. -/
def saturation {α : Type} [DecidableEq α] (edge : α → α → Bool) (goal : α → Bool)
    (pending done : List α) (cover : ∀ s, s∈pending ∨ s∈done)
    (seeds : ∀ s, goal s = true → s∈done)
    (sound : ∀ s, s∈done → CanReach (fun q r => edge q r = true) (fun q => goal q=true) s) :
    {xs : List α // ∀ s, s∈xs ↔ CanReach (fun q r => edge q r=true) (fun q => goal q=true) s} := by
  match h : pending.find? (fun x => done.any (edge x)) with
  | none =>
    refine ⟨done, fun s => ⟨sound s, ?_⟩⟩
    intro path
    induction path with
    | stop g => exact seeds _ g
    | @step s t st _ ih =>
      rcases cover s with xs | xs
      · have hno := List.find?_eq_none.mp h s xs
        exact False.elim (hno (List.any_eq_true.mpr ⟨t,ih,st⟩))
      · exact xs
  | some x =>
    have hx : x ∈ pending := List.mem_of_find?_eq_some h
    have hat : done.any (edge x) = true := List.find?_some (p := fun y => done.any (edge y)) h
    have xgood : CanReach (fun q r => edge q r=true) (fun q => goal q=true) x := by
      obtain ⟨t,ht,he⟩ := List.any_eq_true.mp hat
      exact .step he (sound t ht)
    apply saturation edge goal (pending.erase x) (x::done)
    · intro y
      by_cases xy : y=x
      · exact Or.inr (by simp [xy])
      · rcases cover y with yp | yd
        · exact Or.inl ((List.mem_erase_of_ne xy).mpr yp)
        · exact Or.inr (by simp [yd])
    · intro s sg
      simp [seeds s sg]
    · intro s sh
      rcases List.mem_cons.mp sh with sx | sd
      · simpa [sx] using xgood
      · exact sound s sd
termination_by pending.length
decreasing_by
  rw [List.length_erase_of_mem hx]
  have := List.length_pos_of_mem hx
  omega

/-- No classical decision procedure: this computable decider follows a
finite graph and returns its own proof of equivalence to arbitrary paths. -/
def reachDecider {α : Type} [DecidableEq α] (edge : α → α → Bool) (goal : α → Bool)
    (all : List α) (full : ∀ s, s∈all) (s : α) :
    Decidable (CanReach (fun q r => edge q r=true) (fun q => goal q=true) s) :=
  let found := saturation edge goal all (all.filter goal)
    (fun q => .inl (full q)) (fun q h => List.mem_filter.mpr ⟨full q,h⟩)
    (fun _ h => .stop (List.mem_filter.mp h).2)
  decidable_of_iff (s∈found.val) (found.property s)

end CarryInheritance.Recognition
