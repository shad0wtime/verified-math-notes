import Sowing
namespace Sowing

def Bounded (b : Word) (n : Nat) := ∀ z, z ∈ b → z ≤ n

theorem choiceBounds {h v z j cap} (hnd : h ≤ cap+1) (pit : v ≤ cap)
    (tr : (z,j) ∈ choices h v) : z≤cap+1 ∧ j≤cap+1 := by
  cases h with
  | zero =>
    cases v <;> simp [choices] at tr
    all_goals grind
  | succ h =>
    cases h with
    | zero =>
      cases v <;> simp [choices] at tr
      grind
    | succ h =>
      simp [choices] at tr; grind

theorem sowBounded {h x y} (mv : Sow h x y) {cap} (hh : h≤cap+1)
    (hx : Bounded x cap) : Bounded y (cap+1) := by
  induction mv with
  | store => intro _ e; contradiction
  | @pit h v z j xs ys tr rest ih =>
    have hv := hx v (by simp)
    have hs := choiceBounds hh hv tr
    have bt : Bounded ys (cap+1) := ih hs.2 (fun t et => hx t (by simp [et]))
    intro a ea
    rcases List.mem_cons.mp ea with rfl | other
    · exact hs.1
    · exact bt a other

theorem playBounded {k n r b} (p : Play k n r b) : Bounded b (k+r) := by
  induction p with
  | start => intro z hz; have := List.eq_of_mem_replicate hz; omega
  | score _ mv ih =>
    have h := sowBounded mv (cap:=_) (by omega) ih
    simpa [Nat.add_assoc] using h

/-- The backward table used by the independent reverse-direction computation.
Only the last alternative may need the chronological carry bound. -/
def reverseChoices (cap h v : Nat) : List (Nat × Nat) :=
  if h=0 then [(v,0)] else
   (if h=v then [(0,0)] else []) ++
   (if 0<v ∧ h=v+1 then [(0,1)] else []) ++
   (if h<cap then [(v+1,h+1)] else [])

theorem reverseChoices_iff {cap hi ho v z : Nat} (pos : 0<cap) :
   (z,hi) ∈ reverseChoices cap ho v ↔ ((z,ho) ∈ choices hi v ∧ hi≤cap) := by
  cases hi with
  | zero =>
    cases v <;> cases ho <;> simp [reverseChoices,choices] <;> grind
  | succ hi =>
    cases hi with
    | zero =>
      cases v <;> cases ho <;> simp [reverseChoices,choices] <;> grind
    | succ hi =>
      cases ho with
      | zero => simp [reverseChoices,choices]
      | succ ho =>
        simp [reverseChoices,choices]
        grind

/-- A reverse scan, reading the nearest ordinary pit first. -/
inductive Backward (cap : Nat) : Nat → Word → Word → Nat → Prop
  | nil {h} : Backward cap h [] [] h
  | step {h v z j xs ys e} : (z,j) ∈ reverseChoices cap h v →
       Backward cap j xs ys e → Backward cap h (v::xs) (z::ys) e

theorem backwards_snoc {cap s x y t} (h : Backward cap s x y t)
    {z j v} (e : (z,j) ∈ reverseChoices cap t v) :
    Backward cap s (x++[v]) (y++[z]) j := by
  induction h with
  | nil => exact .step e .nil
  | step tr _ ih => exact .step tr (ih e)

theorem sow_to_reverse {s x y} (h : Sow s x y) {m} (hs : s≤m+1) (hx : Bounded x m) :
    Backward (m+1) 1 x.reverse y.reverse s := by
  induction h with
  | store => exact .nil
  | @pit s v z j xs ys e _ ih =>
    have hv := hx v (by simp)
    have ht := choiceBounds hs hv e
    have b := ih ht.2 (fun q hq => hx q (by simp [hq]))
    simpa using backwards_snoc b ((reverseChoices_iff (by omega)).mpr ⟨e,hs⟩)

/-- Forward scans with an arbitrary outgoing boundary hand. -/
inductive Forward : Nat → Word → Word → Nat → Prop
  | nil {h} : Forward h [] [] h
  | step {h v z j xs ys e} : (z,j) ∈ choices h v →
         Forward j xs ys e → Forward h (v::xs) (z::ys) e

theorem forwards_snoc {s x y t} (h : Forward s x y t) {z j v}
    (e : (z,j) ∈ choices t v) : Forward s (x++[v]) (y++[z]) j := by
  induction h with
  | nil => exact .step e .nil
  | step tr _ ih => exact .step tr (ih e)

theorem reverse_to_forward {cap s x y t} (p : 0<cap) (h : Backward cap s x y t) :
    Forward t x.reverse y.reverse s := by
  induction h with
  | nil => exact .nil
  | step e _ ih => simpa using forwards_snoc ih ((reverseChoices_iff p).mp e).1

theorem forward_store {s x y t} (h : Forward s x y t) (e : t=1) : Sow s x y := by
  induction h with
  | nil => subst_vars; exact .store
  | step tr _ ih => exact .pit tr (ih e)

/-- On actual reachable boards the capped reverse-direction transducer is
exactly equivalent to the full original scoring turn, in both directions. -/
theorem actual_reverse_turn {k n r b y} (p : Play k n r b) :
    Sow 0 b y ↔ Backward (k+r+1) 1 b.reverse y.reverse 0 := by
  constructor
  · intro h; exact sow_to_reverse h (by omega) (playBounded p)
  · intro h
    simpa using forward_store (reverse_to_forward (by omega) h) rfl

#print axioms playBounded
#print axioms reverseChoices_iff
#print axioms actual_reverse_turn
end Sowing
