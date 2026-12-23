import Periodic

/-! Direct token conservation, with no inverse matching or abstract conservation
axiom. The input to every local rule is the original physical pile and hand. -/
namespace Sowing.Descents
open Sowing

def Increasing (s : Nat → Nat) := ∀ t, s t<s (t+1)

theorem start_order {s : Nat → Nat} (inc : Increasing s) {t u : Nat} (le : t≤u) :
    s t+(u-t) ≤ s u := by
  induction u with
  | zero =>
    have e : t=0 := by omega
    subst t
    omega
  | succ u ih =>
    by_cases e : t=u+1
    · subst t; omega
    · have a := ih (by omega)
      have b := inc u
      omega

theorem start_growth {s : Nat → Nat} (inc : Increasing s) (t : Nat) : t ≤ s t := by
  have g := start_order inc (Nat.zero_le t)
  omega

def First (s : Nat → Nat) (t d : Nat) :=
  d≤s t ∧ ∀ u, u<t → s u<d

private theorem virgin (G : History) {t d : Nat} (old : ∀ u, u<t → G.start u<d) :
    G.pile t d=G.pile 0 d := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have x := G.move t d
    have a := (G.support t (d+1)).mpr (by have := old t (by omega); omega)
    have b := (G.support t d).mpr (old t (by omega))
    rw [a,b] at x
    have e : G.pile (t+1) d=G.pile t d := by
      cases h : G.pile t d with
      | zero => simp_all [choices]
      | succ v => simp_all [choices]
    exact e.trans (ih (fun u hu => old u (by omega)))

def handLabel (t d h : Nat) : Int := (t : Int)+d+1-h
def pileLabel (t d v : Nat) : Int := (t : Int)+d-v
def B (G : History) (t : Nat) := t+G.start t+1

/-- Exhaustive *possible* origins of diagonal score labels. No implication in
the reverse direction (that every source reaches the store) is asserted. -/
inductive Source (G : History) : Int → Prop
  | regular (t d : Nat) (first : First G.start t d) (notStart : d<G.start t) :
      Source G (pileLabel t d (G.pile 0 d))
  | startPile (t : Nat) :
      Source G (handLabel t (G.start t) (G.pile 0 (G.start t)))
  | virtualStart (t : Nat) : Source G (B G t : Nat)

private theorem active_action {h v x j : Nat} (pos : 0<h) (p : (x,j) ∈ choices h v) :
    (h=1 ∧ x=0 ∧ j=v+1) ∨ (1<h ∧ x=v+1 ∧ j+1=h) := by
  cases h with
  | zero => omega
  | succ h =>
    cases h with
    | zero =>
      cases v with
      | zero => simp [choices] at p
      | succ v => simp [choices] at p; exact Or.inl ⟨rfl,p.1,p.2⟩
    | succ h => simp [choices] at p; exact Or.inr ⟨by omega,p.1,by omega⟩

private theorem starting_action {v x j : Nat} (pos : 0<j) (p : (x,j) ∈ choices 0 v) :
    x=0 ∧ j=v := by
  cases v with
  | zero => simp [choices] at p; omega
  | succ v =>
    simp [choices] at p
    rcases p with h|h; · omega
    exact h

private theorem token_row (G : History) (inc : Increasing G.start) (t : Nat)
    (old : ∀ d, (∃ u, u<t ∧ d≤G.start u) → Source G (pileLabel t d (G.pile t d))) :
    ∀ d, d≤G.start t →
      Source G (handLabel t d (G.hand t d)) ∧
      Source G (pileLabel (t+1) d (G.pile (t+1) d)) := by
  have run : ∀ n d, d+n=G.start t →
      Source G (handLabel t d (G.hand t d)) ∧
      Source G (pileLabel (t+1) d (G.pile (t+1) d)) := by
    intro n
    induction n with
    | zero =>
      intro d eq
      have he : d=G.start t := by omega
      subst d
      have isNew := virgin G (d:=G.start t) (t:=t) (by
        intro u h
        have := start_order inc (Nat.le_of_lt h)
        omega)
      have pick := G.move t (G.start t)
      rw [(G.support t _).mpr (by omega : G.start t<G.start t+1)] at pick
      have pos : 0<G.hand t (G.start t) := by have := G.support t (G.start t); omega
      obtain ⟨empty,grip⟩ := starting_action pos pick
      constructor
      · rw [grip,isNew]; exact .startPile t
      · rw [empty]
        have eq : pileLabel (t+1) (G.start t) 0=(B G t : Int) := by
          unfold pileLabel B; omega
        rw [eq]; exact .virtualStart t
    | succ n ih =>
      intro d eq
      have between : d<G.start t := by omega
      obtain ⟨flow,_⟩ := ih (d+1) (by omega)
      have deposit : Source G (pileLabel t d (G.pile t d)) := by
        by_cases seen : ∃ u, u<t ∧ d≤G.start u
        · exact old d seen
        · have fresh : ∀ u, u<t → G.start u<d := by
            intro u hu
            by_cases hd : d≤G.start u
            · exact False.elim (seen ⟨u,hu,hd⟩)
            · omega
          rw [virgin G fresh]
          exact .regular t d ⟨by omega,fresh⟩ between
      have pos : 0<G.hand t (d+1) := by have := G.support t (d+1); omega
      rcases active_action pos (G.move t d) with ⟨one,empty,relay⟩ | ⟨_,plus,down⟩
      · have e : handLabel t d (G.hand t d)=pileLabel t d (G.pile t d) := by
          unfold handLabel pileLabel; omega
        have f : pileLabel (t+1) d (G.pile (t+1) d)=handLabel t (d+1) (G.hand t (d+1)) := by
          unfold handLabel pileLabel; omega
        rw [e,f]; exact ⟨deposit,flow⟩
      · have e : handLabel t d (G.hand t d)=handLabel t (d+1) (G.hand t (d+1)) := by
          unfold handLabel; omega
        have f : pileLabel (t+1) d (G.pile (t+1) d)=pileLabel t d (G.pile t d) := by
          unfold pileLabel; omega
        rw [e,f]; exact ⟨flow,deposit⟩
  intro d hd
  exact run (G.start t-d) d (by omega)

theorem all_score_labels_have_sources (G : History) (inc : Increasing G.start) (t : Nat) :
    Source G (t : Int) := by
  have invariant (n : Nat) : ∀ d, (∃ u, u<n ∧ d≤G.start u) → Source G (pileLabel n d (G.pile n d)) := by
    induction n with
    | zero => rintro d ⟨u,hu,_⟩; omega
    | succ n ih =>
      rintro d ⟨u,h,b⟩
      have ord := start_order inc (t:=u) (u:=n) (by omega)
      exact (token_row G inc n ih d (by omega)).2
  have z := (token_row G inc t (invariant t) 0 (Nat.zero_le _)).1
  simpa [handLabel,G.score] using z

/-- The missing physical label immediately below every sufficiently remote
start label must itself be another start label. -/
theorem uniform_predecessor (G : History) (inc : Increasing G.start) {k : Nat}
    (tail : Eventually (fun d => G.pile 0 d=k)) :
    ∃ C, ∀ t, C≤B G t → ∃ u, B G u+(k+1)=B G t := by
  obtain ⟨D,hd⟩ := tail
  refine ⟨2*D+k+3,?_⟩
  intro t big
  let n := B G t-(k+1)
  have nval : n+(k+1)=B G t := by dsimp [n]; omega
  have result := all_score_labels_have_sources G inc n
  generalize eqn : (n : Int)=z at result
  cases result with
  | regular u d first ns =>
    obtain ⟨_,prev⟩ := first
    have ud : u≤d := by
      by_cases e : d<u
      · have smaller := prev d e
        have := start_growth inc d
        omega
      · omega
    have gl : n≤u+d := by unfold pileLabel at eqn; omega
    have dlarge : D≤d := by omega
    have origin := hd d dlarge
    change G.pile 0 d=k at origin
    unfold pileLabel at eqn
    unfold B at nval
    have sameX : u+d=t+G.start t := by omega
    by_cases order : u≤t
    · have h := start_order inc order
      omega
    · have h := prev t (by omega)
      omega
  | startPile u =>
    have initBig : D≤G.start u := by
      have h := start_growth inc u
      unfold handLabel at eqn
      omega
    have he := hd _ initBig
    change G.pile 0 (G.start u)=k at he
    unfold handLabel at eqn
    unfold B at nval
    by_cases eq : u=t
    · subst u; omega
    · by_cases ord : u≤t
      · have h := start_order inc ord
        omega
      · have h := start_order inc (t:=t) (u:=u) (by omega)
        omega
  | virtualStart u => exact ⟨u,by omega⟩

#print axioms all_score_labels_have_sources
#print axioms uniform_predecessor
end Sowing.Descents

