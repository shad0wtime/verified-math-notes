import Cutoff
import Padding

namespace Sowing.Cutoff
open Sowing

/-- Any-board feasibility can be tested at one explicitly prescribed length. -/
theorem exact_board_test {k r : Nat} (hk : 0<k) :
    (∃ n, Feasible k n r) ↔ Feasible k (boardCutoff k r) r := by
  constructor
  · rintro ⟨n,w,hw⟩
    obtain ⟨m,le,win⟩ := linearBoardCutoff hk hw
    exact extend win le
  · exact fun win => ⟨_,win⟩

/-- If there is no uniform upper bound on scores, the guaranteed score on
every board of length n ≥ k+1 grows at the indicated explicit linear rate. -/
theorem unbounded_linear {k : Nat} (hk : 0<k)
    (unbounded : ∀ t, ∃ m r, t≤r ∧ Feasible k m r) (n : Nat) (hn : k+1≤n) :
    Feasible k n (1 + (n-(k+1))/((k+1)*(k+2))) := by
  let q := (n-(k+1)) / block k
  obtain ⟨m,r,le,w,win⟩ := unbounded (1+q)
  have subplay := prefix_play win (1+q) le
  have atCut := (exact_board_test (r:=1+q) hk).mp ⟨m,subplay⟩
  have small : q * block k ≤ n-(k+1) := Nat.div_mul_le_self _ _
  have len : boardCutoff k (1+q) ≤ n := by
    unfold boardCutoff
    rw [Nat.add_sub_cancel_left]
    have hh := Nat.add_le_add_left small (k+1)
    simpa only [Nat.add_comm (k+1) (n-(k+1)), Nat.sub_add_cancel hn] using hh
  exact extend atCut len

/-- A self-contained executable search. Empty last landings and overshoots
produce no successor; no auxiliary approximation to the game is used. -/
def successors : Nat → Word → List Word
  | h, [] => if h=1 then [[]] else []
  | h, v::vs => (choices h v).flatMap fun (z,j) =>
      (successors j vs).map (z::·)

theorem mem_successors {h x y} : y ∈ successors h x ↔ Sow h x y := by
  induction x generalizing h y with
  | nil =>
    by_cases e : h=1
    · subst h
      simp only [successors,ite_true,List.mem_singleton]
      exact ⟨fun e => e ▸ .store,fun s => by cases s; rfl⟩
    · simp [successors,e]
      intro s; cases s; contradiction
  | cons v xs ih =>
    simp only [successors,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨⟨z,j⟩,pick,tail,ok,rfl⟩
      exact .pit pick (ih.mp ok)
    · intro s
      cases s with
      | pit pick sub => exact ⟨_,pick,_,ih.mpr sub,rfl⟩

def positions (k n : Nat) : Nat → List Word
  | 0 => [List.replicate n k]
  | r+1 => (positions k n r).flatMap (successors 0)

theorem mem_positions {k n r b} : b ∈ positions k n r ↔ Play k n r b := by
  induction r generalizing b with
  | zero =>
    simp only [positions,List.mem_singleton]
    exact ⟨fun e => e ▸ .start,fun p => by cases p; rfl⟩
  | succ r ih =>
    simp only [positions,List.mem_flatMap]
    constructor
    · rintro ⟨prev,p,s⟩
      exact .score (ih.mp p) (mem_successors.mp s)
    · intro p
      cases p with
      | score p s => exact ⟨_,ih.mpr p,mem_successors.mpr s⟩

def feasibleAnywhere (k r : Nat) : Bool := !(positions k (boardCutoff k r) r).isEmpty

/-- True iff *some finite board of any length* scores r.  This total Boolean
procedure is meant as a decidability result, not a performance claim. -/
theorem feasibleAnywhere_spec {k r : Nat} (hk : 0<k) :
    feasibleAnywhere k r = true ↔ ∃ n, Feasible k n r := by
  rw [exact_board_test hk]
  unfold feasibleAnywhere Feasible
  simp only [Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem]
  exact exists_congr (fun _ => mem_positions)

#print axioms exact_board_test
#print axioms unbounded_linear
#print axioms feasibleAnywhere_spec
end Sowing.Cutoff
