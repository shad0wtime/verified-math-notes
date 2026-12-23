import Rectangle
import Collision

namespace Sowing.Cutoff
open Sowing

def active : List Nat → List Nat
  | [] => []
  | h::hs => if h=0 then active hs else h::active hs

def count (hs : List Nat) := (active hs).length

def bump (v h : Nat) : Nat := if h=0 then v else v+1

/-- Earlier active rows can add at most one seed each at a pit. -/
def Good (v : Nat) : List Nat → Prop
  | [] => True
  | h::hs => h ≤ v+1 ∧ Good (bump v h) hs

theorem choice_info {h v z j} (p : (z,j) ∈ choices h v) :
    (j=0 → h=0 ∧ z=v) ∧ j ≤ max h (v+1) ∧ z ≤ bump v j := by
  cases h with
  | zero =>
    cases v with
    | zero =>
      simp [choices] at p; obtain ⟨rfl,rfl⟩ := p; simp [bump]
    | succ v =>
      simp [choices] at p; rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [bump]
  | succ h =>
    cases h with
    | zero =>
      cases v with
      | zero => simp [choices] at p
      | succ v =>
        simp [choices] at p; obtain ⟨rfl,rfl⟩ := p; simp [bump]
    | succ h =>
      simp [choices] at p; obtain ⟨rfl,rfl⟩ := p
      simp [bump]; omega

theorem bump_mono {x y : Nat} (e : x≤y) (h : Nat) : bump x h ≤ bump y h := by
  by_cases eq : h=0 <;> simp [bump,eq,e]

theorem good_mono {v u hs} (hg : Good v hs) (le : v≤u) : Good u hs := by
  induction hs generalizing v u with
  | nil => trivial
  | cons h hs ih => exact ⟨by have := hg.1; omega, ih hg.2 (bump_mono le h)⟩

theorem col_good {xs ys v w} (c : Col xs v ys w) {K : Nat}
    (hv : v≤K) (g : Good K xs) : Good K ys := by
  induction c generalizing K with
  | nil => trivial
  | @cons h hs v z j js w pick _ ih =>
    obtain ⟨zero,jb,zb⟩ := choice_info pick
    have lev : bump v j ≤ bump K j := bump_mono hv j
    have inc : bump K h ≤ bump K j := by
      by_cases e : j=0
      · simp [bump,e,(zero e).1]
      · simp [bump,e]; split <;> omega
    exact ⟨by have := g.1; omega, ih (Nat.le_trans zb lev) (good_mono g.2 inc)⟩

theorem good_active {v xs} (g : Good v xs) : Good v (active xs) := by
  induction xs generalizing v with
  | nil => trivial
  | cons h hs ih =>
    by_cases e : h=0
    · simpa [active,e,bump] using ih g.2
    · simp only [active,e,ite_false,Good]
      exact ⟨g.1,ih g.2⟩

theorem active_pos {xs : List Nat} : ∀ h ∈ active xs, 0<h := by
  induction xs with
  | nil => simp [active]
  | cons h hs ih =>
    by_cases e : h=0
    · simpa [active,e] using ih
    · simpa [active,e] using And.intro (show 0<h by omega) ih

theorem count_le (xs : List Nat) : count xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons h hs ih =>
    by_cases e : h=0 <;> simp [count,active,e] at * <;> omega

theorem col_len {xs ys v w} (c : Col xs v ys w) : xs.length=ys.length := by
  induction c with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- A column with no newly starting row; inactive rows must skip unchanged. -/
inductive Quiet : List Nat → Nat → List Nat → Nat → Prop where
  | nil {v} : Quiet [] v [] v
  | skip {xs v ys w} : Quiet xs v ys w → Quiet (0::xs) v (0::ys) w
  | live {h xs v z j ys w} : (z,j+1) ∈ choices (h+1) v → Quiet xs z ys w →
      Quiet ((h+1)::xs) v ((j+1)::ys) w

theorem col_class {xs ys v w} (c : Col xs v ys w) :
    count xs ≤ count ys ∧ (count xs=count ys → Quiet xs v ys w) := by
  induction c with
  | nil => exact ⟨Nat.le_refl _,fun _ => .nil⟩
  | @cons h hs v z j js w pick _ ih =>
    obtain ⟨le,eq⟩ := ih
    obtain ⟨zero,_,_⟩ := choice_info pick
    cases h with
    | zero =>
      cases j with
      | zero =>
        obtain ⟨_,rfl⟩ := zero rfl
        exact ⟨le, fun e => .skip (eq e)⟩
      | succ j =>
        simp only [count,active,ite_true,Nat.succ_ne_zero,ite_false,List.length_cons] at *
        exact ⟨by omega,fun _ => by omega⟩
    | succ h =>
      cases j with
      | zero => exact (Nat.succ_ne_zero _ (zero rfl).1).elim
      | succ j =>
        simp only [count,active,Nat.succ_ne_zero,ite_false,List.length_cons] at *
        exact ⟨by omega,fun e => .live pick (eq (by omega))⟩

theorem quiet_project {xs ys v w} (c : Quiet xs v ys w) :
    Col (active xs) v (active ys) w := by
  induction c with
  | nil => exact .nil
  | skip _ ih => exact ih
  | live p _ ih => simpa [active] using (Col.cons p ih)

def frontCost (k : Nat) : List Nat → Nat
  | (a+1)::(b+1)::_ => collisionDistance (k+1) a b
  | _ => 0

def cost (k : Nat) (xs : List Nat) := frontCost k (active xs)

theorem frontCost_lt {k xs} (gg : Good k xs) : frontCost k xs < (k+1)*(k+2) := by
  have pos : 0 < (k+1)*(k+2) := Nat.mul_pos (by omega) (by omega)
  cases xs with
  | nil => exact pos
  | cons a xs =>
    cases xs with
    | nil => cases a <;> exact pos
    | cons b xs =>
      cases a with
      | zero => exact pos
      | succ a =>
        cases b with
        | zero => exact pos
        | succ b =>
          have h₁ := gg.1
          have h₂ := gg.2.1
          simp only [bump,Nat.succ_ne_zero,ite_false] at h₂
          exact collisionDistance_lt (by omega) (by omega)

theorem frontCost_step {k xs ys w} (hk : 0<k) (c : Col xs k ys w)
    (gg : Good k xs) (two : 2 ≤ xs.length) (positive : ∀ h ∈ xs, 0<h) :
    frontCost k ys + 1 = frontCost k xs := by
  cases xs with
  | nil => simp at two
  | cons a xs =>
    cases xs with
    | nil => simp at two
    | cons b xs =>
      have pa := positive a (by simp)
      have pb := positive b (by simp)
      cases a with
      | zero => omega
      | succ a =>
        cases b with
        | zero => omega
        | succ b =>
          cases c with
          | @cons _ _ _ z u _ _ p c =>
            cases c with
            | @cons _ _ _ w v _ _ q _ =>
              cases u with
              | zero => exact (Nat.succ_ne_zero _ ((choice_info p).1 rfl).1).elim
              | succ u =>
                cases v with
                | zero => exact (Nat.succ_ne_zero _ ((choice_info q).1 rfl).1).elim
                | succ v =>
                  have h₁ := gg.1
                  have h₂ := gg.2.1
                  simp only [bump,Nat.succ_ne_zero,ite_false] at h₂
                  exact (collisionDistance_step hk (by omega) (by omega) p q).2.2

theorem cost_step {k xs ys w} (hk : 0<k) (c : Quiet xs k ys w)
    (gg : Good k xs) (two : 2≤count xs) : cost k ys + 1 = cost k xs :=
  frontCost_step hk (quiet_project c) (good_active gg) two active_pos

theorem cost_lt {k xs} (gg : Good k xs) : cost k xs < (k+1)*(k+2) :=
  frontCost_lt (good_active gg)

end Sowing.Cutoff
