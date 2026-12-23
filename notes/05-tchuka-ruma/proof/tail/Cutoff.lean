import Single

namespace Sowing.Cutoff
open Sowing

def block (k : Nat) := (k+1)*(k+2)
def budget (k : Nat) (hs : List Nat) := (hs.length-count hs)*block k + cost k hs

/-- A new start buys one whole block; otherwise the collision countdown drops
by exactly one.  This potential avoids a separate segmentation argument. -/
theorem budget_step {k xs ys w} (hk : 0<k) (c : Col xs k ys w)
    (g : Good k xs) (two : 2≤count xs) : budget k ys + 1 ≤ budget k xs := by
  have gy := col_good c (Nat.le_refl _) g
  have len := col_len c
  obtain ⟨le,quiet⟩ := col_class c
  by_cases e : count xs=count ys
  · have dec := cost_step hk (quiet e) g two
    unfold budget
    rw [len,e]
    omega
  · have cy := count_le ys
    have drop : ys.length-count ys+1 ≤ xs.length-count xs := by omega
    have mul := Nat.mul_le_mul_right (block k) drop
    rw [Nat.succ_mul] at mul
    have small : cost k ys < block k := cost_lt gy
    unfold budget
    omega

theorem multi_bound {k xs n ts} (hk : 0<k) (p : Walk k xs n ts)
    (g : Good k xs) (two : 2≤count xs) : n ≤ budget k xs := by
  induction p with
  | nil => omega
  | cons c _ ih =>
    have le := (col_class c).1
    have b := ih (col_good c (Nat.le_refl _) g) (by omega)
    have d := budget_step hk c g two
    omega

theorem after_second {k a b h ys w n ts} (hk : 0<k) (c : Col (solo a h b) k ys w)
    (g : Good k ys) (multi : 2≤count ys) (p : Walk k ys n ts) :
    n+1 ≤ (a+b)*block k := by
  have len := col_len c
  rw [solo_len] at len
  have cy := count_le ys
  have drop : ys.length-count ys+1 ≤ a+b := by omega
  have mul := Nat.mul_le_mul_right (block k) drop
  rw [Nat.succ_mul] at mul
  have small : cost k ys < block k := cost_lt g
  have rem := multi_bound hk p g multi
  unfold budget at rem
  omega

/-- Preserve the terminal vector while replacing the single-active initial
stretch by at most k columns. The first additional start and the entire
remaining board together cost at most one block per other row. -/
theorem from_one {k a b u : Nat} (hk : 0<k) (pu : 0<u) (hu : u≤k+1) :
    ∀ n h ts, 0<h → Good k (solo a h b) → Walk k (solo a h b) n ts →
      ∃ m ≤ k+(a+b)*block k, Walk k (solo a u b) m ts := by
  intro n
  induction n with
  | zero =>
    intro h ts ph g p
    cases p
    obtain ⟨m,bound,p⟩ := solo_shortcut hk pu hu ph (solo_hand_bound g ph)
    exact ⟨m,by omega,p⟩
  | succ n ih =>
    intro h ts ph g p
    cases h with
    | zero => omega
    | succ h =>
      cases p with
      | @cons _ js _ w _ c p =>
        have gg := col_good c (Nat.le_refl _) g
        have initial : count (solo a (h+1) b)=1 := by
          simp [count,active_solo a (h+1) b ph]
        have ⟨inc,quiet⟩ := col_class c
        by_cases e : count (solo a (h+1) b) = count js
        · obtain ⟨j,eq⟩ := quiet_solo (quiet e)
          subst js
          exact ih (j+1) ts (by omega) gg p
        · have two : 2≤count js := by omega
          have endBound := after_second hk c gg two p
          obtain ⟨m,bound,q⟩ := solo_shortcut hk pu hu ph (solo_hand_bound g ph)
          exact ⟨m+(n+1),by omega, walk_append q (.cons c p)⟩

def boardCutoff (k r : Nat) := (k+1) + (r-1)*block k

/-- Stronger cut form: the compressed board preserves all outgoing hands,
not just the fact that the play scores at the store. -/
theorem compact_columns {k r n ts} (hk : 0<k)
    (p : Walk k (List.replicate r 0) n ts) :
    ∃ m≤boardCutoff k r, Walk k (List.replicate r 0) m ts := by
  induction n generalizing ts with
  | zero => cases p; exact ⟨0,Nat.zero_le _,.nil⟩
  | succ n ih =>
    cases p with
    | @cons _ js _ w _ c p =>
      rcases zero_col_class r c with ⟨same,_⟩ | ⟨a,b,rab,_,eq,_⟩
      · subst js
        exact ih p
      · subst js
        have gg := col_good c (Nat.le_refl _) (good_zeros k r)
        obtain ⟨m,mb,short⟩ := from_one hk hk (by omega : k≤k+1) n k ts hk gg p
        have sub : r-1=a+b := by omega
        exact ⟨m+1,by unfold boardCutoff; rw [sub]; omega,.cons c short⟩

/-- Every feasible score on any uniform positive-load, no-wrap relay board
has a witness on a board of at most the stated number of ordinary pits. -/
theorem linearBoardCutoff {k n r : Nat} (hk : 0<k) {b : Word} (p : Play k n r b) :
    ∃ m, m ≤ (k+1)+(r-1)*((k+1)*(k+2)) ∧ ∃ b', Play k m r b' := by
  obtain ⟨ts,walk,last⟩ := (feasible_iff_walk k n r).mp ⟨b,p⟩
  obtain ⟨m,len,walk⟩ := compact_columns hk walk
  exact ⟨m,len,(feasible_iff_walk k m r).mpr ⟨ts,walk,last⟩⟩

#print axioms feasible_iff_walk
#print axioms compact_columns
#print axioms linearBoardCutoff
end Sowing.Cutoff
