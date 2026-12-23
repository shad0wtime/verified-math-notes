import Hands

namespace Sowing.Cutoff
open Sowing

def solo (left hand right : Nat) : List Nat :=
  List.replicate left 0 ++ hand :: List.replicate right 0

theorem skip_mem (v : Nat) : (v,0) ∈ choices 0 v := by cases v <;> simp [choices]

theorem zeros_skip (n v : Nat) :
    Col (List.replicate n 0) v (List.replicate n 0) v := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons (skip_mem _) ih

theorem zeros_dry {n ys w} (c : Col (List.replicate n 0) 0 ys w) :
    ys=List.replicate n 0 ∧ w=0 := by
  induction n generalizing ys w with
  | zero => cases c; exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ] at c ⊢
    cases c with
    | cons pick c =>
      simp [choices] at pick
      obtain ⟨rfl,rfl⟩ := pick
      have ⟨eq,w⟩ := ih c
      exact ⟨by simp [eq],w⟩

theorem zero_col_class (n : Nat) {v ys w} (c : Col (List.replicate n 0) v ys w) :
    (ys=List.replicate n 0 ∧ w=v) ∨
    ∃ a b, n=a+b+1 ∧ 0<v ∧ ys=solo a v b ∧ w=0 := by
  induction n generalizing v ys w with
  | zero =>
    cases c; exact Or.inl ⟨rfl,rfl⟩
  | succ n ih =>
    cases v with
    | zero => exact Or.inl (zeros_dry c)
    | succ v =>
      rw [List.replicate_succ] at c
      cases c with
      | cons pick c =>
        simp [choices] at pick
        rcases pick with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rcases ih c with ⟨eq,w⟩ | ⟨a,b,nab,pos,eq,w⟩
          · exact Or.inl ⟨by simp [List.replicate_succ,eq],w⟩
          · exact Or.inr ⟨a+1,b,by omega,pos,by simp [solo,List.replicate_succ,eq],w⟩
        · obtain ⟨eq,w⟩ := zeros_dry c
          exact Or.inr ⟨0,n,by omega,by omega,by simp [solo,eq],w⟩

theorem quiet_zeros {n v ys w} (c : Quiet (List.replicate n 0) v ys w) :
    ys=List.replicate n 0 := by
  induction n generalizing v ys w with
  | zero => cases c; rfl
  | succ n ih =>
    rw [List.replicate_succ] at c ⊢
    cases c with
    | skip c => exact congrArg (0::·) (ih c)

theorem quiet_solo {a h b v ys w} (c : Quiet (solo a (h+1) b) v ys w) :
    ∃ j, ys=solo a (j+1) b := by
  induction a generalizing v ys w with
  | zero =>
    change Quiet ((h+1)::List.replicate b 0) v ys w at c
    cases c with
    | live _ c => exact ⟨_,congrArg (_::·) (quiet_zeros c)⟩
  | succ a ih =>
    simp only [solo,List.replicate_succ,List.cons_append] at c ⊢
    cases c with
    | skip c =>
      obtain ⟨j,e⟩ := ih c
      exact ⟨j,congrArg (0::·) e⟩

theorem solo_len (a h b : Nat) : (solo a h b).length = a+b+1 := by
  simp [solo]; omega

theorem active_zeros (r : Nat) : active (List.replicate r 0) = [] := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ,active,ih]

theorem active_solo (a h b : Nat) (pos : h>0) : active (solo a h b) = [h] := by
  induction a with
  | zero => simp [solo,active,active_zeros,show h≠0 by omega]
  | succ a ih =>
    simpa [solo,List.replicate_succ,active] using ih

theorem good_zeros (v r : Nat) : Good v (List.replicate r 0) := by
  induction r with
  | zero => trivial
  | succ r ih => simpa [List.replicate_succ,Good,bump] using ih

theorem solo_hand_bound {k a h b} (g : Good k (solo a h b)) (pos : h>0) :
    h≤k+1 := by
  have gg := good_active g
  rw [active_solo a h b pos] at gg
  exact gg.1

theorem solo_col (a b : Nat) {k h j z} (p : (z,j) ∈ choices h k) :
    Col (solo a h b) k (solo a j b) z := by
  induction a with
  | zero => exact .cons p (zeros_skip b z)
  | succ a ih =>
    simp only [solo,List.replicate_succ,List.cons_append]
    exact .cons (skip_mem _) ih

theorem solo_down (k a b v d : Nat) (pos : 0<v) :
    Walk k (solo a (v+d) b) d (solo a v b) := by
  induction d with
  | zero => exact .nil
  | succ d ih =>
    have p : (k+1,v+d) ∈ choices ((v+d)+1) k := by
      cases e : v+d with
      | zero => omega
      | succ x => simp [choices]
    exact .cons (solo_col a b p) ih

/-- Between two hands at the same unique active row, traverse at most k
columns: descend directly, or go through the relay 1 ↦ k+1 exactly once. -/
theorem solo_shortcut {k a b u v : Nat} (hk : 0<k) (pu : 0<u) (hu : u≤k+1)
    (pv : 0<v) (hv : v≤k+1) : ∃ m≤k, Walk k (solo a u b) m (solo a v b) := by
  by_cases e : v≤u
  · have p := solo_down k a b v (u-v) pv
    have eq : v+(u-v)=u := by omega
    rw [eq] at p
    exact ⟨_,by omega,p⟩
  · have first := solo_down k a b 1 (u-1) (by omega)
    have e₁ : 1+(u-1)=u := by omega
    rw [e₁] at first
    have last := solo_down k a b v ((k+1)-v) pv
    have e₂ : v+(k+1-v)=k+1 := by omega
    rw [e₂] at last
    have reset : (0,k+1) ∈ choices 1 k := by cases k <;> simp_all [choices]
    exact ⟨_,by omega,walk_append first (.cons (solo_col a b reset) last)⟩

end Sowing.Cutoff
