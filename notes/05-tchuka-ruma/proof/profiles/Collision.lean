import Sowing

namespace Sowing

/-- A gap with no free starts.  Read successive uniform pit columns; the first
active turn acts on the original k, and the second acts on the pile left by
the first.  Later turns cannot affect these earlier turns.  The three natural
arguments are the two incoming positive hands minus one, and the gap length. -/
inductive Cross (k : Nat) : Nat → Nat → Nat → Prop
  | nil {a b} : Cross k a b 0
  | col {a b u v z w n} :
      (z,u+1) ∈ choices (a+1) k →
      (w,v+1) ∈ choices (b+1) z →
      Cross k u v n → Cross k a b (n+1)

/-- Distance to the first simultaneous relay on cycles of periods p and p+1. -/
def collisionDistance (p a b : Nat) : Nat :=
  a + (if b ≤ a then a-b else a+p+1-b) * p

theorem collisionDistance_lt {p a b : Nat} (ha : a < p) (hb : b < p+1) :
    collisionDistance p a b < p*(p+1) := by
  have ht : (if b ≤ a then a-b else a+p+1-b) ≤ p := by split <;> omega
  have mul := Nat.mul_le_mul_right p ht
  unfold collisionDistance
  rw [Nat.mul_succ]; omega

theorem collisionDistance_step {k a b u v z w : Nat}
    (hk : 0 < k) (ha : a < k+1) (hb : b < k+2)
    (s1 : (z,u+1) ∈ choices (a+1) k)
    (s2 : (w,v+1) ∈ choices (b+1) z) :
    u < k+1 ∧ v < k+2 ∧
    collisionDistance (k+1) u v + 1 = collisionDistance (k+1) a b := by
  cases k with
  | zero => omega
  | succ k =>
    cases a with
    | zero =>
      simp [choices] at s1
      obtain ⟨hz,hu⟩ := s1
      subst z
      cases b with
      | zero => simp [choices] at s2
      | succ b =>
        simp [choices] at s2
        obtain ⟨_,hv⟩ := s2
        subst u; subst v
        refine ⟨by omega,by omega,?_⟩
        unfold collisionDistance
        have hle : b ≤ k+1 := by omega
        simp [hle]
        have h : k+1+1-b = (k+1-b)+1 := by omega
        rw [h,Nat.succ_mul]
        omega
    | succ a =>
      simp [choices] at s1
      obtain ⟨hz,hu⟩ := s1
      subst z; subst u
      cases b with
      | zero =>
        simp [choices] at s2
        obtain ⟨_,hv⟩ := s2
        subst v
        refine ⟨by omega,by omega,?_⟩
        unfold collisionDistance
        have h : ¬ k+1+1 ≤ a := by omega
        have d : a+(k+1+1)-(k+1) = a+1 := by omega
        simp [h,d]; omega
      | succ b =>
        simp [choices] at s2
        obtain ⟨_,hv⟩ := s2
        subst v
        refine ⟨by omega,by omega,?_⟩
        unfold collisionDistance
        by_cases h : b ≤ a
        · simp [h]; omega
        · have d : a + 1 + (k+1+1) + 1 - (b+1) =
                       a + (k+1+1) + 1 - b := by omega
          simp [h,d]; omega

theorem cross_le_distance {k a b n} (hc : Cross k a b n) (hk : 0 < k) :
    a < k+1 → b < k+2 → n ≤ collisionDistance (k+1) a b := by
  induction hc with
  | nil => omega
  | col s1 s2 _ ih =>
    intro ha hb
    obtain ⟨hu,hv,step⟩ := collisionDistance_step hk ha hb s1 s2
    have lower := ih hu hv
    omega

/-- The all-k collision lemma from the linear-cutoff argument, obtained directly
from the original pit rules.  This is not by itself the whole compression theorem. -/
theorem startFreeGap {k a b n} (hk : 0 < k) (ha : a < k+1) (hb : b < k+2)
    (hc : Cross k a b n) : n < (k+1)*(k+2) := by
  exact Nat.lt_of_le_of_lt (cross_le_distance hc hk ha hb) (collisionDistance_lt ha hb)

theorem next_pair {k a b} (hk : 0 < k) (pos : 0 < collisionDistance (k+1) a b) :
    ∃ u v z w, (z,u+1) ∈ choices (a+1) k ∧ (w,v+1) ∈ choices (b+1) z := by
  cases k with
  | zero => omega
  | succ k =>
    cases a with
    | zero =>
      cases b with
      | zero => simp [collisionDistance] at pos
      | succ b => exact ⟨k+1,b,0,1,by simp [choices],by simp [choices]⟩
    | succ a =>
      cases b with
      | zero => exact ⟨a,k+2,k+2,0,by simp [choices],by simp [choices]⟩
      | succ b => exact ⟨a,b,k+2,k+3,by simp [choices],by simp [choices]⟩

/-- Exact length of the legal two-turn stretch for each admissible incoming
pair.  Existence here concerns the local stretch; it does not assume these two
boundary hands arise in a full scoring history from a uniform board. -/
theorem exactCollisionDistance {k : Nat} (hk : 0 < k) :
    ∀ n a b, a < k+1 → b < k+2 →
      (Cross k a b n ↔ n ≤ collisionDistance (k+1) a b) := by
  intro n
  induction n with
  | zero => intro a b ha hb; exact ⟨fun _ => Nat.zero_le _, fun _ => .nil⟩
  | succ n ih =>
    intro a b ha hb
    constructor
    · intro h; exact cross_le_distance h hk ha hb
    · intro h
      obtain ⟨u,v,z,w,s1,s2⟩ := next_pair hk (a:=a) (b:=b) (by omega)
      obtain ⟨hu,hv,eq⟩ := collisionDistance_step hk ha hb s1 s2
      exact .col s1 s2 ((ih u v hu hv).mpr (by omega))

theorem sharpLocalGap (k : Nat) (hk : 0<k) :
    Cross k k (k+1) ((k+1)*(k+2)-1) := by
  apply (exactCollisionDistance hk _ _ _ (by omega) (by omega)).mpr
  unfold collisionDistance
  have ne : ¬ k+1 ≤ k := by omega
  simp only [ne, ite_false]
  have ht : k+(k+1)+1-(k+1)=k+1 := by omega
  rw [ht]
  have he : (k+1)*(k+2)=(k+1)*(k+1)+(k+1) := Nat.mul_succ _ _
  omega

#print axioms startFreeGap
#print axioms exactCollisionDistance
#print axioms sharpLocalGap
end Sowing
