import Uniform
import Cutoff

namespace Sowing.Descents
open Sowing Sowing.Cutoff

/-- A finite schedule of actual complete scoring turns on the half-line.
The support condition picks one finite start per turn. All cells outside
that pit are skipped; any fixed finite schedule thus fits on a finite board. -/
structure FiniteHistory (k R : Nat) where
  start : Nat → Nat
  pile : Nat → Nat → Nat
  hand : Nat → Nat → Nat
  initial : ∀ d, pile 0 d=k
  move : ∀ t, t<R → ∀ d, (pile (t+1) d,hand t d) ∈ choices (hand t (d+1)) (pile t d)
  support : ∀ t, t<R → ∀ d, hand t d=0 ↔ start t<d
  score : ∀ t, t<R → hand t 0=1

def Ascending {k R : Nat} (F : FiniteHistory k R) :=
  ∀ t, t+1<R → F.start t<F.start (t+1)

theorem finite_sow {k R : Nat} (F : FiniteHistory k R) (t n : Nat) (ht : t<R) :
    Sow (F.hand t n) (word (F.pile t) n) (word (F.pile (t+1)) n) := by
  induction n with
  | zero => simpa [word,F.score t ht] using Sow.store
  | succ n ih => exact .pit (F.move t ht n) ih

private theorem finite_order {k R : Nat} {F : FiniteHistory k R} (a : Ascending F)
    {u t : Nat} (hu : u≤t) (ht : t<R) : F.start u ≤ F.start t := by
  induction t with
  | zero => have e : u=0 := Nat.eq_zero_of_le_zero hu; subst u; omega
  | succ t ih =>
    by_cases e : u=t+1
    · subst u; omega
    · have := ih (by omega) (by omega)
      have := a t ht
      omega

private def vec (f : Nat → Nat) (a : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => f a :: vec f (a+1) n

private theorem vec_len (f : Nat → Nat) (a n : Nat) : (vec f a n).length=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [vec,ih]

private theorem vec_zero {f : Nat → Nat} {a n : Nat} (h : ∀ t, a≤t → t<a+n → f t=0) :
    vec f a n=List.replicate n 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [vec,List.replicate_succ,h a (by omega) (by omega),ih (a:=a+1) (by intro t lo hi; exact h t (by omega) (by omega))]

private theorem vec_split (f : Nat → Nat) (a n r : Nat) :
    vec f a (n+r)=vec f a n++vec f (a+n) r := by
  induction n generalizing a with
  | zero => simp [vec]
  | succ n ih =>
    have e : n+1+r=(n+r)+1 := by omega
    rw [e,vec,vec,ih]
    simp [Nat.add_comm,Nat.add_left_comm]

private theorem count_append (xs ys : List Nat) :
    count (xs++ys)=count xs+count ys := by
  induction xs with
  | nil => simp [count,active]
  | cons x xs ih =>
    by_cases z : x=0
    · simpa [count,active,z] using ih
    · simp [count,active,z] at *; omega

private def columnHands {k R : Nat} (F : FiniteHistory k R) (q d : Nat) :=
  vec (fun t => F.hand t d) 0 q

private theorem temporal_col {k R : Nat} (F : FiniteHistory k R) (d a q : Nat) (le : a+q≤R) :
    Col (vec (fun t=>F.hand t (d+1)) a q) (F.pile a d)
        (vec (fun t=>F.hand t d) a q) (F.pile (a+q) d) := by
  induction q generalizing a with
  | zero => exact .nil
  | succ q ih =>
    have w := ih (a+1) (by omega)
    have eq : a+1+q=a+(q+1) := by omega
    rw [eq] at w
    exact .cons (F.move a (by omega) d) w

private theorem segment {k R : Nat} (F : FiniteHistory k R) (q : Nat) (hq : q≤R) (d n : Nat) :
    Walk k (columnHands F q (d+n)) n (columnHands F q d) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    have c := temporal_col F (d+n) 0 q (by omega)
    rw [F.initial] at c
    exact .cons c ih

private theorem good_after {k n : Nat} {xs ys : List Nat} (p : Walk k xs n ys)
    (g : Good k xs) : Good k ys := by
  induction p with
  | nil => exact g
  | cons c _ ih => exact ih (col_good c (Nat.le_refl _) g)

/-- Every start except the last in an ascending finite history has a bound
depending only on its time index and the starting load, not on the total
length or any later choice. It follows from the original two-live-turn
collision potential, without compactness or a postulated gap bound. -/
theorem nonfinal_start_bound {k R : Nat} (hk : 0<k) (F : FiniteHistory k R)
    (asc : Ascending F) (t : Nat) (two : t+1<R) :
    F.start t ≤ (t+3)*block k := by
  let d := F.start t
  let q := t+2
  let endD := F.start (t+1)+1
  have ord := asc t two
  have dl : d≤endD := by dsimp [d,endD]; omega
  have leR : q≤R := by dsimp [q]; omega
  have zero : columnHands F q endD = List.replicate q 0 := by
    apply vec_zero
    intro i _ hi
    have le : i≤t+1 := by dsimp [q] at hi; omega
    have old := finite_order asc le two
    exact (F.support i (by omega) endD).mpr (by dsimp [endD]; omega)
  have outer := segment F q leR d (endD-d)
  rw [Nat.add_sub_of_le dl,zero] at outer
  have g := good_after outer (good_zeros k q)
  have last := segment F q leR 0 d
  simp only [Nat.zero_add] at last
  have live : 2≤count (columnHands F q d) := by
    have x : F.hand t d≠0 := by have := F.support t (by omega) d; dsimp [d] at *; omega
    have y : F.hand (t+1) d≠0 := by have := F.support (t+1) two d; dsimp [d] at *; omega
    unfold columnHands
    change 2≤count (vec (fun i=>F.hand i d) 0 (t+2))
    rw [vec_split _ 0 t 2,count_append]
    simp [vec,count,active,x,y]
  have nb := multi_bound hk last g live
  have cst := cost_lt g
  have len : (columnHands F q d).length=q := vec_len .. 
  have cm := Nat.mul_le_mul_right (block k) (Nat.sub_le (columnHands F q d).length (count (columnHands F q d)))
  rw [len] at cm
  unfold budget at nb
  rw [len] at nb
  change cost k (columnHands F q d)<block k at cst
  change d ≤ (t+3)*block k
  have align : (t+3)*block k=q*block k+block k := Nat.succ_mul q _
  omega

#print axioms nonfinal_start_bound
end Sowing.Descents

