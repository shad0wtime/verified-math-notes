import Counting

/-! Actual successful parking pairs and the occupied-label tuples on the right-hand side of a cut step. -/
namespace FrustratedParking.Counting
open BlockProduct

/-- The concrete (descending) labelled road used in `original`. -/
def road (N : Nat) : Street := (List.range N).reverse

theorem road_nodup (N : Nat) : (road N).Nodup :=
  List.pairwise_reverse.mpr (List.nodup_range.imp (fun ne => Ne.symm ne))

/-- All currently occupied labels, in the same order as the vacancy sublist. -/
def occupiedRoad (N : Nat) (v : Street) : Street :=
  (road N).filter (fun p => decide (p ∉ v))

theorem occupiedRoad_spec (N p : Nat) (v : Street) :
    p ∈ occupiedRoad N v ↔ p<N ∧ p ∉ v := by simp [occupiedRoad,road]

theorem occupiedRoad_nodup (N : Nat) (v : Street) : (occupiedRoad N v).Nodup :=
  List.Pairwise.filter _ (road_nodup N)

private theorem split_lengths (A v : Street) :
    (A.filter (fun p => decide (p ∉ v))).length +
    (A.filter (fun p => decide (p ∈ v))).length = A.length := by
  induction A with
  | nil => rfl
  | cons a A ih => by_cases m : a ∈ v <;> simp_all <;> omega

theorem occupiedRoad_length {N : Nat} {v : Street} (incl : v.Sublist (road N)) :
    (occupiedRoad N v).length + v.length = N := by
  have p : ((road N).filter (fun x => decide (x ∈ v))).Perm v :=
    (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (road_nodup _))
      ((road_nodup _).sublist incl)).mpr (by
        intro x
        simp only [List.mem_filter,decide_eq_true_eq]
        exact ⟨And.right,fun m => ⟨incl.subset m,m⟩⟩)
  have e := split_lengths (road N) v
  rw [p.length_eq] at e
  simpa [occupiedRoad,road] using e

/-- Success plus exact local test for an *actual* vacancy/preferences pair. -/
def good (v ps : Street) (R : Requirement) : Bool :=
  match finished (drive ps v) with
  | none => false
  | some bs => accepts R 0 none ps bs

theorem good_spec (v ps : Street) (R : Requirement) :
    good v ps R = true ↔
      ∃ bs, drive ps v = some (bs,[]) ∧ accepts R 0 none ps bs = true := by
  cases d : drive ps v with
  | none => simp [good,d,finished]
  | some pr => obtain ⟨bs,w⟩ := pr; cases w <;> simp [good,d,finished]

theorem good_weight (v ps : Street) (R : Requirement) :
    wt (good v ps R) = physicalWeight v ps R := by
  cases a : finished (drive ps v) <;> simp [good,physicalWeight,a,wt]

private theorem filter_length {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = total xs (fun a => wt (p a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases e : p a <;> simp_all [total,wt,Nat.add_comm]

/-- All accepted, successful pairs counted by the literal original model.
Components are the initial vacancy list and the chronological preference word. -/
def physicalPairs (n h : Nat) (R : Requirement) : List (Street × Street) :=
  let A := road (n+h)
  sigmaEnum (layouts n A) (fun v => (words A n).filter fun ps => good v ps R)

theorem physicalPairs_spec (n h : Nat) (R : Requirement) (v ps : Street) :
    (v,ps) ∈ physicalPairs n h R ↔
      v.Sublist (road (n+h)) ∧ v.length=n ∧ ps.length=n ∧
      (∀ p ∈ ps, p<n+h) ∧
      ∃ bs, drive ps v = some (bs,[]) ∧ accepts R 0 none ps bs = true := by
  simp [physicalPairs,sigmaEnum_spec,layouts_spec,words_spec,good_spec,road,and_assoc]

theorem physicalPairs_nodup (n h : Nat) (R : Requirement) : (physicalPairs n h R).Nodup := by
  apply sigmaEnum_nodup _ _ (layouts_nodup _ _ (road_nodup _))
  intro v _
  exact List.Pairwise.filter _ (words_nodup _ (road_nodup _) n)

theorem physicalPairs_length (n h : Nat) (R : Requirement) :
    (physicalPairs n h R).length = original n h R := by
  rw [physicalPairs,sigmaEnum_length,original]
  apply total_congr
  intro v _
  rw [filter_length]
  unfold physicalCount
  apply total_congr
  intro ps _
  exact good_weight _ _ _

theorem used_occupancy (n H : Nat) (R : Requirement) (a : Street × Street)
    (ha : a ∈ physicalPairs n H R) :
    (occupiedRoad (n+H) a.1).length = H := by
  obtain ⟨v,ps⟩ := a
  obtain ⟨sub,sz,_⟩ := (physicalPairs_spec n H R v ps).mp ha
  have eq := occupiedRoad_length sub
  change (occupiedRoad (n+H) v).length = H
  omega

/-- Fully concrete cut tuples: the middle entry is a genuinely successful
tail in the original street simulator and the final entry really chooses its
occupied labels, not positions in a fictitious list of the correct size. -/
def physicalCodes (k t h n : Nat) (R : Requirement) :
    List (Street × (Street × Street) × Street) :=
  codes k t h (fun H => physicalPairs n H R)
    (fun H a => occupiedRoad (n+H) a.1)

theorem physicalCodes_spec (k t h n : Nat) (R : Requirement) (gs v ps sel : Street) :
    (gs,(v,ps),sel) ∈ physicalCodes k t h n R ↔
      gs.length=t ∧ gs.sum ≤ h ∧
      (v,ps) ∈ physicalPairs n (k+(h-gs.sum)) R ∧
      sel.Sublist (occupiedRoad (n+(k+(h-gs.sum))) v) ∧ sel.length=k := by
  exact codes_spec _ _ _ _ _ _ _ _

theorem physicalCodes_nodup (k t h n : Nat) (R : Requirement) :
    (physicalCodes k t h n R).Nodup :=
  codes_nodup _ _ _ _ _ (fun _ => physicalPairs_nodup _ _ _) (fun _ _ _ => occupiedRoad_nodup _ _)

/-- The right side of the compact physical recurrence, proved directly for
lists of actual physical tails. No cut/restore map or binomial-law assumption
is used by this theorem. -/
theorem physicalCodes_length (k t h n : Nat) (R : Requirement) :
    (physicalCodes k t h n R).length =
      allocate t (fun j => rect k j * original n (k+j) R) h := by
  unfold physicalCodes
  rw [codes_length k t h _ _ (fun H a ha => used_occupancy n H R a ha)]
  simp only [physicalPairs_length]

end FrustratedParking.Counting

#print axioms FrustratedParking.Counting.occupiedRoad_length
#print axioms FrustratedParking.Counting.good_spec
#print axioms FrustratedParking.Counting.physicalPairs_spec
#print axioms FrustratedParking.Counting.physicalPairs_nodup
#print axioms FrustratedParking.Counting.physicalPairs_length
#print axioms FrustratedParking.Counting.used_occupancy
#print axioms FrustratedParking.Counting.physicalCodes_spec
#print axioms FrustratedParking.Counting.physicalCodes_nodup
#print axioms FrustratedParking.Counting.physicalCodes_length
