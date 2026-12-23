import Cut
import PhysicalCounting

/-! Concrete street geometry, vacancy balance, and terminal maxima of the
grouped blocks used in the physical cut. No compact counting assumption. -/
namespace FrustratedParking.Geometry

open Cut Counting

theorem road_desc (N : Nat) : Desc (road N) :=
  List.pairwise_reverse.mpr List.pairwise_lt_range

/-- On strictly descending lists, literal membership inclusion suffices to
obtain inclusion as an order-preserving sublist. -/
theorem desc_sublist_of_subset {s v : Street} (ds : Desc s) (dv : Desc v)
    (incl : s ⊆ v) : s.Sublist v := by
  have eq : s = v.filter (fun x => decide (x ∈ s)) :=
    desc_ext ds (List.Pairwise.filter _ dv) (fun x => by
      simp only [List.mem_filter,decide_eq_true_eq]
      exact ⟨fun h => ⟨incl h,h⟩,And.right⟩)
  rw [eq]
  exact List.filter_sublist

theorem sublist_road_iff (N : Nat) (v : Street) :
    v.Sublist (road N) ↔ Desc v ∧ Bound N v := by
  constructor
  · intro h
    exact ⟨(road_desc _).sublist h,fun x hx => by simpa [road] using h.subset hx⟩
  · rintro ⟨d,b⟩
    apply desc_sublist_of_subset d (road_desc _)
    intro x hx
    simpa [road] using b x hx

theorem occupiedRoad_desc (N : Nat) (v : Street) : Desc (occupiedRoad N v) :=
  List.Pairwise.filter _ (road_desc _)

theorem occupied_sublist_iff (N : Nat) (sel v : Street) :
    sel.Sublist (occupiedRoad N v) ↔ Desc sel ∧ ∀ x ∈ sel, x < N ∧ x ∉ v := by
  constructor
  · intro h
    exact ⟨(occupiedRoad_desc _ _).sublist h,fun x hx => (occupiedRoad_spec _ _ _).mp (h.subset hx)⟩
  · rintro ⟨d,b⟩
    exact desc_sublist_of_subset d (occupiedRoad_desc _ _) (fun x hx => (occupiedRoad_spec _ _ _).mpr (b x hx))

theorem spot_length {p : Nat} {v w : Street} {b : Bool}
    (d : Desc v) (e : spot p v = some (b,w)) : v.length = w.length + 1 := by
  by_cases m : p ∈ v
  · simp [spot,m] at e
    obtain ⟨_,rfl⟩ := e
    exact (remove_hit_length p v (d.imp Nat.ne_of_gt) m).symm
  · cases v with
    | nil => simp [spot] at e
    | cons q v =>
      by_cases h : p < q
      · simp [spot,m,h] at e
        obtain ⟨_,rfl⟩ := e
        rfl
      · simp [spot,m,h] at e

/-- Each successful car removes exactly one vacancy. -/
theorem drive_length {ps v : Street} {bs : List Bool} {w : Street}
    (d : Desc v) (e : drive ps v = some (bs,w)) :
    v.length = ps.length + w.length := by
  induction ps generalizing v bs w with
  | nil => simp [drive] at e; simp [e.2]
  | cons p ps ih =>
    cases h : spot p v with
    | none => simp [drive,h] at e
    | some q =>
      obtain ⟨b,u⟩ := q
      cases f : drive ps u with
      | none => simp [drive,h,f,note] at e
      | some out =>
        obtain ⟨t,r⟩ := out
        simp [drive,h,note,f] at e
        obtain ⟨_,rfl⟩ := e
        have l := spot_length d h
        have y := ih (spot_preserves_desc d h) f
        simp; omega

/-- Number of cars, counting each leader and all its consecutive followers. -/
def groupLen (gs : List Group) : Nat := (gs.map (fun g => g.followers+1)).sum

theorem groupPrefs_length (gs : List Group) (labels : Street)
    (len : labels.length = gs.length) : (groupPrefs gs labels).length = groupLen gs := by
  induction gs generalizing labels with
  | nil => simp [groupPrefs,groupLen]
  | cons g gs ih =>
    cases labels with
    | nil => simp at len
    | cons p labels =>
      have h : labels.length = gs.length := by simpa using len
      simp [groupPrefs,groupLen] at ih ⊢
      rw [ih labels h]

theorem groupKinds_length (gs : List Group) : (groupKinds gs).length = groupLen gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [groupKinds,groupLen] at ih ⊢; omega

theorem groupLen_pos (gs : List Group) (gne : gs ≠ []) : 0 < groupLen gs := by
  cases gs with
  | nil => contradiction
  | cons g gs => simp [groupLen]; omega

theorem groupPrefs_ordered (gs : List Group) (labels : Street)
    (asc : labels.Pairwise (· < ·)) :
    (groupPrefs gs labels).Pairwise (· ≤ ·) := by
  induction gs generalizing labels with
  | nil => simp [groupPrefs]
  | cons g gs ih =>
    cases labels with
    | nil => simp [groupPrefs]
    | cons p labels =>
      have ⟨sm,tail⟩ := List.pairwise_cons.mp asc
      apply List.pairwise_append.mpr
      refine ⟨by simp,ih labels tail,?_⟩
      intro a h b hb
      have ap : a=p := by simpa using h
      exact ap ▸ Nat.le_of_lt (sm b (groupPrefs_subset gs labels hb))

/-- Every nonempty block expanded from increasing leader labels ends at a
weak maximum. The terminal maximum is itself a leader label, so any bound
on the selected labels also bounds the terminal preference. -/
theorem groupPrefs_terminal (gs : List Group) (labels : Street) (gne : gs ≠ [])
    (asc : labels.Pairwise (· < ·)) (len : labels.length = gs.length) :
    ∃ xs M, groupPrefs gs labels = xs++[M] ∧ Below M xs ∧ M ∈ labels ∧ Below M labels := by
  let ps := groupPrefs gs labels
  have pos := groupLen_pos gs gne
  have size := groupPrefs_length gs labels len
  have ne : ps ≠ [] := by intro eq; change groupPrefs gs labels = [] at eq; simp [eq] at size; omega
  let M := ps.getLast ne
  have eq : ps.dropLast ++ [M] = ps := List.dropLast_concat_getLast ne
  have sorted : (ps.dropLast ++ [M]).Pairwise (· ≤ ·) := by rw [eq]; exact groupPrefs_ordered gs labels asc
  have low : Below M ps.dropLast := fun x hx => (List.pairwise_append.mp sorted).2.2 x hx M (by simp)
  have hm : M ∈ ps := List.getLast_mem ne
  have bound : Below M ps := by
    intro x hx
    rw [← eq] at hx
    rcases List.mem_append.mp hx with h|h
    · exact low x h
    · have e := List.mem_singleton.mp h; omega
  exact ⟨ps.dropLast,M,eq.symm,low,groupPrefs_subset gs labels hm,
    fun x hx => bound x (labels_in_groupPrefs gs labels len hx)⟩

end FrustratedParking.Geometry

#print axioms FrustratedParking.Geometry.desc_sublist_of_subset
#print axioms FrustratedParking.Geometry.sublist_road_iff
#print axioms FrustratedParking.Geometry.occupied_sublist_iff
#print axioms FrustratedParking.Geometry.drive_length
#print axioms FrustratedParking.Geometry.groupPrefs_length
#print axioms FrustratedParking.Geometry.groupKinds_length
#print axioms FrustratedParking.Geometry.groupPrefs_ordered
#print axioms FrustratedParking.Geometry.groupPrefs_terminal
