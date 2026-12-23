import Parking

namespace FrustratedParking.Cut

/-- Canonical descending order means a pair of such lists with the same
members is literally equal. -/
theorem desc_ext {a b : Street} (da : Desc a) (db : Desc b)
    (hm : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  have pd : a.Perm b := (List.perm_ext_iff_of_nodup
    (da.imp Nat.ne_of_gt) (db.imp Nat.ne_of_gt)).mpr hm
  exact pd.eq_of_pairwise (fun a b _ _ ab ba => Nat.le_antisymm ba ab)
    (da.imp Nat.le_of_lt) (db.imp Nat.le_of_lt)

def Bound (c : Nat) (v : Street) := ∀ x ∈ v, x < c
def Pos (v : Street) := ∀ x ∈ v, 0 < x

def suffix (c : Nat) : Street → Street
  | [] => []
  | _::gs => (c+gs.sum) :: suffix c gs

def cutBase (n : Nat) : Street → Nat
  | [] => n
  | r::rs => cutBase r rs

def widths (n : Nat) : Street → Street
  | [] => []
  | r::rs => (n-r)::widths r rs

@[simp] theorem suffix_length (c : Nat) (gs : Street) : (suffix c gs).length = gs.length := by
  induction gs <;> simp_all [suffix]

@[simp] theorem widths_length (n : Nat) (v : Street) : (widths n v).length = v.length := by
  induction v generalizing n <;> simp_all [widths]

theorem suffix_labels (c : Nat) (gs : Street) (p : Pos gs) :
    ∀ x ∈ suffix c gs, c ≤ x ∧ x < c+gs.sum := by
  induction gs with
  | nil => simp [suffix]
  | cons g gs ih =>
    intro x hx
    have hg := p g (by simp)
    rcases List.mem_cons.mp hx with e|h
    · simp [e]; omega
    · have := ih (fun x hx => p x (by simp [hx])) x h
      simp; omega

theorem suffix_desc (c : Nat) (gs : Street) (p : Pos gs) : Desc (suffix c gs) := by
  induction gs with
  | nil => simp [suffix,Desc]
  | cons g gs ih =>
    have pt : Pos gs := fun x hx => p x (by simp [hx])
    exact List.pairwise_cons.mpr ⟨fun x hx => (suffix_labels c gs pt x hx).2,ih pt⟩

theorem suffix_encoding (n : Nat) (v : Street) (d : Desc v) (b : Bound n v) :
    cutBase n v + (widths n v).sum = n ∧
    Pos (widths n v) ∧ suffix (cutBase n v) (widths n v) = v := by
  induction v generalizing n with
  | nil => simp [cutBase,widths,suffix,Pos]
  | cons r rs ih =>
    have br : r < n := b r (by simp)
    have bt : Bound r rs := (List.pairwise_cons.mp d).1
    obtain ⟨h,p,e⟩ := ih r (List.pairwise_cons.mp d).2 bt
    refine ⟨?_,?_,?_⟩
    · simp [cutBase,widths]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with eq|ht
      · omega
      · exact p x ht
    · simp [cutBase,widths,suffix,h,e]

theorem suffix_decoding (c : Nat) (gs : Street) (p : Pos gs) :
    cutBase (c+gs.sum) (suffix c gs) = c ∧ widths (c+gs.sum) (suffix c gs) = gs := by
  induction gs with
  | nil => simp [cutBase,widths,suffix]
  | cons g gs ih =>
    obtain ⟨a,b⟩ := ih (fun x hx => p x (by simp [hx]))
    simp [cutBase,widths,suffix,a,b]
    omega

theorem base_le (n : Nat) (v : Street) (b : Bound n v) (d : Desc v) :
    cutBase n v ≤ n := by
  have h := (suffix_encoding n v d b).1
  omega

theorem cutBase_lower (n M : Nat) (v : Street) (h : M < n)
    (a : Above M v) : M < cutBase n v := by
  induction v generalizing n with
  | nil => exact h
  | cons r rs ih => exact ih r (a r (by simp)) (fun x hx => a x (by simp [hx]))

/-- All remaining labels after the cut are strictly lower than its base. -/
theorem cutBase_tail_bound (n : Nat) (xs ys : Street) (b : Bound n (xs++ys))
    (d : Desc (xs++ys)) : Bound (cutBase n xs) ys := by
  induction xs generalizing n with
  | nil => exact b
  | cons r rs ih =>
    exact ih r (List.pairwise_cons.mp d).1 (List.pairwise_cons.mp d).2

def mergeAt (c : Nat) (v j : Street) : Street :=
  ((List.range c).reverse).filter (fun x => decide (x ∈ v ∨ x ∈ j))

theorem merge_desc (c : Nat) (v j : Street) : Desc (mergeAt c v j) :=
  List.Pairwise.filter _ (List.pairwise_reverse.mpr List.pairwise_lt_range)

@[simp] theorem mem_merge {c : Nat} {v j : Street} {x : Nat} :
    x ∈ mergeAt c v j ↔ x < c ∧ (x ∈ v ∨ x ∈ j) := by simp [mergeAt]

theorem merge_split (c : Nat) (v j : Street) (bv : Bound c v) (bj : Bound c j)
    (d : Desc v) (dj : Desc j) (disj : ∀ x ∈ j, x ∉ v) :
    (mergeAt c v j).length = v.length+j.length := by
  have ndv := d.imp Nat.ne_of_gt
  have ndj := dj.imp Nat.ne_of_gt
  have dp : (v++j).Nodup := List.nodup_append.mpr ⟨ndv,ndj,fun x h y hj e => disj y hj (e ▸ h)⟩
  have p : (mergeAt c v j).Perm (v++j) := (List.perm_ext_iff_of_nodup
    ((merge_desc c v j).imp Nat.ne_of_gt) dp).mpr (fun x => by
      simp only [mem_merge,List.mem_append]
      exact ⟨fun h => h.2,fun h => ⟨h.elim (bv x) (bj x),h⟩⟩)
  simpa using p.length_eq

/-- The length identity underlying the displacement count. -/
theorem partition_length (v ps : Street) :
    (v.filter (fun x => decide (x ∈ ps))).length +
    (v.filter (fun x => decide (x ∉ ps))).length = v.length := by
  induction v with
  | nil => simp
  | cons r rs ih =>
    by_cases h : r ∈ ps <;> simp [h] at ih ⊢ <;> omega

theorem trace_displaced (ps v : Street) (nd : v.Nodup) :
    (trace ps v).1.count false + (v.filter (fun x => decide (x ∈ ps))).length = ps.length := by
  have h := trace_balance ps v nd
  rw [trace_remainders] at h
  have hl := partition_length v ps
  omega

structure Code where
  c : Nat
  tail : Street
  luckyPrefs : Street
  units : Street
  deriving DecidableEq, Repr

/-- A code for one block: a shorter street of size c, its remaining vacancy
labels, exactly the initially vacant requested labels, and the widths of the
right suffix units in right-to-left order. The number of displaced drivers
is block length minus the number of initially vacant distinct requested labels. -/
def Valid (ps : Street) (M : Nat) (a : Code) : Prop :=
  M < a.c ∧ Desc a.tail ∧ Desc a.luckyPrefs ∧ Bound a.c a.tail ∧ Bound a.c a.luckyPrefs ∧
  (∀ x ∈ a.tail, x ∉ ps) ∧ (∀ x ∈ a.luckyPrefs, x ∈ ps) ∧
  Pos a.units ∧ a.units.length + a.luckyPrefs.length = ps.length

def reconstruct (a : Code) : Nat × Street :=
  (a.c + a.units.sum, suffix a.c a.units ++ mergeAt a.c a.tail a.luckyPrefs)

theorem reconstruct_desc (ps : Street) (M : Nat) (a : Code) (v : Valid ps M a) :
    Desc (reconstruct a).2 := by
  rcases v with ⟨_,_,_,_,_,_,_,p,_⟩
  exact List.pairwise_append.mpr ⟨suffix_desc _ _ p,merge_desc _ _ _,fun x hx y hy => by
    have h := (suffix_labels _ _ p x hx).1
    have hy' := (mem_merge.mp hy).1
    omega⟩

theorem reconstruct_bound (ps : Street) (M : Nat) (a : Code) (v : Valid ps M a) :
    Bound (reconstruct a).1 (reconstruct a).2 := by
  rcases v with ⟨_,_,_,_,_,_,_,p,_⟩
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact (suffix_labels _ _ p x h).2
  · have hm := (mem_merge.mp h).1
    change x < a.c+a.units.sum
    omega

theorem reconstructed_lucky_set (ps : Street) (M : Nat) (a : Code) (av : Valid ps M a)
    (hp : Below M ps) :
    (reconstruct a).2.filter (fun x => decide (x ∈ ps)) = a.luckyPrefs := by
  rcases av with ⟨mc,dt,dj,bt,bj,nt,jp,pos,_⟩
  apply desc_ext (List.Pairwise.filter _ (reconstruct_desc ps M a
    ⟨mc,dt,dj,bt,bj,nt,jp,pos,by assumption⟩)) dj
  intro x
  simp only [List.mem_filter,decide_eq_true_eq,reconstruct,List.mem_append,mem_merge]
  constructor
  · rintro ⟨hv,hp'⟩
    rcases hv with hs|hm
    · have h := (suffix_labels _ _ pos x hs).1
      have hh := hp x hp'
      omega
    · rcases hm.2 with ht|hj
      · exact False.elim (nt x ht hp')
      · exact hj
  · intro hj
    exact ⟨Or.inr ⟨bj x hj,Or.inr hj⟩,jp x hj⟩

/-- The physical cut inverse: from a valid code, actual driving of the block
always succeeds and leaves exactly the designated tail street. -/
theorem reconstructed_drives (xs : Street) (M : Nat) (a : Code)
    (av : Valid (xs++[M]) M a) (hp : Below M xs) :
    (drive (xs++[M]) (reconstruct a).2).map Prod.snd = some a.tail := by
  let ps := xs++[M]
  have pb : Below M ps := by intro x hx; simp [ps] at hx; exact hx.elim (hp x) (fun h => h ▸ Nat.le_refl M)
  obtain ⟨mc,dt,dj,bt,bj,nt,jp,pos,len⟩ := av
  have vv : Valid ps M a := ⟨mc,dt,dj,bt,bj,nt,jp,pos,len⟩
  let start := (reconstruct a).2
  let d := (trace ps (low M start)).1.count false
  have ds := reconstruct_desc ps M a vv
  have js := reconstructed_lucky_set ps M a vv pb
  have lj : (low M start).filter (fun x => decide (x ∈ ps)) = a.luckyPrefs := by
    rw [← js]
    simp [low,start,List.filter_filter]
    apply List.filter_congr
    intro x hx
    by_cases h : x ∈ ps <;> simp [h,pb x]
  have ld := trace_displaced ps (low M start) (List.Pairwise.filter _ (ds.imp Nat.ne_of_gt))
  have dl : d = a.units.length := by rw [lj] at ld; dsimp [d,ps] at ld ⊢; omega
  have H : high M start = suffix a.c a.units ++ high M a.tail := by
    apply desc_ext (List.Pairwise.filter _ ds)
      (List.pairwise_append.mpr ⟨suffix_desc _ _ pos,List.Pairwise.filter _ dt,fun x hx y hy => by
        have h := (suffix_labels _ _ pos x hx).1
        have h2 := bt y (List.mem_filter.mp hy).1
        omega⟩)
    intro x
    simp only [reconstruct,List.mem_filter,List.mem_append,mem_merge,decide_eq_true_eq]
    constructor
    · rintro ⟨hs | ⟨_,ht | hj⟩,hx⟩
      · exact Or.inl hs
      · exact Or.inr ⟨ht,hx⟩
      · have := pb x (jp x hj); omega
    · rintro (hs | ⟨ht,hx⟩)
      · have h := (suffix_labels _ _ pos x hs).1
        exact ⟨Or.inl hs,by omega⟩
      · exact ⟨Or.inr ⟨bt x ht,Or.inl ht⟩,hx⟩
  have L : (trace ps (low M start)).2 = low M a.tail := by
    rw [trace_remainders]
    apply desc_ext (List.Pairwise.filter _ (List.Pairwise.filter _ ds)) (List.Pairwise.filter _ dt)
    intro x
    simp only [reconstruct,List.mem_filter,List.mem_append,mem_merge,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hs|⟨_,ht|hj⟩,bx⟩,nx⟩
      · have h := (suffix_labels _ _ pos x hs).1
        omega
      · exact ⟨ht,bx⟩
      · exact False.elim (nx (jp x hj))
    · rintro ⟨ht,bx⟩
      exact ⟨⟨Or.inr ⟨bt x ht,Or.inl ht⟩,bx⟩,nt x ht⟩
  rw [direct_block_canonical xs start M ds hp]
  change (if d ≤ (high M start).length then some ((trace ps (low M start)).1, (high M start).drop d ++ (trace ps (low M start)).2) else none).map Prod.snd = some a.tail
  rw [dl,H,L]
  have le : a.units.length ≤ (suffix a.c a.units ++ high M a.tail).length := by simp
  have dropEq : (suffix a.c a.units ++ high M a.tail).drop a.units.length = high M a.tail := by
    rw [← suffix_length a.c a.units]
    simp
  simp [dropEq,high_low_join M a.tail dt]

def removed (ps : Street) (M : Nat) (v : Street) : Street :=
  (high M v).take ((trace ps (low M v)).1.count false)

def kept (ps : Street) (M : Nat) (v : Street) : Street :=
  (high M v).drop ((trace ps (low M v)).1.count false) ++ low M v

theorem cut_partition (ps : Street) (M : Nat) (v : Street) (vd : Desc v) :
    removed ps M v ++ kept ps M v = v := by
  unfold removed kept
  rw [← List.append_assoc,List.take_append_drop,high_low_join M v vd]

def extract (ps : Street) (M n : Nat) (v : Street) : Code :=
  ⟨cutBase n (removed ps M v),
   (kept ps M v).filter (fun x => decide (x ∉ ps)),
   (kept ps M v).filter (fun x => decide (x ∈ ps)),
   widths n (removed ps M v)⟩

/-- Every successful street admits a valid code that reconstructs it.
The tail and the set of lucky requested positions are recovered by the cut. -/
theorem extract_valid_and_restore (xs : Street) (M n : Nat) (v : Street)
    (hp : Below M xs) (mn : M < n) (vd : Desc v) (vb : Bound n v)
    (success : ∃ w, (drive (xs++[M]) v).map Prod.snd = some w) :
    Valid (xs++[M]) M (extract (xs++[M]) M n v) ∧
    reconstruct (extract (xs++[M]) M n v) = (n,v) := by
  let ps := xs++[M]
  let d := (trace ps (low M v)).1.count false
  let r := removed ps M v
  let k := kept ps M v
  let a := extract ps M n v
  have pb : Below M ps := by intro x hx; simp [ps] at hx; exact hx.elim (hp x) (fun h => h ▸ Nat.le_refl M)
  have hle : d ≤ (high M v).length := by
    obtain ⟨w,hw⟩ := success
    rw [direct_block_canonical xs v M vd hp] at hw
    by_cases h : d ≤ (high M v).length
    · exact h
    · have hn : ¬ (trace (xs++[M]) (low M v)).1.count false ≤ (high M v).length := h
      simp [hn] at hw
  have part : r ++ k = v := cut_partition ps M v vd
  have dd : Desc (r++k) := part ▸ vd
  have bb : Bound n (r++k) := part ▸ vb
  have rd : Desc r := (List.pairwise_append.mp dd).1
  have kd : Desc k := (List.pairwise_append.mp dd).2.1
  have rb : Bound n r := fun x hx => bb x (List.mem_append_left _ hx)
  have kb : Bound (cutBase n r) k := cutBase_tail_bound n r k bb dd
  have ra : Above M r := fun x hx => high_above M v x (List.mem_of_mem_take hx)
  have cb := cutBase_lower n M r mn ra
  obtain ⟨sum,pos,suf⟩ := suffix_encoding n r rd rb
  have jl : a.luckyPrefs = (low M v).filter (fun x => decide (x ∈ ps)) := by
    apply desc_ext (List.Pairwise.filter _ kd) (List.Pairwise.filter _ (List.Pairwise.filter _ vd))
    intro x
    simp only [k,kept,List.mem_filter,List.mem_append,decide_eq_true_eq]
    constructor
    · rintro ⟨h|h,p⟩
      · have ha := high_above M v x (List.mem_of_mem_drop h)
        have hb := pb x p
        omega
      · exact ⟨by simpa [low] using h,p⟩
    · rintro ⟨hl,hp'⟩
      exact ⟨Or.inr (by simpa [low] using hl),hp'⟩
  have hd := trace_displaced ps (low M v) (List.Pairwise.filter _ (vd.imp Nat.ne_of_gt))
  have rlen : r.length = d := by simp [r,removed,d,hle]
  have alen : a.units.length+a.luckyPrefs.length = ps.length := by
    change (widths n r).length + a.luckyPrefs.length = ps.length
    rw [widths_length,rlen,jl]
    exact hd
  refine ⟨⟨cb,List.Pairwise.filter _ kd,List.Pairwise.filter _ kd,
    fun x hx => kb x (List.mem_filter.mp hx).1,
    fun x hx => kb x (List.mem_filter.mp hx).1,
    fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2,
    fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2,pos,alen⟩,?_⟩
  change (cutBase n r + (widths n r).sum, suffix (cutBase n r) (widths n r) ++ mergeAt (cutBase n r) a.tail a.luckyPrefs) = (n,v)
  rw [sum,suf]
  have e : mergeAt (cutBase n r) a.tail a.luckyPrefs = k := by
    apply desc_ext (merge_desc _ _ _) kd
    intro x
    simp only [mem_merge,a,extract,List.mem_filter,decide_eq_true_eq]
    change x < cutBase n r ∧ ((x ∈ k ∧ x ∉ ps) ∨ (x ∈ k ∧ x ∈ ps)) ↔ x ∈ k
    constructor
    · rintro ⟨_,h|h⟩ <;> exact h.1
    · intro h; exact ⟨kb x h,by by_cases e : x ∈ ps <;> simp [h,e]⟩
  rw [e,part]

/-- Reconstructing and re-extracting also returns the identical code, not
merely some code with the same vacancy count. -/
theorem reconstruct_extract (xs : Street) (M : Nat) (a : Code)
    (v : Valid (xs++[M]) M a) (hp : Below M xs) :
    extract (xs++[M]) M (reconstruct a).1 (reconstruct a).2 = a := by
  let ps := xs++[M]
  have pb : Below M ps := by intro x hx; simp [ps] at hx; exact hx.elim (hp x) (fun h => h ▸ Nat.le_refl M)
  obtain ⟨mc,dt,dj,bt,bj,nt,jp,pos,len⟩ := v
  have vv : Valid ps M a := ⟨mc,dt,dj,bt,bj,nt,jp,pos,len⟩
  let start := (reconstruct a).2
  let d := (trace ps (low M start)).1.count false
  have ds := reconstruct_desc ps M a vv
  have js := reconstructed_lucky_set ps M a vv pb
  have lj : (low M start).filter (fun x => decide (x ∈ ps)) = a.luckyPrefs := by
    rw [← js]
    simp [low,start,List.filter_filter]
    apply List.filter_congr
    intro x hx
    by_cases h : x ∈ ps <;> simp [h,pb x]
  have ld := trace_displaced ps (low M start) (List.Pairwise.filter _ (ds.imp Nat.ne_of_gt))
  have dl : d = a.units.length := by rw [lj] at ld; dsimp [d,ps] at ld ⊢; omega
  have hs : high M start = suffix a.c a.units ++ high M a.tail := by
    apply desc_ext (List.Pairwise.filter _ ds)
      (List.pairwise_append.mpr ⟨suffix_desc _ _ pos,List.Pairwise.filter _ dt,fun x hx y hy => by
        have h := (suffix_labels _ _ pos x hx).1
        have h2 := bt y (List.mem_filter.mp hy).1
        omega⟩)
    intro x
    simp only [reconstruct,List.mem_filter,List.mem_append,mem_merge,decide_eq_true_eq]
    constructor
    · rintro ⟨hs | ⟨_,ht | hj⟩,hx⟩
      · exact Or.inl hs
      · exact Or.inr ⟨ht,hx⟩
      · have := pb x (jp x hj); omega
    · rintro (hs | ⟨ht,hx⟩)
      · have h := (suffix_labels _ _ pos x hs).1
        exact ⟨Or.inl hs,by omega⟩
      · exact ⟨Or.inr ⟨bt x ht,Or.inl ht⟩,hx⟩
  have rem : removed ps M start = suffix a.c a.units := by
    change (high M start).take d = _
    rw [dl,hs,← suffix_length a.c a.units]
    exact List.take_left
  have keep : kept ps M start = mergeAt a.c a.tail a.luckyPrefs := by
    have e := cut_partition ps M start ds
    rw [rem] at e
    change suffix a.c a.units ++ kept ps M start = suffix a.c a.units ++ mergeAt a.c a.tail a.luckyPrefs at e
    exact (List.append_right_inj _).mp e
  have tailEq : (kept ps M start).filter (fun x => decide (x ∉ ps)) = a.tail := by
    rw [keep]
    apply desc_ext (List.Pairwise.filter _ (merge_desc _ _ _)) dt
    intro x
    simp only [List.mem_filter,mem_merge,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_,h|h⟩,ne⟩
      · exact h
      · exact False.elim (ne (jp x h))
    · intro h; exact ⟨⟨bt x h,Or.inl h⟩,nt x h⟩
  have jEq : (kept ps M start).filter (fun x => decide (x ∈ ps)) = a.luckyPrefs := by
    rw [keep]
    apply desc_ext (List.Pairwise.filter _ (merge_desc _ _ _)) dj
    intro x
    simp only [List.mem_filter,mem_merge,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_,h|h⟩,he⟩
      · exact False.elim (nt x h he)
      · exact h
    · intro h; exact ⟨⟨bj x h,Or.inr h⟩,jp x h⟩
  obtain ⟨hc,hg⟩ := suffix_decoding a.c a.units pos
  change (⟨cutBase (a.c+a.units.sum) (removed ps M start),
    (kept ps M start).filter (fun x => decide (x ∉ ps)),
    (kept ps M start).filter (fun x => decide (x ∈ ps)),
    widths (a.c+a.units.sum) (removed ps M start)⟩ : Code) = a
  rw [rem,tailEq,jEq,hc,hg]

/-- Actual successful block layouts of arbitrary finite sizes correspond
bijectively to valid cut codes. No cut existence or inverse is assumed. -/
theorem physical_cut_bijection (xs : Street) (M n : Nat) (v : Street)
    (hp : Below M xs) (mn : M < n) (vd : Desc v) (vb : Bound n v) :
    (∃ w, (drive (xs++[M]) v).map Prod.snd = some w) ↔
      ∃ a, Valid (xs++[M]) M a ∧ reconstruct a = (n,v) ∧
        ∀ b, Valid (xs++[M]) M b → reconstruct b = (n,v) → b = a := by
  constructor
  · intro h
    obtain ⟨av,e⟩ := extract_valid_and_restore xs M n v hp mn vd vb h
    refine ⟨extract (xs++[M]) M n v,av,e,?_⟩
    intro b bv be
    have re := reconstruct_extract xs M b bv hp
    rw [be] at re
    exact re.symm
  · rintro ⟨a,av,e,_⟩
    have h := reconstructed_drives xs M a av hp
    rw [e] at h
    exact ⟨a.tail,h⟩

/-- A successful run cannot contain a preference in the removed suffix.
This allows the same tail word, with the same numerical labels, to be used
on the compressed street; it is not merely an equality of vacancy counts. -/
theorem later_preferences_in_prefix {c : Nat} {w ps : Street}
    (bound : Bound c w) (success : ∃ b z, drive ps w = some (b,z)) :
    Bound c ps := by
  intro p hp
  by_cases h : p < c
  · exact h
  · have fail := drive_unavailable ps hp w (fun x hx => by have := bound x hx; omega)
    obtain ⟨b,z,e⟩ := success
    rw [fail] at e
    cases e

theorem note_append (b : Bool) (o : Outcome) (tail : Street) :
    (match note b o with
    | none => none
    | some (bs,v) => (drive tail v).map (fun (cs,w) => (bs++cs,w))) =
    note b (match o with
    | none => none
    | some (bs,v) => (drive tail v).map (fun (cs,w) => (bs++cs,w))) := by
  cases o with
  | none => rfl
  | some q => obtain ⟨bs,v⟩ := q; cases e : drive tail v <;> simp [note,e]

theorem drive_append (ps qs v : Street) :
    drive (ps++qs) v =
    match drive ps v with
    | none => none
    | some (bs,w) => (drive qs w).map (fun (cs,u) => (bs++cs,u)) := by
  induction ps generalizing v with
  | nil => cases h : drive qs v <;> simp [drive,h]
  | cons p ps ih =>
    simp only [List.cons_append,drive]
    cases e : spot p v with
    | none => rfl
    | some q =>
      obtain ⟨b,w⟩ := q
      simp only [ih]
      exact (note_append b (drive ps w) qs).symm

theorem reconstructed_all (xs qs : Street) (M : Nat) (a : Code)
    (av : Valid (xs++[M]) M a) (hp : Below M xs) :
    (∃ bs, drive (xs++[M]++qs) (reconstruct a).2 = some (bs,[])) ↔
      (∃ bs, drive qs a.tail = some (bs,[])) := by
  have dr := reconstructed_drives xs M a av hp
  rw [drive_append]
  cases d : drive (xs ++ [M]) (reconstruct a).2 with
  | none => simp [d] at dr
  | some q =>
    obtain ⟨b,w⟩ := q
    simp [d] at dr
    subst w
    cases e : drive qs a.tail with
    | none => simp [e]
    | some q =>
      obtain ⟨cs,u⟩ := q
      simp [e]

/-- Counts of occupied spots on the source and the compressed tail. The
positive widths include both each displaced car's vacancy and the adjacent
run of old occupied spots. This is the geometric occupancy conservation
law, in addition-only form. -/
theorem occupied_balance (ps : Street) (M : Nat) (a : Code)
    (av : Valid ps M a) :
    ((reconstruct a).1 - (reconstruct a).2.length) + a.luckyPrefs.length + a.units.length
       = (a.c - a.tail.length) + a.units.sum := by
  obtain ⟨mc,dt,dj,bt,bj,nt,jp,pos,len⟩ := av
  have vv : Valid ps M a := ⟨mc,dt,dj,bt,bj,nt,jp,pos,len⟩
  have dis : ∀ x ∈ a.luckyPrefs, x ∉ a.tail := fun x hj ht => nt x ht (jp x hj)
  have merge := merge_split a.c a.tail a.luckyPrefs bt bj dt dj dis
  have length_bound {n : Nat} {v : Street} (d : Desc v) (b : Bound n v) : v.length ≤ n := by
    have nd : v.Nodup := d.imp Nat.ne_of_gt
    have ss : v ⊆ List.range n := by intro x hx; exact List.mem_range.mpr (b x hx)
    simpa using nd.length_le_of_subset ss
  have hb := length_bound (reconstruct_desc ps M a vv) (reconstruct_bound ps M a vv)
  have tb := length_bound dt bt
  simp [reconstruct,merge] at hb ⊢
  omega

/-- The single-car bookkeeping symbols used by the original paper:
required lucky leader, free leader, and follower. -/
inductive Kind where
  | requiredLeader | freeLeader | follower
  deriving DecidableEq, Repr

/-- Independent free coordinate description. A zero free-leader coordinate
means lucky; positive means a displaced leader using a width of that size.
Every follower uses a width one greater than its coordinate. A required
leader has no free coordinate at all. -/
def gDecode : List Kind → Street → Option (List Bool × Street)
  | [], [] => some ([],[])
  | [], _::_ => none
  | .requiredLeader::ks, gs =>
    (gDecode ks gs).map (fun (bs,ws) => (true::bs,ws))
  | .freeLeader::_, [] => none
  | .freeLeader::ks, 0::gs =>
    (gDecode ks gs).map (fun (bs,ws) => (true::bs,ws))
  | .freeLeader::ks, (g+1)::gs =>
    (gDecode ks gs).map (fun (bs,ws) => (false::bs,(g+1)::ws))
  | .follower::_, [] => none
  | .follower::ks, g::gs =>
    (gDecode ks gs).map (fun (bs,ws) => (false::bs,(g+1)::ws))

def gEncode : List Kind → List Bool → Street → Option Street
  | [],[],[] => some []
  | .requiredLeader::ks, true::bs, ws => gEncode ks bs ws
  | .freeLeader::ks, true::bs, ws => (gEncode ks bs ws).map (0::·)
  | .freeLeader::ks, false::bs, (w+1)::ws => (gEncode ks bs ws).map ((w+1)::·)
  | .follower::ks, false::bs, (w+1)::ws => (gEncode ks bs ws).map (w::·)
  | _,_,_ => none

/-- The exact relation a code's lucky flags and positive widths must satisfy. -/
def Fits : List Kind → List Bool → Street → Prop
  | [],[],[] => True
  | .requiredLeader::ks,true::bs,ws => Fits ks bs ws
  | .freeLeader::ks,true::bs,ws => Fits ks bs ws
  | .freeLeader::ks,false::bs,w::ws => 0 < w ∧ Fits ks bs ws
  | .follower::ks,false::bs,w::ws => 0 < w ∧ Fits ks bs ws
  | _,_,_ => False

def freeCount : List Kind → Nat
  | [] => 0
  | .requiredLeader::ks => freeCount ks
  | _::ks => 1+freeCount ks

def leaderCount : List Kind → Nat
  | [] => 0
  | .follower::ks => leaderCount ks
  | _::ks => 1+leaderCount ks

/-- Encode/decode are inverse and characterize the independent coordinates.
The sum identity is what turns h into H-k+sum(g). -/
theorem free_coordinates (ks : List Kind) (bs : List Bool) (ws gs : Street) :
    gDecode ks gs = some (bs,ws) ↔
      gEncode ks bs ws = some gs := by
  induction ks generalizing bs ws gs with
  | nil => cases bs <;> cases ws <;> cases gs <;> simp [gDecode,gEncode]
  | cons k ks ih =>
    cases k <;> cases bs with
    | nil =>
      cases ws <;> cases gs with
      | nil => simp [gDecode,gEncode]
      | cons g gs => cases g <;> simp [gDecode,gEncode]
    | cons b bs =>
      cases b <;> cases ws with
      | nil =>
        cases gs with
        | nil => simp [gDecode,gEncode,← ih]
        | cons g gs => cases g <;> simp [gDecode,gEncode,← ih]
      | cons w ws =>
        cases w <;> cases gs with
        | nil => simp [gDecode,gEncode,← ih]
        | cons g gs => cases g <;> simp [gDecode,gEncode,← ih] <;> grind

@[simp] theorem option_has_map {α β : Type} (o : Option α) (f : α → β) :
    (∃ y, o.map f = some y) ↔ (∃ x, o = some x) := by cases o <;> simp

theorem g_decode_length (ks : List Kind) (gs : Street) :
    (∃ p, gDecode ks gs = some p) ↔ gs.length = freeCount ks := by
  induction ks generalizing gs with
  | nil => cases gs <;> simp [gDecode,freeCount]
  | cons k ks ih =>
    cases k with
    | requiredLeader => simp only [gDecode,freeCount,option_has_map,ih]
    | freeLeader =>
      cases gs with
      | nil => simp [gDecode,freeCount] <;> omega
      | cons g gs => cases g <;> simp only [gDecode,freeCount,option_has_map,ih,List.length_cons] <;> omega
    | follower =>
      cases gs with
      | nil => simp [gDecode,freeCount] <;> omega
      | cons g gs => simp only [gDecode,freeCount,option_has_map,ih,List.length_cons] <;> omega

theorem g_decode_sum (ks : List Kind) (gs : Street) (bs : List Bool) (ws : Street)
    (h : gDecode ks gs = some (bs,ws)) :
    Fits ks bs ws ∧ bs.length = ks.length ∧ bs.count false = ws.length ∧
    gs.sum + bs.count true + ws.length = ws.sum + leaderCount ks := by
  induction ks generalizing gs bs ws with
  | nil => cases gs <;> simp [gDecode] at h
           rcases h with ⟨rfl,rfl⟩
           simp [Fits,leaderCount]
  | cons k ks ih =>
    cases k with
    | requiredLeader =>
      cases e : gDecode ks gs with
      | none => simp [gDecode,e] at h
      | some p =>
        obtain ⟨b,w⟩ := p
        simp [gDecode,e] at h
        rcases h with ⟨rfl,rfl⟩
        obtain ⟨a,l,c,s⟩ := ih gs b w e
        simp [Fits,a,l,c,leaderCount]
        omega
    | freeLeader =>
      cases gs with
      | nil => simp [gDecode] at h
      | cons g gs =>
        cases e : gDecode ks gs with
        | none => cases g <;> simp [gDecode,e] at h
        | some p =>
          obtain ⟨b,w⟩ := p
          obtain ⟨a,l,c,s⟩ := ih gs b w e
          cases g with
          | zero =>
            simp [gDecode,e] at h
            rcases h with ⟨rfl,rfl⟩
            simp [Fits,a,l,c,leaderCount]
            omega
          | succ g =>
            simp [gDecode,e] at h
            rcases h with ⟨rfl,rfl⟩
            simp [Fits,a,l,c,leaderCount]
            omega
    | follower =>
      cases gs with
      | nil => simp [gDecode] at h
      | cons g gs =>
        cases e : gDecode ks gs with
        | none => simp [gDecode,e] at h
        | some p =>
          obtain ⟨b,w⟩ := p
          obtain ⟨a,l,c,s⟩ := ih gs b w e
          simp [gDecode,e] at h
          rcases h with ⟨rfl,rfl⟩
          simp [Fits,a,l,c,leaderCount]
          omega

theorem g_encode_total (ks : List Kind) (bs : List Bool) (ws : Street) :
    (∃ gs, gEncode ks bs ws = some gs) ↔ Fits ks bs ws := by
  induction ks generalizing bs ws with
  | nil => cases bs <;> cases ws <;> simp [Fits,gEncode]
  | cons k ks ih =>
    cases k <;> cases bs with
    | nil => simp [Fits,gEncode]
    | cons b bs =>
      cases b <;> cases ws with
      | nil => simp only [Fits,gEncode,option_has_map,ih] <;> simp
      | cons w ws => cases w <;> simp only [Fits,gEncode,option_has_map,ih] <;> simp

/-- The exact occupancy equation of the manuscript's g-coordinates, with
the nonnegative prefix excess retained instead of a truncated subtraction.
If the word's lucky vector has one bit per lucky requested position,
and there are k leaders, then original h+k=H+sum(g). -/
theorem g_occupancy (ps : Street) (M : Nat) (a : Code)
    (av : Valid ps M a) (ks : List Kind) (bs : List Bool) (gs : Street)
    (h : gDecode ks gs = some (bs,a.units))
    (luckCount : bs.count true = a.luckyPrefs.length) :
    ((reconstruct a).1 - (reconstruct a).2.length) + leaderCount ks =
      (a.c - a.tail.length) + gs.sum := by
  have occ := occupied_balance ps M a av
  have e := (g_decode_sum ks gs bs a.units h).2.2.2
  rw [luckCount] at e
  omega

theorem trace_length (ps v : Street) : (trace ps v).1.length = ps.length := by
  induction ps generalizing v <;> simp_all [trace]

theorem bool_count_split (bs : List Bool) : bs.count true + bs.count false = bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih => cases b <;> simp <;> omega

/-- Actual lucky count is the number of initially vacant distinct preference
labels, rather than a supplied assumption about the flags. -/
theorem trace_lucky_count (ps v : Street) (nd : v.Nodup) :
    (trace ps v).1.count true = (v.filter (fun x => decide (x ∈ ps))).length := by
  have h := bool_count_split (trace ps v).1
  have hl := trace_length ps v
  have d := trace_displaced ps v nd
  omega

theorem block_code_flags (xs : Street) (M : Nat) (a : Code)
    (av : Valid (xs++[M]) M a) (hp : Below M xs) :
    let ps := xs++[M]
    let bs := (trace ps (low M (reconstruct a).2)).1
    bs.count true = a.luckyPrefs.length ∧ bs.count false = a.units.length := by
  let ps := xs++[M]
  let start := (reconstruct a).2
  let bs := (trace ps (low M start)).1
  have pb : Below M ps := by intro x hx; simp [ps] at hx; exact hx.elim (hp x) (fun h => h ▸ Nat.le_refl M)
  have ds := reconstruct_desc ps M a av
  have js := reconstructed_lucky_set ps M a av pb
  have lj : (low M start).filter (fun x => decide (x ∈ ps)) = a.luckyPrefs := by
    rw [← js]
    simp [low,start,List.filter_filter]
    apply List.filter_congr
    intro x hx
    by_cases h : x ∈ ps <;> simp [h,pb x]
  have nd : (low M start).Nodup := List.Pairwise.filter _ (ds.imp Nat.ne_of_gt)
  have lc := trace_lucky_count ps (low M start) nd
  have dc := trace_displaced ps (low M start) nd
  dsimp only [bs] at *
  rw [lj] at lc dc
  refine ⟨lc,?_⟩
  have hl : a.units.length+a.luckyPrefs.length = ps.length := av.2.2.2.2.2.2.2.2
  change (trace ps (low M start)).1.count false = a.units.length
  omega

/-- An arbitrary block's possible successful lucky histories, independently
of the suffix widths. Required leaders must be lucky; followers cannot be.
Free leaders have either status. -/
def compatible : List Kind → List Bool → Prop
  | [],[] => True
  | .requiredLeader::ks,true::bs => compatible ks bs
  | .freeLeader::ks,_::bs => compatible ks bs
  | .follower::ks,false::bs => compatible ks bs
  | _,_ => False

theorem fits_of_compatible (ks : List Kind) (bs : List Bool) (ws : Street)
    (h : compatible ks bs) (p : Pos ws) (len : ws.length = bs.count false) :
    Fits ks bs ws := by
  induction ks generalizing bs ws with
  | nil =>
    cases bs with
    | nil => simp at len; subst ws; simp [Fits]
    | cons b bs => simp [compatible] at h
  | cons k ks ih =>
    cases bs with
    | nil => cases k <;> simp [compatible] at h
    | cons b bs =>
      cases k <;> cases b
      all_goals simp [compatible] at h
      all_goals try exact ih bs ws h p (by simpa using len)
      all_goals cases ws with
      | nil => simp at len
      | cons w ws =>
        refine ⟨p w (by simp),ih bs ws h (fun x hx => p x (by simp [hx])) ?_⟩
        simp at len
        omega

/-- Once the first-occurrence/lucky constraints of the monotone block have
been expressed by compatible leader kinds, every physical cut has exactly
one free g-code and the manuscript's occupancy equation follows. -/
theorem physical_g_coordinates (xs : Street) (M : Nat) (a : Code)
    (av : Valid (xs++[M]) M a) (hp : Below M xs) (ks : List Kind)
    (h : compatible ks (trace (xs++[M]) (low M (reconstruct a).2)).1) :
    ∃ gs, gDecode ks gs = some ((trace (xs++[M]) (low M (reconstruct a).2)).1,a.units) ∧
      gs.length = freeCount ks ∧
      ((reconstruct a).1 - (reconstruct a).2.length) + leaderCount ks =
        (a.c - a.tail.length) + gs.sum ∧
      ∀ other, gDecode ks other = some ((trace (xs++[M]) (low M (reconstruct a).2)).1,a.units) → other = gs := by
  let bs := (trace (xs++[M]) (low M (reconstruct a).2)).1
  obtain ⟨htrue,hfalse⟩ := block_code_flags xs M a av hp
  have fit := fits_of_compatible ks bs a.units h av.2.2.2.2.2.2.2.1 hfalse.symm
  obtain ⟨gs,enc⟩ := (g_encode_total ks bs a.units).mpr fit
  have dec := (free_coordinates ks bs a.units gs).mpr enc
  refine ⟨gs,dec,(g_decode_length ks gs).mp ⟨_,dec⟩,g_occupancy _ M a av ks bs gs dec htrue,?_⟩
  intro other h
  have eq := (free_coordinates ks bs a.units other).mp h
  rw [enc] at eq
  exact (Option.some.inj eq).symm

/-- Select the requested labels whose driver is marked lucky. -/
def selected : Street → List Bool → Street
  | p::ps, b::bs => if b then p :: selected ps bs else selected ps bs
  | _,_ => []

/-- Exactly the first-occurrence restriction: a label already requested
may never appear among the later selected (lucky) labels. -/
def Legal : Street → List Bool → Prop
  | [],[] => True
  | p::ps,_::bs => p ∉ selected ps bs ∧ Legal ps bs
  | _,_ => False

theorem selected_subset (ps : Street) (bs : List Bool) : selected ps bs ⊆ ps := by
  induction ps generalizing bs with
  | nil => cases bs <;> simp [selected]
  | cons p ps ih =>
    cases bs with
    | nil => simp [selected]
    | cons b bs =>
      intro x h
      cases b <;> simp only [selected,Bool.false_eq_true,ite_false,ite_true,List.mem_cons] at h ⊢
      · exact Or.inr (ih bs h)
      · rcases h with e|h
        · exact Or.inl e
        · exact Or.inr (ih bs h)

theorem selected_properties (ps : Street) (bs : List Bool) (h : Legal ps bs) :
    ps.length = bs.length ∧ (selected ps bs).Nodup ∧ (selected ps bs).length = bs.count true := by
  induction ps generalizing bs with
  | nil => cases bs <;> simp_all [Legal,selected]
  | cons p ps ih =>
    cases bs with
    | nil => simp [Legal] at h
    | cons b bs =>
      obtain ⟨hn,ht⟩ := h
      obtain ⟨hl,nd,ct⟩ := ih bs ht
      cases b <;> simp [selected,hl,nd,hn,ct]

theorem trace_from_selected (ps : Street) (bs : List Bool) (v : Street)
    (h : Legal ps bs)
    (hm : ∀ p ∈ ps, p ∈ v ↔ p ∈ selected ps bs) :
    (trace ps v).1 = bs := by
  induction ps generalizing bs v with
  | nil => cases bs <;> simp_all [Legal,trace]
  | cons p ps ih =>
    cases bs with
    | nil => simp [Legal] at h
    | cons b bs =>
      obtain ⟨no,legal⟩ := h
      have hp := hm p (by simp)
      have eq : decide (p ∈ v) = b := by
        cases b <;> simp_all [selected]
      have recEq : (trace ps (remove p v)).1 = bs := by
        apply ih bs (remove p v) legal
        intro x hx
        have e := hm x (by simp [hx])
        rw [mem_remove,e]
        cases b <;> simp [selected]
        · exact fun h => fun he => no (he ▸ h)
        · constructor
          · rintro ⟨h|h,hn⟩
            · exact False.elim (hn h)
            · exact h
          · intro h; exact ⟨Or.inr h,fun e => no (e ▸ h)⟩
      change decide (p ∈ v) :: (trace ps (remove p v)).1 = b::bs
      rw [eq,recEq]

theorem fits_positive (ks : List Kind) (bs : List Bool) (ws : Street) (h : Fits ks bs ws) :
    Pos ws := by
  induction ks generalizing bs ws with
  | nil => cases bs <;> cases ws <;> simp_all [Fits,Pos]
  | cons k ks ih =>
    cases bs with
    | nil => cases k <;> simp [Fits] at h
    | cons b bs =>
      cases k <;> cases b
      all_goals try exact ih bs ws h
      all_goals cases ws with
      | nil => simp [Fits] at h
      | cons w ws =>
        simp only [Fits] at h
        all_goals try contradiction
        all_goals intro x hx
        all_goals rcases List.mem_cons.mp hx with e | hx
        all_goals first | exact e ▸ h.1 | exact ih bs ws h.2 x hx

/-- Conversely, from the original paper's free g coordinates and chosen
preference labels (with valid first-occurrence flags), construct the
physical street and recover exactly the prescribed lucky vector.
Together with physical_cut_bijection and physical_g_coordinates this
makes the inverse explicit on both geometric and free-coordinate data. -/
theorem free_coords_restore (xs : Street) (M c : Nat) (w : Street)
    (hp : Below M xs) (mc : M < c) (wd : Desc w) (wb : Bound c w)
    (no : ∀ x ∈ w, x ∉ xs++[M]) (ks : List Kind) (gs : Street)
    (bs : List Bool) (units : Street)
    (g : gDecode ks gs = some (bs,units))
    (legal : Legal (xs++[M]) bs) :
    let ps := xs++[M]
    let j := ((List.range c).reverse).filter (fun x => decide (x ∈ selected ps bs))
    let a : Code := ⟨c,w,j,units⟩
    Valid ps M a ∧
      drive ps (reconstruct a).2 = some (bs,w) ∧
      extract ps M (reconstruct a).1 (reconstruct a).2 = a := by
  let ps := xs++[M]
  let j := ((List.range c).reverse).filter (fun x => decide (x ∈ selected ps bs))
  let a : Code := ⟨c,w,j,units⟩
  have pb : Below M ps := by intro x hx; simp [ps] at hx; exact hx.elim (hp x) (fun h => h ▸ Nat.le_refl M)
  have jd : Desc j := List.Pairwise.filter _ (List.pairwise_reverse.mpr List.pairwise_lt_range)
  have jm : ∀ x, x ∈ j ↔ x ∈ selected ps bs := by
    intro x
    simp only [j,List.mem_filter,List.mem_reverse,List.mem_range,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨by have := pb x (selected_subset ps bs h); omega,h⟩⟩
  obtain ⟨hl,nd,jl⟩ := selected_properties ps bs legal
  have eq : j.length = bs.count true := by
    have p : j.Perm (selected ps bs) := (List.perm_ext_iff_of_nodup (jd.imp Nat.ne_of_gt) nd).mpr jm
    rw [p.length_eq,jl]
  obtain ⟨fit,bl,fl,bal⟩ := g_decode_sum ks gs bs units g
  have split := bool_count_split bs
  have av : Valid ps M a := ⟨mc,wd,jd,wb,
    fun x hx => by change x < c; have := pb x (selected_subset ps bs ((jm x).mp hx)); omega,
    no,fun x hx => selected_subset ps bs ((jm x).mp hx),
    fits_positive ks bs units fit,by change units.length+j.length = ps.length; omega⟩
  have js := reconstructed_lucky_set ps M a av pb
  have ds := reconstruct_desc ps M a av
  have traceEq : (trace ps (low M (reconstruct a).2)).1 = bs := by
    apply trace_from_selected ps bs _ legal
    intro p h
    have he : p ∈ (reconstruct a).2.filter (fun x => decide (x ∈ ps)) ↔ p ∈ selected ps bs := by
      rw [js]; exact jm p
    simpa [low,h,pb p h] using he
  have hdrive := reconstructed_drives xs M a av hp
  have full : drive ps (reconstruct a).2 = some (bs,w) := by
    rw [direct_block_canonical xs (reconstruct a).2 M ds hp] at hdrive ⊢
    dsimp only at hdrive ⊢
    change (if (trace ps (low M (reconstruct a).2)).1.count false ≤ (high M (reconstruct a).2).length then some ((trace ps (low M (reconstruct a).2)).1, (high M (reconstruct a).2).drop ((trace ps (low M (reconstruct a).2)).1.count false) ++ (trace ps (low M (reconstruct a).2)).2) else none : Outcome).map Prod.snd = some w at hdrive
    change (if (trace ps (low M (reconstruct a).2)).1.count false ≤ (high M (reconstruct a).2).length then some ((trace ps (low M (reconstruct a).2)).1, (high M (reconstruct a).2).drop ((trace ps (low M (reconstruct a).2)).1.count false) ++ (trace ps (low M (reconstruct a).2)).2) else none : Outcome) = some (bs,w)
    rw [traceEq] at hdrive ⊢
    by_cases h : bs.count false ≤ (high M (reconstruct a).2).length <;> simp_all
  exact ⟨av,full,reconstruct_extract xs M a av hp⟩

structure Group where
  required : Bool
  followers : Nat
  deriving DecidableEq, Repr

def groupPrefs : List Group → Street → Street
  | g::gs,p::ps => List.replicate (g.followers+1) p ++ groupPrefs gs ps
  | _,_ => []

def groupKinds : List Group → List Kind
  | [] => []
  | g::gs => (if g.required then .requiredLeader else .freeLeader) ::
      (List.replicate g.followers .follower ++ groupKinds gs)

theorem compatible_decoded (ks : List Kind) (bs : List Bool) (ws : Street) (h : Fits ks bs ws) :
    compatible ks bs := by
  induction ks generalizing bs ws with
  | nil => cases bs <;> cases ws <;> simp_all [Fits,compatible]
  | cons k ks ih =>
    cases bs with
    | nil => cases k <;> simp [Fits] at h
    | cons b bs =>
      cases k <;> cases b
      all_goals simp only [compatible]
      all_goals try contradiction
      all_goals try exact ih _ _ h
      all_goals cases ws with
      | nil => simp [Fits] at h
      | cons w ws => exact ih _ _ h.2

theorem follower_strip (n : Nat) (ks : List Kind) (bs : List Bool)
    (h : compatible (List.replicate n .follower ++ ks) bs) :
    ∃ tail, bs = List.replicate n false ++ tail ∧ compatible ks tail := by
  induction n generalizing bs with
  | zero => exact ⟨bs,by simp,h⟩
  | succ n ih =>
    cases bs with
    | nil => simp [List.replicate_succ,compatible] at h
    | cons b bs =>
      cases b with
      | false =>
        simp only [List.replicate_succ,List.cons_append,compatible] at h
        obtain ⟨tail,e,ht⟩ := ih bs h
        exact ⟨tail,by simp [List.replicate_succ,e],ht⟩
      | true => simp [List.replicate_succ,compatible] at h

theorem selected_followers (n : Nat) (p : Nat) (ps : Street) (bs : List Bool) :
    selected (List.replicate n p ++ ps) (List.replicate n false ++ bs) = selected ps bs := by
  induction n <;> simp_all [List.replicate_succ,selected]

theorem legal_followers (n : Nat) (p : Nat) (ps : Street) (bs : List Bool)
    (no : p ∉ selected ps bs) (h : Legal ps bs) :
    Legal (List.replicate n p ++ ps) (List.replicate n false ++ bs) := by
  induction n <;> simp_all [List.replicate_succ,Legal,selected_followers]

theorem groupPrefs_subset (groups : List Group) (labels : Street) :
    groupPrefs groups labels ⊆ labels := by
  induction groups generalizing labels with
  | nil => simp [groupPrefs]
  | cons g gs ih =>
    cases labels with
    | nil => simp [groupPrefs]
    | cons p ps =>
      intro x hx
      rcases List.mem_append.mp hx with hr|ht
      · simp at hr; simp [hr]
      · exact List.mem_cons_of_mem _ (ih ps ht)

theorem groupPrefs_inj (groups : List Group) (as bs : Street)
    (la : as.length = groups.length) (lb : bs.length = groups.length)
    (e : groupPrefs groups as = groupPrefs groups bs) : as = bs := by
  induction groups generalizing as bs with
  | nil => simp at la lb; simp [la,lb]
  | cons g gs ih =>
    cases as with
    | nil => simp at la
    | cons a as =>
      cases bs with
      | nil => simp at lb
      | cons b bs =>
        simp only [groupPrefs,List.replicate_succ,List.cons_append,List.cons.injEq] at e
        obtain ⟨rfl,eq⟩ := e
        have he := (List.append_right_inj _).mp eq
        simp at la lb
        rw [ih as bs la lb he]

theorem groupKinds_leaders (groups : List Group) : leaderCount (groupKinds groups) = groups.length := by
  have aux (n : Nat) (ks : List Kind) : leaderCount (List.replicate n .follower ++ ks) = leaderCount ks := by
    induction n <;> simp_all [List.replicate_succ,leaderCount]
  induction groups with
  | nil => rfl
  | cons g gs ih => by_cases h : g.required = true <;> simp [groupKinds,h,leaderCount,aux,ih] <;> omega

theorem groupKinds_free (groups : List Group) :
    freeCount (groupKinds groups) =
      (groups.map (fun g => g.followers + if g.required then 0 else 1)).sum := by
  have aux (n : Nat) (ks : List Kind) : freeCount (List.replicate n .follower ++ ks) = n + freeCount ks := by
    induction n <;> simp_all [List.replicate_succ,freeCount] <;> omega
  induction groups with
  | nil => rfl
  | cons g gs ih => by_cases h : g.required = true <;> simp [groupKinds,h,freeCount,aux,ih] <;> omega

/-- For fixed group multiplicities, arbitrary permissible g-vector choices
automatically produce legal first-occurrence flags whenever the selected
leader labels are distinct. No independent legality hypothesis is needed. -/
theorem group_legal (groups : List Group) (labels : Street) (bs : List Bool)
    (d : labels.Nodup) (len : labels.length = groups.length)
    (h : compatible (groupKinds groups) bs) : Legal (groupPrefs groups labels) bs := by
  induction groups generalizing labels bs with
  | nil =>
    simp at len
    cases bs <;> simp_all [groupKinds,compatible,groupPrefs,Legal]
  | cons g gs ih =>
    cases labels with
    | nil => simp at len
    | cons p ps =>
      obtain ⟨np,nd⟩ := List.nodup_cons.mp d
      have lt : ps.length = gs.length := by simpa using len
      cases bs with
      | nil => by_cases hr : g.required = true <;> simp [groupKinds,hr,compatible] at h
      | cons b bs =>
        have ht : compatible (List.replicate g.followers .follower ++ groupKinds gs) bs := by
          by_cases hr : g.required = true <;> cases b <;> simp_all [groupKinds,compatible]
        obtain ⟨tail,rfl,ct⟩ := follower_strip g.followers (groupKinds gs) bs ht
        have legal := ih ps tail nd lt ct
        have no : p ∉ selected (groupPrefs gs ps) tail :=
          fun hx => np (groupPrefs_subset gs ps (selected_subset _ _ hx))
        change Legal (List.replicate (g.followers+1) p ++ groupPrefs gs ps) (b :: (List.replicate g.followers false ++ tail))
        simp only [List.replicate_succ,List.cons_append,Legal,selected_followers]
        exact ⟨no,legal_followers _ _ _ _ no legal⟩

theorem labels_in_groupPrefs (groups : List Group) (labels : Street)
    (len : labels.length = groups.length) : labels ⊆ groupPrefs groups labels := by
  induction groups generalizing labels with
  | nil => simp at len; simp [len]
  | cons g gs ih =>
    cases labels with
    | nil => simp
    | cons p ps =>
      have lt : ps.length = gs.length := by simpa using len
      intro x hx
      rcases List.mem_cons.mp hx with e|h
      · simp [groupPrefs,e,List.replicate_succ]
      · exact List.mem_append_right _ (ih ps lt h)

/-- The chosen labels in a cut are genuinely occupied tail spots within
the retained street. A fixed group word selects exactly k distinct such
labels; it never selects a future vacancy or a removed-suffix label. -/
theorem group_selection_at_cut (xs : Street) (M : Nat) (a : Code)
    (av : Valid (xs++[M]) M a) (hp : Below M xs)
    (groups : List Group) (labels : Street) (len : labels.length = groups.length)
    (eq : groupPrefs groups labels = xs++[M]) :
    ∀ p ∈ labels, p < a.c ∧ p ∉ a.tail := by
  intro p h
  have pw := labels_in_groupPrefs groups labels len h
  rw [eq] at pw
  have pb : p ≤ M := by
    simp only [List.mem_append,List.mem_singleton] at pw
    exact pw.elim (hp p) (fun h => h ▸ Nat.le_refl M)
  exact ⟨Nat.lt_of_le_of_lt pb av.1,fun hv => av.2.2.2.2.2.1 p hv pw⟩

theorem group_free_restore (groups : List Group) (labels xs : Street) (M c : Nat) (w : Street)
    (len : labels.length = groups.length) (nd : labels.Nodup)
    (eq : groupPrefs groups labels = xs++[M])
    (hp : Below M xs) (mc : M < c) (wd : Desc w) (wb : Bound c w)
    (occupied : ∀ x ∈ labels, x ∉ w) (gs : Street)
    (glen : gs.length = freeCount (groupKinds groups)) :
    ∃ bs units a, gDecode (groupKinds groups) gs = some (bs,units) ∧
      a.c = c ∧ a.tail = w ∧ a.units = units ∧
      Valid (xs++[M]) M a ∧
      drive (xs++[M]) (reconstruct a).2 = some (bs,w) ∧
      extract (xs++[M]) M (reconstruct a).1 (reconstruct a).2 = a ∧
      ((reconstruct a).1 - (reconstruct a).2.length) + groups.length =
        (c - w.length) + gs.sum := by
  obtain ⟨q,g⟩ := (g_decode_length (groupKinds groups) gs).mpr glen
  obtain ⟨bs,units⟩ := q
  have legal := group_legal groups labels bs nd len (compatible_decoded _ _ _ (g_decode_sum _ _ _ _ g).1)
  rw [eq] at legal
  have no : ∀ x ∈ w, x ∉ xs++[M] := by
    intro x hw hx
    rw [← eq] at hx
    exact occupied x (groupPrefs_subset groups labels hx) hw
  obtain ⟨av,run,ex⟩ := free_coords_restore xs M c w hp mc wd wb no _ gs bs units g legal
  let a : Code := ⟨c,w,((List.range c).reverse).filter (fun x => decide (x ∈ selected (xs++[M]) bs)),units⟩
  have av' : Valid (xs++[M]) M a := av
  refine ⟨bs,units,a,g,rfl,rfl,rfl,av',run,ex,?_⟩
  obtain ⟨_,ndj,ct⟩ := selected_properties _ _ legal
  have jm : ∀ x, x ∈ a.luckyPrefs ↔ x ∈ selected (xs++[M]) bs := by
    intro x
    simp [a]
    intro h
    have hx := selected_subset _ _ h
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with hx|rfl
    · exact Nat.lt_of_le_of_lt (hp x hx) mc
    · exact mc
  have jp := (List.perm_ext_iff_of_nodup (av'.2.2.1.imp Nat.ne_of_gt) ndj).mpr jm
  have l : bs.count true = a.luckyPrefs.length := by rw [jp.length_eq,ct]
  have h := g_occupancy _ M a av' _ bs gs g l
  rw [groupKinds_leaders] at h
  exact h

end FrustratedParking.Cut

#print axioms FrustratedParking.Cut.physical_cut_bijection
#print axioms FrustratedParking.Cut.reconstructed_all
#print axioms FrustratedParking.Cut.physical_g_coordinates
#print axioms FrustratedParking.Cut.group_free_restore
#print axioms FrustratedParking.Cut.group_selection_at_cut

