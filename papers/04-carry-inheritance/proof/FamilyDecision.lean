import NumeralLink

namespace CarryInheritance.Recognition

theorem reach_iff_result {k G m : Nat} {b : Int} (hk : 0<k) (hm : 0<m) (hb : 0<b)
    (pol : Bool) (s : S k m) :
    CanReach (fun s t => edge G b s t=true) (fun s => terminal G b pol s=true) s ↔
      ∃ w, Result G b pol s w := by
  constructor
  · intro path
    induction path with
    | stop goal =>
      obtain ⟨x,h⟩ := (terminal_iff hk hm).mp goal
      exact ⟨stopWord x,h⟩
    | @step s t st _ ih =>
      obtain ⟨w,uw,lw⟩ := ih
      cases t with
      | none => contradiction
      | some pair =>
        obtain ⟨⟨p,q⟩,lc⟩ := pair
        change (pairTest k G (first s) (up s).1 (up s).2 (I p) (I q) &&
          decide (unbound lc=advance m b (first s) (low s) (I p) (I q)))=true at st
        simp only [Bool.and_eq_true,decide_eq_true_eq] at st
        obtain ⟨pt,et⟩ := st
        have d := upper_bounds s hk
        have U := (upper_wrap (w:=w) d.1 d.2).mpr ⟨fin_ok p,fin_ok q,pairTest_iff.mp pt,uw⟩
        change chosen pol (Live m b false (unbound lc) w) at lw
        rw [et] at lw
        refine ⟨.wrap (I p) w (I q),U,?_⟩
        exact (chosen_congr pol (live_step hb (lower_bounds s hm))).mpr lw
  · rintro ⟨w,H⟩
    induction w generalizing s with
    | empty => exact .stop ((terminal_iff hk hm).mpr ⟨none,H⟩)
    | single x =>
      have d := upper_bounds s hk
      have bx := ((upper_one d.1 d.2).mp H.1).1
      apply CanReach.stop
      apply (terminal_iff hk hm).mpr
      exact ⟨some (toFin x bx),by simpa [stopWord,i_toFin] using H⟩
    | wrap p w q ih =>
      have d := upper_bounds s hk
      obtain ⟨bp,bq,pair,intU⟩ := (upper_wrap d.1 d.2).mp H.1
      obtain ⟨lc,e⟩ := encode_pair (advance_bounds m hb (first s) (low s) p q)
      let pf := toFin p bp
      let qf := toFin q bq
      have pi : I pf=p := i_toFin bp
      have qi : I qf=q := i_toFin bq
      let t : S k m := some ((pf,qf),lc)
      have E : edge G b s t=true := by
        simp [edge,t,pi,qi,pairTest_iff.mpr pair,e]
      have U : Upper k G false (I pf) (I qf) w := by simpa [pi,qi] using intU
      have L := (chosen_congr pol (live_step (w:=w) (p:=p) (q:=q) hb (lower_bounds s hm))).mp H.2
      have T : Result G b pol t w := by
        refine ⟨U,?_⟩
        change chosen pol (Live m b false (unbound lc) w)
        simpa [e] using L
      exact .step E (ih t T)

def cross (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem mem_cross {xs : List α} {ys : List β} {x : α} {y : β}
    (hx : x∈xs) (hy : y∈ys) : (x,y)∈cross xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

theorem length_cross (xs : List α) (ys : List β) : (cross xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    simp only [cross,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.add_mul,Nat.one_mul] at *
    omega

def allPairs (n : Nat) := cross (List.finRange n) (List.finRange n)
def allStates (k m : Nat) : List (S k m) :=
  none :: (cross (allPairs k) (none::(allPairs m).map some)).map some

theorem allCovered (s : S k m) : s∈allStates k m := by
  have pair (n : Nat) (p : Fin n × Fin n) : p∈allPairs n :=
    mem_cross (List.mem_finRange p.1) (List.mem_finRange p.2)
  cases s with
  | none => exact List.mem_cons_self
  | some pp =>
    obtain ⟨p,lc⟩ := pp
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨(p,lc),mem_cross (pair k p) ?_,rfl⟩
    cases lc with
    | none => exact List.mem_cons_self
    | some l => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l,pair m l,rfl⟩)

/-- Exactly the advertised capacity of the enumeration, including the
single distinguished root. No state containing unbounded digits is used. -/
theorem state_bound (k m : Nat) :
    (allStates k m).length=1+k*k*(m*m+1) := by
  simp [allStates,allPairs,length_cross,Nat.add_comm]

/-- Query either for a positive witness or for a counterexample.
This is an executable Lean decision procedure over *actual numerals*. -/
def familyQuery {k G m b : Nat} (hk : 2≤k) (hG : k<G)
    (hm : 2≤m) (hb : m<b) (pol : Bool) :
    Decidable (∃ (L : Nat) (a : Int → Int), Palintiple L k G a ∧ chosen pol (Inherits L k G a m b)) := by
  let E : S k m → S k m → Bool := edge G b
  let T : S k m → Bool := terminal G b pol
  let root : S k m := none
  letI := reachDecider E T (allStates k m) allCovered root
  apply decidable_of_iff (CanReach (fun s t => E s t=true) (fun s => T s=true) root)
  exact (reach_iff_result (by omega : 0<k) (by omega : 0<m) (by omega : (0:Int)<b) pol root).trans
    (actual_family_iff hk hG hm hb pol)

/-- Theorem 3, existence part: constructive decision for a good upper member. -/
def someInheritsDecider {k G m b : Nat} (hk : 2≤k) (hG : k<G) (hm : 2≤m) (hb : m<b) :
    Decidable (∃ (L : Nat) (a : Int → Int), Palintiple L k G a ∧ Inherits L k G a m b) := by
  letI := familyQuery hk hG hm hb true
  apply decidable_of_iff (∃ (L : Nat) (a : Int → Int), Palintiple L k G a ∧ chosen true (Inherits L k G a m b))
  simp [chosen]

/-- Theorem 3, universality part: decide whether all actual upper carry
words, across arbitrary lengths, actually multiply correctly in the lower base. -/
def everyInheritsDecider {k G m b : Nat} (hk : 2≤k) (hG : k<G) (hm : 2≤m) (hb : m<b) :
    Decidable (∀ (L : Nat) (a : Int → Int), Palintiple L k G a → Inherits L k G a m b) := by
  letI := familyQuery hk hG hm hb false
  apply decidable_of_iff (¬ ∃ (L : Nat) (a : Int → Int), Palintiple L k G a ∧ chosen false (Inherits L k G a m b))
  classical
  simp [chosen]

#print axioms upper_pair_formulas
#print axioms lower_next_iff
#print axioms reachDecider
#print axioms actual_family_iff
#print axioms reach_iff_result
#print axioms state_bound
#print axioms familyQuery
#print axioms someInheritsDecider
#print axioms everyInheritsDecider

end CarryInheritance.Recognition
