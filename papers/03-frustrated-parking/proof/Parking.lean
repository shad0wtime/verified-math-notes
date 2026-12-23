import Std

/-!
# A direct block theorem for frustrated parking, in Lean 4

Vacancy labels are listed from right to left. A driver gets their chosen label
if it is vacant; otherwise they take the rightmost vacancy, but only when it is
strictly beyond their preference. Failure is represented by `none`.

This file is self contained. No Mathlib or custom axioms are required.
-/

namespace FrustratedParking

abbrev Street := List Nat
abbrev Outcome := Option (List Bool × Street)

def remove (p : Nat) (v : Street) : Street := v.filter (fun x => x != p)

@[simp] theorem mem_remove {p x : Nat} {v : Street} :
    x ∈ remove p v ↔ x ∈ v ∧ x ≠ p := by simp [remove]

theorem remove_unchanged {p : Nat} {v : Street} (hn : p ∉ v) :
    remove p v = v := by
  apply List.filter_eq_self.mpr
  intro a ha
  simp only [bne_iff_ne]
  exact fun h => hn (h ▸ ha)

def spot (p : Nat) (v : Street) : Option (Bool × Street) :=
  if p ∈ v then some (true, remove p v)
  else match v with
    | [] => none
    | r :: rs => if p < r then some (false, rs) else none

def note (b : Bool) : Outcome → Outcome
  | none => none
  | some (bs, v) => some (b :: bs, v)

def drive : List Nat → Street → Outcome
  | [], v => some ([], v)
  | p :: ps, v =>
    match spot p v with
    | none => none
    | some (b,w) => note b (drive ps w)

def Desc (v : Street) := v.Pairwise (· > ·)
def Above (M : Nat) (v : Street) := ∀ x ∈ v, M < x
def Below (M : Nat) (v : Street) := ∀ x ∈ v, x ≤ M

/-- For a well-formed street its first vacancy really is the greatest. -/
theorem head_greatest {r : Nat} {rs : Street} (h : Desc (r::rs)) :
    ∀ x ∈ r::rs, x ≤ r := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h'
  · omega
  · have := (List.pairwise_cons.mp h).1 x h'
    omega

theorem spot_subset {p : Nat} {v w : Street} {b : Bool}
    (s : spot p v = some (b, w)) : ∀ x ∈ w, x ∈ v := by
  by_cases h : p ∈ v
  · simp [spot, h] at s
    rcases s with ⟨_,rfl⟩
    exact fun x hx => (mem_remove.mp hx).1
  · cases v with
    | nil => simp [spot] at s
    | cons r rs =>
      by_cases q : p < r
      · simp [spot, h, q] at s
        rcases s with ⟨_,rfl⟩
        exact fun x hx => List.mem_cons_of_mem _ hx
      · simp [spot, h, q] at s

theorem spot_preserves_desc {p : Nat} {v w : Street} {b : Bool}
    (d : Desc v) (s : spot p v = some (b, w)) : Desc w := by
  by_cases h : p ∈ v
  · simp [spot, h] at s
    rcases s with ⟨_,rfl⟩
    exact List.Pairwise.filter _ d
  · cases v with
    | nil => simp [spot] at s
    | cons r rs =>
      by_cases q : p < r
      · simp [spot, h, q] at s
        rcases s with ⟨_,rfl⟩
        exact (List.pairwise_cons.mp d).2
      · simp [spot, h, q] at s

theorem spot_unavailable {M : Nat} {v : Street} (h : ∀ x ∈ v, x < M) :
    spot M v = none := by
  have hn : M ∉ v := fun hm => (Nat.lt_irrefl M) (h M hm)
  cases v with
  | nil => simp [spot]
  | cons r rs =>
    have hr := h r (by simp)
    have h' : ¬ M < r := by omega
    simp [spot, hn, h']

/-- A car with no remaining vacancy at or above its preference cannot be
rescued by allowing any number of other cars to park before it. -/
theorem drive_unavailable {M : Nat} (ps : List Nat) (hm : M ∈ ps)
    (v : Street) (h : ∀ x ∈ v, x < M) : drive ps v = none := by
  induction ps generalizing v with
  | nil => simp at hm
  | cons p ps ih =>
    rcases List.mem_cons.mp hm with he | hm'
    · subst p; simp [drive, spot_unavailable h]
    · cases e : spot p v with
      | none => simp [drive, e]
      | some pair =>
        obtain ⟨b,w⟩ := pair
        have hw : ∀ x ∈ w, x < M := fun x hx => h x (spot_subset e x hx)
        simp [drive, e, ih hm' w hw, note]

/-- The independent pure-low-street calculation. A preference is lucky exactly
the first time the block asks for an originally vacant preference. -/
def trace : List Nat → Street → List Bool × Street
  | [], lo => ([],lo)
  | p :: ps, lo =>
    let (bs,w) := trace ps (remove p lo)
    (decide (p ∈ lo) :: bs, w)

/-- A model in which a failed direct request can only draw from the high list. -/
def splitDrive : List Nat → Street → Street → Outcome
  | [], hi,lo => some ([],hi ++ lo)
  | p :: ps, hi,lo =>
    if p ∈ lo then note true (splitDrive ps hi (remove p lo))
    else match hi with
      | [] => none
      | _ :: hs => note false (splitDrive ps hs lo)

theorem remove_above {p M : Nat} {hi : Street} (a : Above M hi) (b : p ≤ M) :
    remove p hi = hi :=
  remove_unchanged (fun hp => by have := a p hp; omega)

theorem remove_below {p M : Nat} {lo : Street} (a : Below M lo) :
    Below M (remove p lo) := fun x hx => a x (mem_remove.mp hx).1

/-- The physical parking rule agrees with the split model for every word
ending in a weak maximum, not merely nondecreasing words. The weaker
hypothesis is useful in its own right. -/
theorem block_split (xs : List Nat) (M : Nat) (hi lo : Street)
    (hp : Below M xs) (ah : Above M hi) (al : Below M lo) (dl : Desc lo) :
    drive (xs ++ [M]) (hi ++ lo) = splitDrive (xs ++ [M]) hi lo := by
  induction xs generalizing hi lo with
  | nil =>
    have nh : M ∉ hi := fun h => Nat.lt_irrefl M (ah M h)
    by_cases hm : M ∈ lo
    · have er := remove_above ah (Nat.le_refl M)
      simp [drive,spot, splitDrive,hm,nh,remove,List.filter_append] at er ⊢
      simpa [er, note]
    · cases hi with
      | nil =>
        cases lo with
        | nil => simp [drive,spot,splitDrive]
        | cons r rs =>
          have bound := al r (by simp)
          have ht : ¬ M < r := by omega
          simp [drive,spot,splitDrive,hm,ht]
      | cons r rs =>
        have ht := ah r (by simp)
        have hh : M ≠ r ∧ M ∉ rs := by simpa using nh
        simp [drive,spot,splitDrive,hm,hh.1,hh.2,ht,note]
  | cons p xs ih =>
    have pb := hp p (by simp)
    have pRest : Below M xs := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have nh : p ∉ hi := fun h => by have := ah p h; omega
    by_cases pl : p ∈ lo
    · have em : remove p (hi ++ lo) = hi ++ remove p lo := by
        change (hi ++ lo).filter _ = hi ++ lo.filter _
        rw [List.filter_append]; exact congrArg (· ++ remove p lo) (remove_above ah pb)
      have recEq := ih hi (remove p lo) pRest ah (remove_below al) (List.Pairwise.filter _ dl)
      simp [drive, spot, splitDrive, pl, em, recEq]
    · cases hi with
      | cons r rs =>
        have h : p < r := by have := ah r (by simp); omega
        have ar : Above M rs := fun x hx => ah x (List.mem_cons_of_mem _ hx)
        have recEq := ih rs lo pRest ar al dl
        have hh : p ≠ r ∧ p ∉ rs := by simpa using nh
        simp [drive, spot, splitDrive, pl, hh.1, hh.2, h, recEq]
      | nil =>
        cases lo with
        | nil => simp [drive, spot, splitDrive]
        | cons r rs =>
          have rle := al r (by simp)
          have small : ∀ x ∈ rs, x < M := by
            intro x hx
            have xr := (List.pairwise_cons.mp dl).1 x hx
            omega
          have fail := drive_unavailable (xs ++ [M]) (by simp) rs small
          by_cases h : p < r <;> simp [drive, spot, splitDrive, pl, h, fail, note]

/-- After computing the lucky trace, the only resource a block consumes from
above its maximum is one rightmost vacancy per false entry. -/
theorem split_trace (ps : List Nat) (hi lo : Street) :
    splitDrive ps hi lo =
    let t := trace ps lo
    let d := t.1.count false
    if d ≤ hi.length then some (t.1, hi.drop d ++ t.2) else none := by
  induction ps generalizing hi lo with
  | nil => simp [splitDrive,trace]
  | cons p ps ih =>
    by_cases h : p ∈ lo
    · rw [show splitDrive (p::ps) hi lo = note true (splitDrive ps hi (remove p lo)) by simp [splitDrive,h], ih]
      by_cases n : (trace ps (remove p lo)).1.count false ≤ hi.length
      · simp [trace,h,n,note]
      · simp [trace,h,n,note]
    · cases hi with
      | nil => simp [splitDrive,trace,h]
      | cons r rs =>
        rw [show splitDrive (p::ps) (r::rs) lo = note false (splitDrive ps rs lo) by simp [splitDrive,h], ih]
        by_cases n : (trace ps lo).1.count false ≤ rs.length
        · simp [trace,h,remove_unchanged h,n,note]
        · simp [trace,h,remove_unchanged h,n,note]

/-- The basic theorem from the direct proof: a closed formula for the
success/failure, lucky vector and final vacancies of an entire block. -/
theorem direct_block_law (xs : List Nat) (M : Nat) (hi lo : Street)
    (hp : Below M xs) (ah : Above M hi) (al : Below M lo) (dl : Desc lo) :
    drive (xs ++ [M]) (hi ++ lo) =
    let t := trace (xs ++ [M]) lo
    let d := t.1.count false
    if d ≤ hi.length then some (t.1, hi.drop d ++ t.2) else none := by
  rw [block_split xs M hi lo hp ah al dl, split_trace]

/-- The low-street remainder is independent of the order and multiplicities:
exactly the initially vacant labels never requested in the block remain. -/
theorem trace_remainders (ps lo : Street) :
    (trace ps lo).2 = lo.filter (fun x => decide (x ∉ ps)) := by
  induction ps generalizing lo with
  | nil =>
    simp [trace]
    exact (List.filter_eq_self.mpr (by simp)).symm
  | cons p ps ih =>
    simp only [trace,ih,remove,List.filter_filter]
    apply List.filter_congr
    intro x hx
    by_cases e : x = p <;> by_cases h : x ∈ ps <;> simp [e,h]

/-- Exact lucky flag at any specified driver: it is lucky precisely if its
request is initially vacant and no earlier driver in the block requested it. -/
theorem trace_lucky_at (before : Street) (p : Nat) (after lo : Street) :
    (trace (before ++ p::after) lo).1[before.length]? =
      some (decide (p ∈ lo ∧ p ∉ before)) := by
  induction before generalizing lo with
  | nil => simp [trace]
  | cons q qs ih =>
    simp only [List.cons_append,trace,List.length_cons,List.getElem?_cons_succ]
    rw [ih]
    by_cases e : p = q <;> by_cases a : p ∈ lo <;> by_cases b : p ∈ qs <;> simp [e,a,b]

theorem remove_hit_length (p : Nat) (lo : Street) (nd : lo.Nodup) (h : p ∈ lo) :
    (remove p lo).length + 1 = lo.length := by
  induction lo with
  | nil => simp at h
  | cons a as ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    by_cases e : a = p
    · subst a
      have er : remove p (p::as) = as := by simpa [remove] using remove_unchanged hn
      simp [er]
    · have hp := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      have er : remove p (a::as) = a::remove p as := by simp [remove,e]
      simp only [er,List.length_cons]
      have := ih hd hp
      omega

/-- Displacement count equals block length less the number of initially
vacant DISTINCT preferences; expressed without truncated subtraction. -/
theorem trace_balance (ps lo : Street) (nd : lo.Nodup) :
    (trace ps lo).1.count false + lo.length = ps.length + (trace ps lo).2.length := by
  induction ps generalizing lo with
  | nil => simp [trace]
  | cons p ps ih =>
    by_cases h : p ∈ lo
    · have recEq := ih (remove p lo) (List.Pairwise.filter _ nd)
      have len := remove_hit_length p lo nd h
      simp [trace,h]
      omega
    · have recEq := ih lo nd
      simp [trace,h,remove_unchanged h]
      omega

def high (M : Nat) (v : Street) := v.filter (fun x => decide (M < x))
def low (M : Nat) (v : Street) := v.filter (fun x => decide (x ≤ M))

theorem high_low_join (M : Nat) (v : Street) (d : Desc v) : high M v ++ low M v = v := by
  induction v with
  | nil => rfl
  | cons a as ih =>
    have hrc := ih (List.pairwise_cons.mp d).2
    by_cases h : M < a
    · have no : ¬ a ≤ M := by omega
      simpa [high,low,h,no] using congrArg (a::·) hrc
    · have le : a ≤ M := by omega
      have nl : high M as = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        have hlt := (List.pairwise_cons.mp d).1 x hx
        simp; omega
      have lr : low M as = as := by simpa [nl] using hrc
      have ehi : high M (a::as) = high M as := by simp [high,h]
      have elo : low M (a::as) = a::low M as := by simp [low,le]
      simp [ehi,elo,nl,lr]

theorem high_above (M : Nat) (v : Street) : Above M (high M v) := by
  intro x hx; simpa [high] using (List.mem_filter.mp hx).2

theorem low_below (M : Nat) (v : Street) : Below M (low M v) := by
  intro x hx; simpa [low] using (List.mem_filter.mp hx).2

/-- Canonical block law without any supplied cut or decomposition. For every
original street, split at the last preference M by the two indicated filters. -/
theorem direct_block_canonical (xs v : Street) (M : Nat) (d : Desc v) (hx : Below M xs) :
    drive (xs ++ [M]) v =
      let t := trace (xs ++ [M]) (low M v)
      let displaced := t.1.count false
      if displaced ≤ (high M v).length
      then some (t.1, (high M v).drop displaced ++ t.2) else none := by
  have law := direct_block_law xs M (high M v) (low M v) hx (high_above M v) (low_below M v) (List.Pairwise.filter _ d)
  rwa [high_low_join M v d] at law

/-- A stronger local rearrangement theorem than sorted-block invariance:
if two words end at the same weak maximum, use the same labels and have
the same length, their success and post-block vacancies coincide on every
street. Their lucky indices need not coincide. -/
theorem block_rearrangements (xs ys v : Street) (M : Nat) (d : Desc v)
    (hx : Below M xs) (hy : Below M ys)
    (hlen : xs.length = ys.length)
    (hsame : ∀ x, x ∈ xs ++ [M] ↔ x ∈ ys ++ [M]) :
    (drive (xs ++ [M]) v).map Prod.snd = (drive (ys ++ [M]) v).map Prod.snd := by
  let lo := low M v
  have nd : lo.Nodup := List.Pairwise.filter _ (List.Pairwise.imp (fun h => Nat.ne_of_gt h) d)
  have hr : (trace (xs ++ [M]) lo).2 = (trace (ys ++ [M]) lo).2 := by
    rw [trace_remainders,trace_remainders]
    apply List.filter_congr; intro x hx'; simp [hsame x]
  have d1 := trace_balance (xs ++ [M]) lo nd
  have d2 := trace_balance (ys ++ [M]) lo nd
  have len : (xs ++ [M]).length = (ys ++ [M]).length := by simp [hlen]
  have hc : (trace (xs++[M]) lo).1.count false = (trace (ys++[M]) lo).1.count false := by
    rw [hr,len] at d1; omega
  rw [direct_block_canonical xs v M d hx, direct_block_canonical ys v M d hy]
  dsimp only
  dsimp only [lo] at hc hr
  rw [hc,hr]
  split <;> rfl

/-- Actual chosen spot, retaining the destination rather than throwing it away. -/
def destination (p : Nat) (v : Street) : Option Nat :=
  if p ∈ v then some p else
    match v with
    | [] => none
    | r::_ => if p < r then some r else none

theorem destination_mem {p a : Nat} {v : Street} (e : destination p v = some a) :
    a ∈ v := by
  by_cases h : p ∈ v
  · have hp : p = a := by simpa [destination,h] using e
    exact hp ▸ h
  · cases v with
    | nil => simp [destination] at e
    | cons r rs =>
      by_cases q : p < r
      · simp [destination,h,q] at e
        simp [← e]
      · simp [destination,h,q] at e

/-- This is the very same rule as `spot`; no relationship between the static
fiber below and parking is assumed. -/
theorem destination_agrees (p : Nat) (v : Street) (hd : Desc v) :
    spot p v = (destination p v).map (fun a => (p == a, remove a v)) := by
  by_cases h : p ∈ v
  · simp [destination,spot,h]
  · cases v with
    | nil => simp [destination,spot]
    | cons r rs =>
      have hr : r ∉ rs := fun hh => Nat.lt_irrefl r ((List.pairwise_cons.mp hd).1 r hh)
      have hpr : p ≠ r := fun e => h (by simp [e])
      by_cases q : p < r
      · have er : remove r (r::rs) = rs := by
          change List.filter _ (r::rs) = rs
          simpa [remove] using remove_unchanged hr
        simp [spot,destination,h,q,er,hpr]
      · simp [spot,destination,h,q]

/-- Successful complete driving, explicitly recording the destinations.
As in the original n-car problem, the parking must fill the entire street. -/
def assigned : List Nat → Street → Option (List Nat)
  | [],v => if v = [] then some [] else none
  | p::ps,v =>
    match destination p v with
    | none => none
    | some a => (assigned ps (remove a v)).map (a::·)

abbrev luck (ps order : List Nat) : List Bool := List.zipWith (· == ·) ps order

def finished : Outcome → Option (List Bool)
  | some (bs,[]) => some bs
  | _ => none

theorem finished_note (b : Bool) (o : Outcome) :
    finished (note b o) = (finished o).map (b::·) := by
  cases o with
  | none => rfl
  | some pair =>
    obtain ⟨bs,v⟩ := pair
    cases v <;> rfl

/-- The car-by-car list of lucky bits from the original simulator is obtained
by comparing the original preferences with the actual parked destinations. -/
theorem assigned_luck (ps : List Nat) (v : Street) (d : Desc v) :
    (assigned ps v).map (luck ps) = finished (drive ps v) := by
  induction ps generalizing v with
  | nil => cases v <;> rfl
  | cons p ps ih =>
    simp only [assigned,drive,destination_agrees p v d]
    cases e : destination p v with
    | none => rfl
    | some a =>
      have recEq := ih (remove a v) (List.Pairwise.filter _ d)
      simp only [Option.map_some,finished_note,← recEq]
      cases h : assigned ps (remove a v) <;> rfl

/-- `order` is a permutation of the currently vacant labels. -/
def Ordering (v order : Street) : Prop := order.Nodup ∧ ∀ x, x ∈ order ↔ x ∈ v

theorem ordering_cons {v tail : Street} {a : Nat} :
    Ordering v (a::tail) ↔ a ∈ v ∧ Ordering (remove a v) tail := by
  simp only [Ordering, List.nodup_cons, List.mem_cons, mem_remove]
  constructor
  · rintro ⟨⟨hn,hd⟩, hs⟩
    refine ⟨(hs a).mp (Or.inl rfl), hd, ?_⟩
    intro x
    constructor
    · intro hx
      exact ⟨(hs x).mp (Or.inr hx), fun h => hn (h ▸ hx)⟩
    · rintro ⟨hv,hx⟩
      exact (Or.resolve_left ((hs x).mpr hv) hx)
  · rintro ⟨ha,⟨hd,hs⟩⟩
    refine ⟨⟨fun h => ((hs a).mp h).2 rfl, hd⟩,?_⟩
    intro x
    constructor
    · rintro (rfl|h)
      · exact ha
      · exact ((hs x).mp h).1
    · intro h
      by_cases e : x = a
      · exact Or.inl e
      · exact Or.inr ((hs x).mpr ⟨h,e⟩)

theorem max_iff_head {r a : Nat} {rs tail : Street} (d : Desc (r::rs))
    (o : Ordering (r::rs) (a::tail)) : (∀ x ∈ tail, x < a) ↔ r = a := by
  constructor
  · intro h
    rcases List.mem_cons.mp ((o.2 r).mpr (by simp)) with e | hr
    · exact e
    · have h1 := h r hr
      have h2 := head_greatest d a ((o.2 a).mp (by simp))
      omega
  · rintro rfl x hx
    have hm := (o.2 x).mp (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp hm with e | hr
    · exact False.elim ((List.nodup_cons.mp o.1).1 (e ▸ hx))
    · exact (List.pairwise_cons.mp d).1 x hr

/-- A static preference domain for a fixed destination `a` with future
destinations `tail`. The second alternative occurs only at a right-to-left
maximum of the complete parking order. It depends on no other preference. -/
def Allows (p a : Nat) (tail : Street) : Prop :=
  p = a ∨ (p < a ∧ p ∉ tail ∧ ∀ x ∈ tail, x < a)

instance (p a : Nat) (tail : Street) : Decidable (Allows p a tail) :=
  inferInstanceAs (Decidable (p = a ∨ (p < a ∧ p ∉ tail ∧ ∀ x ∈ tail, x < a)))

theorem destination_iff_allows {p a : Nat} {v tail : Street} (d : Desc v)
    (o : Ordering v (a::tail)) : destination p v = some a ↔ Allows p a tail := by
  have hv : p ∈ v ↔ p = a ∨ p ∈ tail := by simpa using (o.2 p).symm
  cases v with
  | nil => have hh := (o.2 a).mp (by simp); simp at hh
  | cons r rs =>
    have mx := max_iff_head d o
    by_cases h : p ∈ r::rs
    · simp only [destination,ite_eq_left h,Option.some.injEq,Allows]
      constructor
      · exact Or.inl
      · rintro (e|⟨lt,hn,hm⟩)
        · exact e
        · exact (hv.mp h).resolve_right hn
    · have hn : p ∉ tail := fun hh => h (hv.mpr (Or.inr hh))
      have ne : p ≠ a := fun hh => h (hv.mpr (Or.inl hh))
      by_cases q : p < r
      · simp [destination,h,q,Allows,ne,hn,mx]
        omega
      · simp [destination,h,q,Allows,ne,hn,mx]
        omega

/-- All the preferences pass their static local tests against their assigned
labels. This predicate does not run the parking algorithm or mutate a street. -/
def Fiber : List Nat → List Nat → Prop
  | [],[] => True
  | p::ps,a::as => Allows p a as ∧ Fiber ps as
  | _,_ => False

theorem assigned_cons_iff {p a : Nat} {ps as v : Street} :
    assigned (p::ps) v = some (a::as) ↔ destination p v = some a ∧ assigned ps (remove a v) = some as := by
  cases e : destination p v with
  | none => simp [assigned,e]
  | some b =>
    cases h : assigned ps (remove b v) with
    | none => by_cases he : b = a <;> simp_all [assigned]
    | some tail => by_cases he : b = a <;> simp_all [assigned]

theorem assigned_cons_not_nil (p : Nat) (ps v : Street) : assigned (p::ps) v ≠ some [] := by
  cases e : destination p v with
  | none => simp [assigned,e]
  | some a => cases h : assigned ps (remove a v) <;> simp [assigned,e,h]

/-- Complete fiber characterization. Every admissible static word parks in
the specified order, and every successful word is admissible in its unique
physical parking order. A `Fiber` is a CARTESIAN PRODUCT of independent
per-car domains before sign constraints are imposed. -/
theorem parking_order_fiber (ps v ord : Street) (d : Desc v) :
    assigned ps v = some ord ↔ Ordering v ord ∧ Fiber ps ord := by
  induction ps generalizing v ord with
  | nil =>
    cases ord with
    | nil =>
      cases v with
      | nil => simp [assigned,Ordering,Fiber]
      | cons r rs =>
        have hn : ¬ Ordering (r::rs) [] := by
          intro o
          have := (o.2 r).mpr (by simp)
          simp at this
        simp [assigned,hn]
    | cons a as => by_cases e : v = [] <;> simp [assigned,Fiber,e]
  | cons p ps ih =>
    cases ord with
    | nil => simp [Fiber,assigned_cons_not_nil]
    | cons a as =>
      rw [assigned_cons_iff]
      constructor
      · rintro ⟨hd, htail⟩
        rcases (ih _ _ (List.Pairwise.filter _ d)).mp htail with ⟨ot, ft⟩
        have ord := ordering_cons.mpr ⟨destination_mem hd,ot⟩
        exact ⟨ord,(destination_iff_allows d ord).mp hd,ft⟩
      · rintro ⟨o,hp,ht⟩
        exact ⟨(destination_iff_allows d o).mpr hp,
               (ih _ _ (List.Pairwise.filter _ d)).mpr ⟨(ordering_cons.mp o).2,ht⟩⟩

/-- Extend tails by each distinct possible first entry. -/
def extend (as : Street) (tails : Nat → List Street) : List Street :=
  as.flatMap (fun a => (tails a).map (a :: ·))

@[simp] theorem mem_extend_cons {p : Nat} {ps as : Street} {f : Nat → List Street} :
    p::ps ∈ extend as f ↔ p ∈ as ∧ ps ∈ f p := by
  simp [extend]

@[simp] theorem nil_not_mem_extend (as : Street) (f : Nat → List Street) : [] ∉ extend as f := by
  simp [extend]

theorem extend_nodup {as : Street} {f : Nat → List Street} (nd : as.Nodup)
    (nf : ∀ a ∈ as, (f a).Nodup) : (extend as f).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a ha
    exact (nf a ha).map _ (fun x y ne he => ne (List.cons.inj he).2)
  · apply nd.imp
    intro a b ne x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
    exact fun e => ne (List.cons.inj e).1

/-- All words of a given length in the input alphabet. -/
def words (A : Street) : Nat → List Street
  | 0 => [[]]
  | n+1 => extend A (fun _ => words A n)

theorem words_length {A ps : Street} {n : Nat} (hm : ps ∈ words A n) : ps.length = n := by
  induction n generalizing ps with
  | zero => simpa [words] using hm
  | succ n ih =>
    cases ps with
    | nil => simp [words] at hm
    | cons p ps => simp [words] at hm; simp [ih hm.2]

theorem words_spec {A ps : Street} {n : Nat} :
    ps ∈ words A n ↔ ps.length = n ∧ ∀ x ∈ ps, x ∈ A := by
  induction n generalizing ps with
  | zero => cases ps <;> simp [words]
  | succ n ih =>
    cases ps with
    | nil => simp [words]
    | cons p ps => simp [words,ih, List.mem_cons]; grind

theorem words_nodup (A : Street) (nd : A.Nodup) (n : Nat) : (words A n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih => exact extend_nodup nd (fun _ _ => ih)

/-- Enumeration of all orders of n distinct destinations filling v. -/
def orders : Nat → Street → List Street
  | 0,v => if v = [] then [[]] else []
  | n+1,v => extend v (fun a => orders n (remove a v))

theorem empty_ordering (v : Street) : Ordering v [] ↔ v = [] := by
  cases v with
  | nil => simp [Ordering]
  | cons r rs =>
    have hn : ¬ Ordering (r::rs) [] := by
      intro h
      have hh := (h.2 r).mpr (by simp)
      simp at hh
    simp [hn]

theorem mem_orders {n : Nat} {v ord : Street} :
    ord ∈ orders n v ↔ ord.length = n ∧ Ordering v ord := by
  induction n generalizing v ord with
  | zero =>
    cases ord with
    | nil => by_cases hn : v = [] <;> simp [orders,empty_ordering,hn]
    | cons a as => by_cases hn : v = [] <;> simp [orders,hn]
  | succ n ih =>
    cases ord with
    | nil => simp [orders]
    | cons a as => simp [orders,ih,ordering_cons]; grind

theorem orders_nodup (n : Nat) (v : Street) (nd : v.Nodup) : (orders n v).Nodup := by
  induction n generalizing v with
  | zero => by_cases hn : v = [] <;> simp [orders,hn]
  | succ n ih => exact extend_nodup nd (fun _ _ => ih _ (List.Pairwise.filter _ nd))

theorem fiber_length {ps ord : Street} (h : Fiber ps ord) : ps.length = ord.length := by
  induction ps generalizing ord with
  | nil => cases ord <;> simp_all [Fiber]
  | cons p ps ih =>
    cases ord with
    | nil => simp [Fiber] at h
    | cons a as => simp only [Fiber] at h; simp [ih h.2]

instance fiber_dec : (ps ord : Street) → Decidable (Fiber ps ord)
  | [],[] => isTrue trivial
  | [],_::_ => isFalse (fun h => h)
  | _::_,[] => isFalse (fun h => h)
  | p::ps,a::as =>
    let _ := fiber_dec ps as
    inferInstanceAs (Decidable (Allows p a as ∧ Fiber ps as))

/-- Finite unnormalized sum; defined here to keep the file Mathlib-free. -/
def total {α : Type} : List α → (α → Nat) → Nat
  | [],_ => 0
  | a::as,f => f a + total as f

theorem total_congr {α : Type} (as : List α) {f g : α → Nat}
    (h : ∀ a ∈ as, f a = g a) : total as f = total as g := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [total]; rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

@[simp] theorem total_zero {α : Type} (as : List α) : total as (fun _ => 0) = 0 := by
  induction as <;> simp_all [total]

theorem total_add {α : Type} (as : List α) (f g : α → Nat) :
    total as (fun a => f a + g a) = total as f + total as g := by
  induction as <;> simp_all [total]; omega

theorem total_swap {α β : Type} (as : List α) (bs : List β) (f : α → β → Nat) :
    total as (fun a => total bs (f a)) = total bs (fun b => total as (fun a => f a b)) := by
  induction as with
  | nil => simp [total]
  | cons a as ih => simp only [total,total_add,ih]

theorem total_append {α : Type} (as bs : List α) (f : α → Nat) :
    total (as++bs) f = total as f + total bs f := by
  induction as <;> simp_all [total,Nat.add_assoc]

theorem total_map {α β : Type} (as : List α) (g : α → β) (f : β → Nat) :
    total (as.map g) f = total as (fun a => f (g a)) := by
  induction as <;> simp_all [total]

theorem total_extend (as : Street) (tails : Nat → List Street) (f : Street → Nat) :
    total (extend as tails) f = total as (fun a => total (tails a) (fun ps => f (a::ps))) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [extend, List.flatMap_cons, total_append, total_map, total] at ih ⊢
    rw [ih]

theorem total_single {α : Type} [DecidableEq α] (as : List α) (nd : as.Nodup)
    (a : α) (f : α → Nat) :
    total as (fun x => if a = x then f x else 0) = if a ∈ as then f a else 0 := by
  induction as with
  | nil => simp [total]
  | cons b as ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    by_cases e : a = b
    · subst b; simp [total,ih hd,hn]
    · simp [total,e,ih hd]

/-- A local constraint can use the current (zero-based) driver index,
previous preference if present, current preference, and whether the driver
was lucky. It can specify every comparison and every lucky status exactly,
or leave any of them unrestricted. -/
abbrev Requirement := Nat → Option Nat → Nat → Bool → Bool

def accepts (R : Requirement) (i : Nat) (prev : Option Nat) : List Nat → List Bool → Bool
  | [],[] => true
  | p::ps,b::bs => R i prev p b && accepts R (i+1) (some p) ps bs
  | _,_ => false

def wt (b : Bool) : Nat := if b then 1 else 0

def physicalWeight (v ps : Street) (R : Requirement) : Nat :=
  match finished (drive ps v) with
  | none => 0
  | some bs => wt (accepts R 0 none ps bs)

def physicalCount (A v : Street) (n : Nat) (R : Requirement) : Nat :=
  total (words A n) (fun ps => physicalWeight v ps R)

/-- The inner matrix-product / one-step transfer for a known order of
destinations: alphabet choices are statically filtered, with no simulation
of parking and no dependence on earlier choices except the previous label. -/
def transfer (A : Street) (R : Requirement) (i : Nat) (prev : Option Nat) : Street → Nat
  | [] => 1
  | a::as => total A (fun p =>
    if Allows p a as ∧ R i prev p (p == a) then transfer A R (i+1) (some p) as else 0)

theorem fiber_transfer (ord A : Street) (R : Requirement) (i : Nat) (prev : Option Nat) :
    total (words A ord.length) (fun ps =>
      if Fiber ps ord then wt (accepts R i prev ps (luck ps ord)) else 0)
    = transfer A R i prev ord := by
  induction ord generalizing i prev with
  | nil => simp [words,total,Fiber,luck,accepts,wt,transfer]
  | cons a as ih =>
    simp only [List.length_cons,words,total_extend,transfer]
    apply total_congr
    intro p hp
    by_cases sa : Allows p a as
    · by_cases good : R i prev p (p == a) = true
      · simp [Fiber,sa,luck,accepts,good] at ih ⊢
        exact ih _ _
      · simp [Fiber,sa,luck,accepts,good,wt]
    · simp [Fiber,sa]

theorem physical_partition (v ps : Street) (d : Desc v) (R : Requirement) :
    physicalWeight v ps R = total (orders ps.length v) (fun ord =>
      if Fiber ps ord then wt (accepts R 0 none ps (luck ps ord)) else 0) := by
  have eqs : total (orders ps.length v) (fun ord =>
      if Fiber ps ord then wt (accepts R 0 none ps (luck ps ord)) else 0) =
    total (orders ps.length v) (fun ord =>
      if assigned ps v = some ord then wt (accepts R 0 none ps (luck ps ord)) else 0) := by
    apply total_congr
    intro ord ho
    simp [parking_order_fiber ps v ord d,(mem_orders.mp ho).2]
  rw [eqs,physicalWeight, ← assigned_luck ps v d]
  cases h : assigned ps v with
  | none => simp
  | some ord =>
    have hof := (parking_order_fiber ps v ord d).mp h
    have hm : ord ∈ orders ps.length v := mem_orders.mpr ⟨(fiber_length hof.2).symm,hof.1⟩
    have nd : v.Nodup := List.Pairwise.imp (fun h => Nat.ne_of_gt h) d
    simp only [Option.map_some,Option.some.injEq]
    rw [total_single _ (orders_nodup _ _ nd)]
    simp [hm]

/-- The all-size joint comparison-and-luck law in parking-order form.
The left side literally runs every preference word. The right side sums
static, nearest-neighbor transfers, one per permutation of vacancy labels.
There is no assumed bijection, cardinality result, independence, or recurrence. -/
theorem exact_joint_order_formula (A v : Street) (d : Desc v) (n : Nat) (R : Requirement) :
    physicalCount A v n R = total (orders n v) (transfer A R 0 none) := by
  unfold physicalCount
  calc
    _ = total (words A n) (fun ps => total (orders n v) (fun ord =>
      if Fiber ps ord then wt (accepts R 0 none ps (luck ps ord)) else 0)) := by
        apply total_congr
        intro ps hm
        simpa [words_length hm] using physical_partition v ps d R
    _ = total (orders n v) (fun ord => total (words A n) (fun ps =>
      if Fiber ps ord then wt (accepts R 0 none ps (luck ps ord)) else 0)) := total_swap _ _ _
    _ = _ := by
      apply total_congr
      intro ord hm
      simpa [(mem_orders.mp hm).1] using fiber_transfer ord A R 0 none

/-- All vacancy sublists of a street read from right to left. -/
def sublayouts : Street → List Street
  | [] => [[]]
  | a::as => sublayouts as ++ (sublayouts as).map (a :: ·)

theorem sublayouts_spec {v road : Street} : v ∈ sublayouts road ↔ v.Sublist road := by
  induction road generalizing v with
  | nil => simp [sublayouts]
  | cons a as ih =>
    simp [sublayouts,List.sublist_cons_iff,ih]
    grind

theorem sublayouts_nodup (road : Street) (nd : road.Nodup) : (sublayouts road).Nodup := by
  induction road with
  | nil => simp [sublayouts]
  | cons a as ih =>
    obtain ⟨hna,nds⟩ := List.nodup_cons.mp nd
    have ndt := ih nds
    apply List.nodup_append.mpr
    refine ⟨ndt, ndt.map _ (fun x y ne h => ne (List.cons.inj h).2), ?_⟩
    intro x hx y hy
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    intro e
    have hm := (sublayouts_spec.mp hx).subset (show a ∈ x by simp [e])
    exact hna hm

def layouts (n : Nat) (road : Street) : List Street :=
  (sublayouts road).filter (fun v => v.length == n)

theorem layouts_spec {n : Nat} {v road : Street} :
    v ∈ layouts n road ↔ v.Sublist road ∧ v.length = n := by
  simp [layouts,sublayouts_spec]

theorem layouts_nodup (n : Nat) (road : Street) (d : road.Nodup) :
    (layouts n road).Nodup := List.Pairwise.filter _ (sublayouts_nodup _ d)

inductive Sign where
  | rise | tie | fall
  deriving DecidableEq, BEq, Repr

def sign (p q : Nat) : Sign := if p < q then .rise else if p = q then .tie else .fall

def permits {α : Type} [BEq α] : Option α → α → Bool
  | none,_ => true
  | some wanted,actual => wanted == actual

/-- Gap index j is the comparison of drivers j and j+1 (zero based).
None leaves the comparison or lucky status unrestricted. -/
def requirements (gaps : Nat → Option Sign) (lucky : Nat → Option Bool) : Requirement :=
  fun i prev p b =>
    (match prev with
     | none => true
     | some q => permits (gaps (i-1)) (sign q p)) && permits (lucky i) b

/-- Literal count on all layouts of the original n+h labelled spaces. -/
def original (n h : Nat) (R : Requirement) : Nat :=
  let road := (List.range (n+h)).reverse
  total (layouts n road) (fun v => physicalCount road v n R)

/-- An exact all-size finite sum for the entire joint sign word and lucky set.
Its indices are the initially vacant set and a permutation thereof. -/
def orderFormula (n h : Nat) (R : Requirement) : Nat :=
  let road := (List.range (n+h)).reverse
  total (layouts n road) (fun v => total (orders n v) (transfer road R 0 none))

/-- All sizes including n=0 and all initial occupancy levels. -/
theorem original_joint_law (n h : Nat) (gaps : Nat → Option Sign) (lucky : Nat → Option Bool) :
    original n h (requirements gaps lucky) = orderFormula n h (requirements gaps lucky) := by
  unfold original orderFormula
  apply total_congr
  intro v hv
  have roadD : Desc (List.range (n+h)).reverse := List.pairwise_reverse.mpr List.pairwise_lt_range
  exact exact_joint_order_formula _ _ (roadD.sublist (layouts_spec.mp hv).1) _ _

/-- Reproduce the paper's 4-car rise–tie–fall example without off-by-one
ambiguities; the model labels spots 0,1,2,3 instead of 1,2,3,4. -/
def fourGaps : Nat → Option Sign
  | 0 => some .rise
  | 1 => some .tie
  | 2 => some .fall
  | _ => none

example : original 4 0 (requirements fourGaps (fun _ => none)) = 4 := by
  rw [original_joint_law]; decide
example : orderFormula 4 0 (requirements fourGaps (fun _ => none)) = 4 := by decide
example : orderFormula 4 0 (requirements fourGaps (fun i => if i=3 then some true else none)) = 2 := by decide
example : orderFormula 4 0 (requirements fourGaps (fun i => if i=3 then some false else none)) = 2 := by decide

end FrustratedParking

#print axioms FrustratedParking.direct_block_canonical
#print axioms FrustratedParking.trace_lucky_at
#print axioms FrustratedParking.block_rearrangements
#print axioms FrustratedParking.direct_block_law
#print axioms FrustratedParking.parking_order_fiber
#print axioms FrustratedParking.exact_joint_order_formula
#print axioms FrustratedParking.original_joint_law

