import AssemblyBase
import Geometry

/-! Compile explicitly grouped rise/tie/free parking blocks to actual
per-driver local tests on chronological preferences and the physical lucky bits. -/
namespace FrustratedParking.Schedule
open Cut Geometry Counting

inductive Gap where | free | rise | tie deriving DecidableEq, Repr

structure Row where
  gap : Gap
  kind : Kind
  deriving DecidableEq, Repr

def gapOK : Gap → Option Nat → Nat → Prop
  | .free,_,_ => True
  | _,none,_ => True
  | .rise,some q,p => q < p
  | .tie,some q,p => q = p

def luckOK : Kind → Bool → Prop
  | .freeLeader,_ => True
  | .requiredLeader,b => b=true
  | .follower,b => b=false

def Matches : List Row → Option Nat → Street → List Bool → Prop
  | [],_,[],[] => True
  | r::rs,prev,p::ps,b::bs => gapOK r.gap prev p ∧ luckOK r.kind b ∧ Matches rs (some p) ps bs
  | _,_,_,_ => False

def lastPrev (prev : Option Nat) : Street → Option Nat
  | [] => prev
  | p::ps => lastPrev (some p) ps

theorem matches_lengths (rs : List Row) (pr : Option Nat) (ps : Street) (bs : List Bool)
    (m : Matches rs pr ps bs) : ps.length=rs.length ∧ bs.length=ps.length := by
  induction rs generalizing pr ps bs with
  | nil => cases ps <;> cases bs <;> simp_all [Matches]
  | cons r rs ih =>
    cases ps <;> cases bs <;> simp_all [Matches]
    exact ih _ _ _ m.2.2

theorem matches_split (l r : List Row) (pr : Option Nat) (ps : Street) (bs : List Bool) :
    Matches (l++r) pr ps bs ↔
    ∃ p q b c, ps=p++q ∧ bs=b++c ∧ Matches l pr p b ∧ Matches r (lastPrev pr p) q c := by
  induction l generalizing pr ps bs with
  | nil =>
    constructor
    · exact fun m => ⟨[],ps,[],bs,rfl,rfl,trivial,m⟩
    · rintro ⟨p,q,b,c,rfl,rfl,m,h⟩
      cases p <;> cases b <;> simp_all [Matches,lastPrev]
  | cons row l ih =>
    constructor
    · intro m
      cases ps with
      | nil => simp [Matches] at m
      | cons p ps =>
        cases bs with
        | nil => simp [Matches] at m
        | cons b bs =>
          obtain ⟨g,k,t⟩ := m
          obtain ⟨u,v,d,e,rfl,rfl,a,z⟩ := (ih _ _ _).mp t
          exact ⟨p::u,v,b::d,e,rfl,rfl,⟨g,k,a⟩,z⟩
    · rintro ⟨p,q,b,c,rfl,rfl,m,h⟩
      cases p with
      | nil => simp [Matches] at m
      | cons a p =>
        cases b with
        | nil => simp [Matches] at m
        | cons bit b =>
          obtain ⟨g,k,t⟩ := m
          exact ⟨g,k,(ih _ _ _).mpr ⟨p,q,b,c,rfl,rfl,t,h⟩⟩

def follower : Row := ⟨.tie,.follower⟩
def leadKind (g : Group) : Kind := if g.required then .requiredLeader else .freeLeader

def groupRows (first : Bool) : List Group → List Row
  | [] => []
  | g::gs => ⟨if first then .free else .rise,leadKind g⟩ ::
      (List.replicate g.followers follower ++ groupRows false gs)

def rows : List (List Group) → List Row
  | [] => []
  | g::gs => groupRows true g ++ rows gs

theorem follower_matches (n p : Nat) (r : List Row) (ps : Street) (bs : List Bool) :
    Matches (List.replicate n follower ++ r) (some p) ps bs ↔
    ∃ q c, ps=List.replicate n p ++ q ∧ bs=List.replicate n false ++ c ∧ Matches r (some p) q c := by
  induction n generalizing ps bs with
  | zero => simp
  | succ n ih =>
    cases ps <;> cases bs <;> simp [List.replicate_succ,Matches,follower,gapOK,luckOK]
    constructor
    · rintro ⟨rfl,rfl,h⟩
      obtain ⟨q,c,e,f,t⟩ := (ih _ _).mp h
      exact ⟨q,⟨rfl,e⟩,c,⟨rfl,f⟩,t⟩
    · rintro ⟨q,⟨rfl,e⟩,c,⟨rfl,f⟩,t⟩
      exact ⟨rfl,rfl,(ih _ _).mpr ⟨q,c,e,f,t⟩⟩

theorem compatible_follower_iff (n : Nat) (ks : List Kind) (bs : List Bool) :
    compatible (List.replicate n .follower ++ ks) bs ↔
      ∃ tail, bs = List.replicate n false ++ tail ∧ compatible ks tail := by
  refine ⟨follower_strip _ _ _,?_⟩
  rintro ⟨tail,rfl,h⟩
  induction n <;> simp_all [List.replicate_succ,compatible]

theorem compatible_lead (g : Group) (ks : List Kind) (bs : List Bool) (b : Bool) :
    compatible (leadKind g::ks) (b::bs) ↔ luckOK (leadKind g) b ∧ compatible ks bs := by
  cases e : g.required <;> cases b <;> simp [leadKind,e,compatible,luckOK]

theorem compatible_lead_nil (g : Group) (ks : List Kind) : ¬ compatible (leadKind g::ks) [] := by
  cases e : g.required <;> simp [leadKind,e,compatible]

def AbovePrev : Option Nat → Street → Prop
  | none,ls => ls.Pairwise (· < ·)
  | some q,ls => (q::ls).Pairwise (· < ·)

theorem above_cons (first : Bool) (prev : Option Nat) (p : Nat) (ls : Street) :
    AbovePrev (if first then none else prev) (p::ls) ↔
      gapOK (if first then .free else .rise) prev p ∧ AbovePrev (some p) ls := by
  cases first <;> cases prev <;> simp [AbovePrev,gapOK,List.pairwise_cons]
  grind

theorem matches_group (gs : List Group) (first : Bool) (prev : Option Nat) (ps : Street) (bs : List Bool) :
    Matches (groupRows first gs) prev ps bs ↔
    ∃ labels, labels.length=gs.length ∧ AbovePrev (if first then none else prev) labels ∧
      ps=groupPrefs gs labels ∧ compatible (groupKinds gs) bs := by
  induction gs generalizing first prev ps bs with
  | nil =>
    cases first <;> cases prev <;> cases ps <;> cases bs <;> simp [groupRows,Matches,groupPrefs,groupKinds,AbovePrev,compatible]
  | cons g gs ih =>
    constructor
    · intro m
      cases ps with
      | nil => simp [groupRows,Matches] at m
      | cons p ps =>
        cases bs with
        | nil => simp [groupRows,Matches] at m
        | cons b bs =>
          obtain ⟨hg,hl,mr⟩ := m
          obtain ⟨q,c,rfl,rfl,other⟩ := (follower_matches _ _ _ _ _).mp mr
          obtain ⟨labels,len,asc,eq,cc⟩ := (ih false (some p) q c).mp other
          refine ⟨p::labels,by simp [len],(above_cons first prev p labels).mpr ⟨hg,asc⟩,?_,?_⟩
          · simp [groupPrefs,List.replicate_succ,eq]
          · exact (compatible_lead _ _ _ _).mpr ⟨hl,(compatible_follower_iff _ _ _).mpr ⟨c,rfl,cc⟩⟩
    · rintro ⟨labels,len,asc,rfl,cc⟩
      cases labels with
      | nil => simp at len
      | cons p labels =>
        cases bs with
        | nil => exact False.elim (compatible_lead_nil g _ cc)
        | cons b bs =>
          have ll : labels.length = gs.length := by simpa using len
          obtain ⟨hg,as⟩ := (above_cons first prev p labels).mp asc
          obtain ⟨hl,c⟩ := (compatible_lead g _ _ _).mp cc
          obtain ⟨tail,rfl,cs⟩ := (compatible_follower_iff _ _ _).mp c
          have t := (ih false (some p) (groupPrefs gs labels) tail).mpr ⟨labels,ll,as,rfl,cs⟩
          change Matches (⟨_,_⟩ :: _) prev (List.replicate (g.followers+1) p ++ _) (b::_)
          rw [List.replicate_succ,List.cons_append]
          exact ⟨hg,hl,(follower_matches _ _ _ _ _).mpr ⟨_,_,rfl,rfl,t⟩⟩


theorem rows_reset (shapes : List (List Group)) (pr : Option Nat) (ps : Street) (bs : List Bool) :
    Matches (rows shapes) pr ps bs ↔ Matches (rows shapes) none ps bs := by
  induction shapes with
  | nil => cases ps <;> cases bs <;> simp [rows,Matches]
  | cons g gs ih =>
    cases g with
    | nil => exact ih
    | cons h t => cases ps <;> cases bs <;> simp [rows,groupRows,Matches,gapOK]

theorem drive_flag_length {ps v w : Street} {bs : List Bool}
    (e : drive ps v = some (bs,w)) : bs.length = ps.length := by
  induction ps generalizing v bs w with
  | nil => simp [drive] at e; simp [← e.1]
  | cons p ps ih =>
    cases h : spot p v with
    | none => simp [drive,h] at e
    | some z =>
      obtain ⟨bit,u⟩ := z
      cases f : drive ps u with
      | none => simp [drive,h,f,note] at e
      | some z =>
        obtain ⟨bs',w'⟩ := z
        simp [drive,h,f,note] at e
        simp [← e.1,ih f]

theorem drive_split_flags (p q v w : Street) (b c : List Bool)
    (dr : drive (p++q) v = some (b++c,w)) (len : b.length=p.length) :
    ∃ mid, drive p v = some (b,mid) ∧ drive q mid = some (c,w) := by
  rw [drive_append] at dr
  cases hp : drive p v with
  | none => simp [hp] at dr
  | some a =>
    obtain ⟨bb,u⟩ := a
    cases hq : drive q u with
    | none => simp [hp,hq] at dr
    | some z =>
      obtain ⟨cc,vv⟩ := z
      obtain ⟨cat,rfl⟩ := (by simpa [hp,hq] using dr : bb++cc=b++c ∧ vv=w)
      obtain ⟨rfl,rfl⟩ := List.append_inj cat ((drive_flag_length hp).trans len.symm)
      exact ⟨u,rfl,hq⟩

open Assembly

/-- Equivalence to an independently defined literal simulator and a local test
at each car. No assumption on the initial street or on compact counts. -/
theorem groupedGood_iff (shapes : List (List Group)) (v ps : Street) :
    groupedGood shapes v ps ↔ ∃ bs, drive ps v = some (bs,[]) ∧ Matches (rows shapes) none ps bs := by
  induction shapes generalizing v ps with
  | nil =>
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨[],rfl,trivial⟩
    · rintro ⟨bs,d,m⟩
      cases ps <;> cases bs <;> simp_all [rows,Matches,groupedGood,drive]
  | cons g gs ih =>
    constructor
    · rintro ⟨labels,q,b,w,asc,len,rfl,dr,ok,tail⟩
      obtain ⟨c,dq,mq⟩ := (ih w q).mp tail
      have mp : Matches (groupRows true g) none (groupPrefs g labels) b :=
        (matches_group _ _ _ _ _).mpr ⟨labels,len,asc,rfl,ok⟩
      refine ⟨b++c,?_,(matches_split _ _ _ _ _).mpr ⟨_,_,_,_,rfl,rfl,mp,(rows_reset _ _ _ _).mpr mq⟩⟩
      rw [drive_append,dr]; simp [dq]
    · rintro ⟨bs,d,m⟩
      obtain ⟨p,q,b,c,rfl,rfl,mp,mq⟩ := (matches_split (groupRows true g) (rows gs) none ps bs).mp m
      obtain ⟨w,dr,dq⟩ := drive_split_flags _ _ _ _ b c d (matches_lengths _ _ _ _ mp).2
      obtain ⟨labels,len,asc,rfl,ok⟩ := (matches_group _ _ _ _ _).mp mp
      exact ⟨labels,q,b,w,asc,len,rfl,dr,ok,(ih w q).mpr ⟨c,dq,(rows_reset _ _ _ _).mp mq⟩⟩


/-- A physical car cannot get lucky by immediately repeating the previous
preference. This justifies leaving every non-required actual luck bit free. -/
def NoReluck : Option Nat → Street → List Bool → Prop
  | _,[],[] => True
  | prev,p::ps,b::bs => (prev=some p → b=false) ∧ NoReluck (some p) ps bs
  | _,_,_ => False

theorem spot_requested_absent {p : Nat} {v w : Street} {b : Bool}
    (e : spot p v = some (b,w)) : p ∉ w := by
  by_cases h : p ∈ v
  · simp [spot,h] at e
    obtain ⟨_,rfl⟩ := e; simp
  · exact fun m => h (spot_subset e p m)

theorem spot_absent_unlucky {p : Nat} {v w : Street} {b : Bool}
    (e : spot p v = some (b,w)) (h : p ∉ v) : b=false := by
  cases v with
  | nil => simp [spot] at e
  | cons q qs =>
    by_cases lb : p<q
    · simp [spot,h,lb] at e; exact e.1
    · simp [spot,h,lb] at e

theorem drive_noReluck {ps v w : Street} {bs : List Bool} (prev : Option Nat)
    (consumed : ∀ p, prev=some p → p ∉ v) (dr : drive ps v=some (bs,w)) :
    NoReluck prev ps bs := by
  induction ps generalizing prev v bs w with
  | nil => cases bs <;> simp_all [drive,NoReluck]
  | cons p ps ih =>
    cases s : spot p v with
    | none => simp [drive,s] at dr
    | some a =>
      obtain ⟨b,u⟩ := a
      cases d : drive ps u with
      | none => simp [drive,s,d,note] at dr
      | some out =>
        obtain ⟨c,z⟩ := out
        simp [drive,s,d,note] at dr
        rw [← dr.1]
        exact ⟨fun e => spot_absent_unlucky s (consumed p e),
               ih (some p) (fun a eq => (Option.some.inj eq) ▸ spot_requested_absent s) d⟩

def gapMark : Gap → Option Sign
  | .free => none
  | .rise => some .rise
  | .tie => some .tie

/-- Followers are NOT required unlucky by the external schedule. -/
def luckMark : Kind → Option Bool
  | .requiredLeader => some true
  | .follower | .freeLeader => none

def gapAt (rs : List Row) (i : Nat) : Option Sign := rs[i+1]?.bind (fun r => gapMark r.gap)
def luckAt (rs : List Row) (i : Nat) : Option Bool := rs[i]?.bind (fun r => luckMark r.kind)
def tests (rs : List Row) : Requirement := requirements (gapAt rs) (luckAt rs)

def gapTest (g : Gap) (prev : Option Nat) (p : Nat) : Bool :=
  match prev with | none => true | some q => permits (gapMark g) (sign q p)

private theorem sign_eq_true (s t : Sign) : (s == t) = true ↔ s=t := by
  cases s <;> cases t <;> decide

theorem gap_mark_iff (g : Gap) (prev : Option Nat) (p : Nat) :
    gapTest g prev p = true ↔ gapOK g prev p := by
  cases prev with
  | none => cases g <;> simp [gapTest,gapOK]
  | some q =>
    cases g <;> by_cases h : q<p <;> by_cases e : q=p <;> simp [gapTest,gapMark,permits,sign_eq_true,sign,gapOK,h,e] <;> omega

theorem local_iff (r : Row) (prev : Option Nat) (p : Nat) (b : Bool)
    (copy : r.kind=.follower → r.gap=.tie)
    (notFirst : r.kind=.follower → prev≠none)
    (nr : prev=some p → b=false) :
    (gapTest r.gap prev p && permits (luckMark r.kind) b) = true ↔ gapOK r.gap prev p ∧ luckOK r.kind b := by
  rw [Bool.and_eq_true,gap_mark_iff]
  obtain ⟨g,k⟩ := r
  cases k with
  | requiredLeader => cases b <;> simp [luckMark,luckOK,permits]
  | freeLeader => simp [luckMark,luckOK,permits]
  | follower =>
    have eq : g=.tie := copy rfl
    subst g
    cases prev with
    | none => exact False.elim ((notFirst rfl) rfl)
    | some q => simp [gapOK,luckMark,permits,luckOK] at nr ⊢; exact fun h => nr h

theorem local_index (pre : List Row) (r : Row) (rs : List Row) (prev : Option Nat) (p : Nat) (b : Bool)
    (start : prev=none ∨ pre≠[])
    (copy : r.kind=.follower → r.gap=.tie)
    (notFirst : r.kind=.follower → prev≠none)
    (nr : prev=some p → b=false) :
    (tests (pre++r::rs)) pre.length prev p b = true ↔ gapOK r.gap prev p ∧ luckOK r.kind b := by
  have look : (pre++r::rs)[pre.length]? = some r := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  unfold tests requirements luckAt gapAt
  rw [look]
  cases prev with
  | none => exact local_iff r none p b copy notFirst nr
  | some q =>
    have nz : 0 < pre.length := by
      cases pre <;> simp_all
    have eq : pre.length-1+1=pre.length := by omega
    rw [eq,look]
    exact local_iff r (some q) p b copy notFirst nr

def Well (rs : List Row) : Prop := ∀ r ∈ rs, r.kind=.follower → r.gap=.tie
def HeadOK (rs : List Row) : Prop := ∀ r tail, rs=r::tail → r.kind≠.follower

theorem groupRows_well (gs : List Group) (first : Bool) : Well (groupRows first gs) := by
  induction gs generalizing first with
  | nil => simp [Well,groupRows]
  | cons g gs ih =>
    intro r hr hk
    rcases List.mem_cons.mp hr with e|m
    · subst r; cases e : g.required <;> simp [leadKind,e] at hk
    · rcases List.mem_append.mp m with f|tail
      · have e := (List.mem_replicate.mp f).2; subst r; rfl
      · exact ih false r tail hk

theorem rows_well (shapes : List (List Group)) : Well (rows shapes) := by
  induction shapes with
  | nil => simp [Well,rows]
  | cons g gs ih =>
    intro r h k
    exact (List.mem_append.mp h).elim (fun m => groupRows_well g true r m k) (fun m => ih r m k)

theorem rows_headOK (shapes : List (List Group)) : HeadOK (rows shapes) := by
  induction shapes with
  | nil => simp [HeadOK,rows]
  | cons g gs ih =>
    cases g with
    | nil => exact ih
    | cons h t =>
      intro r tail eq
      have head := (List.cons.inj eq).1
      subst r
      cases e : h.required <;> simp [leadKind,e]

theorem accepts_indexed (pre rs : List Row) (prev : Option Nat) (ps : Street) (bs : List Bool)
    (start : prev=none ∨ pre≠[]) (well : Well rs) (first : prev=none → HeadOK rs)
    (size : ps.length=rs.length) (nr : NoReluck prev ps bs) :
    accepts (tests (pre++rs)) pre.length prev ps bs = true ↔ Matches rs prev ps bs := by
  induction rs generalizing pre prev ps bs with
  | nil => cases ps <;> cases bs <;> simp_all [accepts,Matches]
  | cons r rs ih =>
    cases ps with
    | nil => simp at size
    | cons p ps =>
      cases bs with
      | nil => simp [accepts,Matches]
      | cons b bs =>
        have l := local_index pre r rs prev p b start (well r (by simp))
          (fun hf e => (first e r rs rfl) hf) nr.1
        have w : Well rs := fun z hz => well z (by simp [hz])
        have sz : ps.length=rs.length := by simpa using size
        have t := ih (pre++[r]) (some p) ps bs (Or.inr (by simp)) w (by simp) sz nr.2
        simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at t
        simp only [accepts,Bool.and_eq_true,Matches,l,t,and_assoc]

theorem groupRows_length (gs : List Group) (first : Bool) : (groupRows first gs).length = groupLen gs := by
  induction gs generalizing first with
  | nil => rfl
  | cons g gs ih => simp [groupRows,ih,groupLen]; omega

theorem rows_length (shapes : List (List Group)) : (rows shapes).length=carCount shapes := by
  induction shapes <;> simp_all [rows,carCount,groupRows_length,groupLen,blockLen]

/-- Direct agreement with the original positive-event specification. Only
strict rises, ties and selected leaders' luck are prescribed; other
comparisons AND other luck bits, including followers, are explicitly free. -/
theorem groupedGood_requirements (shapes : List (List Group)) (v ps : Street)
    (size : ps.length=carCount shapes) :
    groupedGood shapes v ps ↔ good v ps (tests (rows shapes)) = true := by
  rw [groupedGood_iff,good_spec]
  have sz : ps.length=(rows shapes).length := size.trans (rows_length _).symm
  constructor
  · rintro ⟨bs,d,m⟩
    exact ⟨bs,d,(accepts_indexed [] (rows shapes) none ps bs (Or.inl rfl) (rows_well _)
      (fun _ => rows_headOK _) sz (drive_noReluck none (by simp) d)).mpr m⟩
  · rintro ⟨bs,d,a⟩
    exact ⟨bs,d,(accepts_indexed [] (rows shapes) none ps bs (Or.inl rfl) (rows_well _)
      (fun _ => rows_headOK _) sz (drive_noReluck none (by simp) d)).mp a⟩

/-- Equality of actual finite sets (up to enumeration order), not just a
comparison of the two algorithms' output numbers. -/
theorem groupedPairs_perm (shapes : List (List Group)) (h : Nat) :
    (groupedPairs shapes h).Perm (physicalPairs (carCount shapes) h (tests (rows shapes))) := by
  apply (List.perm_ext_iff_of_nodup (groupedPairs_nodup _ _) (physicalPairs_nodup _ _ _)).mpr
  rintro ⟨v,ps⟩
  rw [groupedPairs_spec,physicalPairs_spec]
  constructor
  · rintro ⟨s,l,pl,b,ok⟩
    exact ⟨s,l,pl,b,(good_spec _ _ _).mp ((groupedGood_requirements _ _ _ pl).mp ok)⟩
  · rintro ⟨s,l,pl,b,ok⟩
    exact ⟨s,l,pl,b,(groupedGood_requirements _ _ _ pl).mpr ((good_spec _ _ _).mpr ok)⟩

theorem groupedPairs_original (shapes : List (List Group)) (h : Nat) :
    (groupedPairs shapes h).length =
      original (carCount shapes) h (requirements (gapAt (rows shapes)) (luckAt (rows shapes))) := by
  rw [(groupedPairs_perm shapes h).length_eq,physicalPairs_length]; rfl

end FrustratedParking.Schedule

#print axioms FrustratedParking.Schedule.matches_group
#print axioms FrustratedParking.Schedule.groupedGood_iff
#print axioms FrustratedParking.Schedule.drive_noReluck
#print axioms FrustratedParking.Schedule.groupedGood_requirements
#print axioms FrustratedParking.Schedule.groupedPairs_perm
#print axioms FrustratedParking.Schedule.groupedPairs_original
