import Shells

namespace CarryInheritance.Recognition

instance (k G a z p q H L : Int) : Decidable (upperPair k G a z p q H L) :=
  inferInstanceAs (Decidable (_ ∧ _))

abbrev I (x : Fin n) : Int := x.val

theorem fin_ok (x : Fin n) : Digit n (I x) := by
  change 0≤(x.val : Int) ∧ (x.val : Int)<(n : Int)
  have := x.isLt; omega
def toFin {n : Nat} (x : Int) (h : Digit n x) : Fin n := ⟨x.toNat,by have := h.2; omega⟩
theorem i_toFin {x : Int} {n : Nat} (h : Digit n x) : I (toFin x h)=x :=
  Int.toNat_of_nonneg h.1

abbrev S (k m : Nat) := Option ((Fin k × Fin k) × Option (Fin m × Fin m))
def first (s : S k m) : Bool := s.isNone
def up (s : S k m) : Int × Int :=
  match s with | none => (0,0) | some ((a,z),_) => (I a,I z)
def unbound {m : Nat} : Option (Fin m × Fin m) → Option (Int × Int)
 | none => none
 | some (v,u) => some (I v,I u)
def low (s : S k m) : Option (Int × Int) :=
  match s with | none => some (0,0) | some (_,v) => unbound v

def inBounds (m : Nat) (pair : Option (Int × Int)) : Prop :=
  ∀ v u, pair=some (v,u) → Digit m v ∧ Digit m u

theorem encode_pair {m : Nat} {p : Option (Int × Int)} (h : inBounds m p) :
    ∃ s : Option (Fin m × Fin m), unbound s=p := by
  cases p with
  | none => exact ⟨none,rfl⟩
  | some pair =>
    obtain ⟨v,u⟩ := pair
    obtain ⟨hv,hu⟩ := h v u rfl
    exact ⟨some (toFin v hv,toFin u hu),by simp [unbound,i_toFin]⟩

theorem upper_bounds (s : S k m) (hk : 0<k) : Digit k (up s).1 ∧ Digit k (up s).2 := by
  cases s with
  | none => simp [up]; omega
  | some v => exact ⟨fin_ok v.1.1,fin_ok v.1.2⟩

theorem lower_bounds (s : S k m) (hm : 0<m) : inBounds m (low s) := by
  intro v u eq
  cases s with
  | none => simp [low] at eq; obtain ⟨rfl,rfl⟩ := eq; constructor <;> constructor <;> omega
  | some p =>
    rcases p with ⟨_,c⟩
    cases c with
    | none => simp [low,unbound] at eq
    | some xy =>
      simp [low,unbound] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨fin_ok _,fin_ok _⟩

def advance (m : Nat) (b : Int) (first : Bool) (c : Option (Int × Int)) (p q : Int) : Option (Int × Int) :=
  c.bind (fun vw => lowerNext m b first vw.1 vw.2 p q)

theorem advance_bounds (m : Nat) {b : Int} (hb : 0<b) (f : Bool) (c : Option (Int × Int)) (p q : Int) :
    inBounds m (advance m b f c p q) := by
  intro v' u' h
  cases c with
  | none => contradiction
  | some xy => exact (lower_next_iff hb |>.mp h).2

def Live (m : Nat) (b : Int) (f : Bool) (c : Option (Int × Int)) (w : Word) : Prop :=
  match c with | none => False | some (v,u) => Lower m b f v u w

theorem live_step {m : Nat} {b p q : Int} {f : Bool} {c : Option (Int × Int)} {w : Word}
    (hb : 0<b) (ct : inBounds m c) :
    Live m b f c (.wrap p w q) ↔ Live m b false (advance m b f c p q) w := by
  cases c with
  | none => rfl
  | some xy =>
    obtain ⟨v,u⟩ := xy
    have cs := ct v u rfl
    simp only [Live,advance,Option.bind_some,lower_wrap cs.1 cs.2]
    cases h : lowerNext m b f v u p q with
    | none =>
      change _ ↔ False
      constructor
      · rintro ⟨i,j,P,ip,jp,_⟩
        have t := (lower_next_iff hb).mpr ⟨P,ip,jp⟩
        rw [h] at t; contradiction
      · exact False.elim
    | some pair =>
      obtain ⟨i,j⟩ := pair
      change _ ↔ Lower _ _ _ i j w
      constructor
      · rintro ⟨i',j',P,ip,jp,l⟩
        have eq := (lower_next_iff hb).mpr ⟨P,ip,jp⟩
        rw [h] at eq
        cases eq; exact l
      · intro l
        obtain ⟨P,ip,jp⟩ := (lower_next_iff hb).mp h
        exact ⟨i,j,P,ip,jp,l⟩

/-- Direct reconstruction for admissible multipliers, with a finite fallback
outside that range. On paper parameters there is no scan of G² digit pairs. -/
def pairTest (k G : Nat) (f : Bool) (a z p q : Int) : Bool :=
  if 2≤k then
    let D : Int := (k:Int)*k-1
    let L := ((G:Int)*((k:Int)*a+q)-((k:Int)*p+z))/D
    let H := ((G:Int)*((k:Int)*q+a)-((k:Int)*z+p))/D
    decide (Q k G f a z p q H L)
  else decide (∃ H L : Fin G, Q k G f a z p q (I H) (I L))

theorem pairTest_iff {k G : Nat} {f : Bool} {a z p q : Int} :
    pairTest k G f a z p q=true ↔ ∃ H L : Int, Q k G f a z p q H L := by
  unfold pairTest
  split
  next hk =>
    dsimp only
    rw [decide_eq_true_eq]
    constructor
    · intro good; exact ⟨_,_,good⟩
    · rintro ⟨h,l,good⟩
      obtain ⟨lo,hi⟩ := (upper_pair_formulas (by omega : (2:Int)≤k)).mp good.2.2.2
      have pos : (k:Int)*k-1 ≠0 := by
        have := Int.mul_pos (show (0:Int)<(k:Int)-1 by omega) (show (0:Int)<(k:Int)+1 by omega)
        grind
      rw [←lo,←hi,Int.mul_ediv_cancel_left _ pos,Int.mul_ediv_cancel_left _ pos]
      exact good
  next _ =>
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨H,L,h⟩; exact ⟨I H,I L,h⟩
    · rintro ⟨H,L,h⟩
      exact ⟨toFin H h.1,toFin L h.2.1,by simpa [i_toFin] using h⟩

def centerTest (k G : Nat) (a z : Int) : Bool :=
  if 2≤k then
    let d := ((G:Int)*a-z)/((k:Int)-1)
    decide (Digit G d ∧ (k:Int)*d+z=d+(G:Int)*a)
  else decide (∃ d : Fin G,(k:Int)*(I d)+z=I d+(G:Int)*a)

theorem centerTest_iff {k G : Nat} {a z : Int} :
    centerTest k G a z=true ↔ ∃ x : Int, Digit G x ∧ (k:Int)*x+z=x+(G:Int)*a := by
  unfold centerTest
  split
  next hk =>
    dsimp only
    rw [decide_eq_true_eq]
    constructor
    · intro ok; exact ⟨_,ok⟩
    · rintro ⟨d,hd,eq⟩
      have num : (G:Int)*a-z=((k:Int)-1)*d := by grind
      have ne : (k:Int)-1≠0 := by omega
      rw [num,Int.mul_ediv_cancel_left _ ne]
      exact ⟨hd,eq⟩
  next _ =>
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨x,eq⟩; exact ⟨_,fin_ok x,eq⟩
    · rintro ⟨x,ok,eq⟩
      exact ⟨toFin x ok,by simpa [i_toFin] using eq⟩

def edge (G : Nat) (b : Int) (s t : S k m) : Bool :=
  match t with
  | none => false
  | some ((p,q),lc) =>
    pairTest k G (first s) (up s).1 (up s).2 (I p) (I q) &&
    decide (unbound lc=advance m b (first s) (low s) (I p) (I q))

def chosen (polarity : Bool) (P : Prop) : Prop := if polarity then P else ¬P
theorem chosen_congr (polarity : Bool) {P R : Prop} (e : P↔R) :
    chosen polarity P ↔ chosen polarity R := by cases polarity <;> simp [chosen,e]

def Result (G : Nat) (b : Int) (pol : Bool) (s : S k m) (w : Word) : Prop :=
  Upper k G (first s) (up s).1 (up s).2 w ∧ chosen pol (Live m b (first s) (low s) w)

def stopWord : Option (Fin k) → Word
 | none => .empty
 | some i => .single (I i)

def endUpper (G : Nat) (s : S k m) : Option (Fin k) → Bool
 | none => !(first s) && centerTest k G (up s).1 (up s).2
 | some x => pairTest k G (first s) (up s).1 (up s).2 (I x) (I x)

theorem endUpper_iff {G : Nat} {s : S k m} (hk : 0<k) (x : Option (Fin k)) :
    endUpper G s x=true ↔ Upper k G (first s) (up s).1 (up s).2 (stopWord x) := by
  have ⟨ha,hz⟩ := upper_bounds s hk
  cases x with
  | some x =>
    rw [endUpper,stopWord,upper_one ha hz,pairTest_iff,and_iff_right (fin_ok x)]
  | none =>
    simp only [stopWord,endUpper,Bool.and_eq_true,Bool.not_eq_true',centerTest_iff,upper_empty ha hz]

def endLower (b : Int) (s : S k m) (x : Option (Fin k)) : Bool :=
  match low s with
  | none => false
  | some (v,u) => match x with
    | none => !(first s) && decide (v=u)
    | some x => decide (Digit b (I x) ∧ (first s = true → 0<I x) ∧
                          (m : Int)*I x+u=I x+b*v)

theorem endLower_iff {b : Int} {s : S k m} (hm : 0<m) (x : Option (Fin k)) :
    endLower b s x=true ↔ Live m b (first s) (low s) (stopWord x) := by
  cases h : low s with
  | none => simp [endLower,h,Live]
  | some xy =>
    obtain ⟨v,u⟩ := xy
    obtain ⟨hv,hu⟩ := lower_bounds s hm v u h
    cases x with
    | none => simp [endLower,h,Live,stopWord,lower_empty hu]
    | some x => simp only [endLower,h,Live,stopWord,lower_one hv hu,decide_eq_true_eq]

def terminalAt (G : Nat) (b : Int) (pol : Bool) (s : S k m) (x : Option (Fin k)) : Bool :=
  endUpper G s x && (endLower b s x == pol)
theorem terminalAt_iff {G : Nat} {b : Int} {pol : Bool} {s : S k m}
    (hk : 0<k) (hm : 0<m) (x : Option (Fin k)) :
    terminalAt G b pol s x=true ↔ Result G b pol s (stopWord x) := by
  cases pol
  · simp [terminalAt,Result,chosen,endUpper_iff hk,← endLower_iff hm]
  · simp [terminalAt,Result,chosen,endUpper_iff hk,← endLower_iff hm]

def terminal (G : Nat) (b : Int) (pol : Bool) (s : S k m) : Bool :=
  terminalAt G b pol s none || (List.finRange k).any (fun x => terminalAt G b pol s (some x))

theorem terminal_iff {G : Nat} {b : Int} {pol : Bool} {s : S k m}
    (hk : 0<k) (hm : 0<m) :
    terminal G b pol s=true ↔ ∃ x : Option (Fin k), Result G b pol s (stopWord x) := by
  simp only [terminal,Bool.or_eq_true,List.any_eq_true,terminalAt_iff hk hm]
  constructor
  · rintro (h | ⟨x,_,h⟩)
    · exact ⟨none,h⟩
    · exact ⟨some x,h⟩
  · rintro ⟨x,h⟩
    cases x with
    | none => exact .inl h
    | some y => exact .inr ⟨y,List.mem_finRange y,h⟩

end CarryInheritance.Recognition
