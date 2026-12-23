import SymmetricCarries

/-! Positional-numeral bridge for the symmetric-carry certificate.
This independent file starts with the numeral equality, computes all carries
by ordinary Euclidean division, proves their bounds and mirrored digit
equations, and applies the unrestricted classification. -/
namespace SymmetricCarries

/-- Value of `len` consecutive digits from the least significant end,
starting at position `j`. -/
def numeralAt (b : Int) (a : Int → Int) (j : Int) : Nat → Int
  | 0 => 0
  | k+1 => a j + b * numeralAt b a (j+1) k

def reversedDigits (N : Int) (a : Int → Int) (j : Int) : Int := a (N-1-j)

/-- Actual incoming carry, as computed by repeated integer division. -/
def schoolCarry (m b : Int) (input : Int → Int) : Nat → Int
  | 0 => 0
  | k+1 => (m * input k + schoolCarry m b input k) / b

def canonicalCarries (L : Nat) (m b : Int) (a : Int → Int) (j : Int) : Int :=
  schoolCarry m b (reversedDigits (L : Int) a) j.toNat

/-- Pure digit assumptions; no carry hypothesis occurs here. -/
structure ValidDigits (L : Nat) (m b : Int) (a : Int → Int) : Prop where
  length_ge : 2 ≤ L
  multiplier_ge : 2 ≤ m
  multiplier_lt_base : m < b
  units_pos : 0 < a 0
  leading_pos : 0 < a ((L : Int)-1)
  digit : ∀ j, 0 ≤ j → j < (L : Int) → 0 ≤ a j ∧ a j < b

def ReversalProduct (L : Nat) (m b : Int) (a : Int → Int) : Prop :=
  m * numeralAt b (reversedDigits (L : Int) a) 0 L = numeralAt b a 0 L

theorem one_digit_impossible (x m : Int) (hx : 0 < x) (hm : 2 ≤ m) : m*x ≠ x := by
  have h := Int.mul_lt_mul_of_pos_right (show 1 < m by omega) hx
  simp at h
  omega

/-- Telescoping the column equations gives the ordinary equality of
the two base-b numerals. -/
theorem columns_imply_reversal_product {L : Nat} {m b : Int} {a c : Int → Int}
    (H : Columns (L : Int) m b a c) : ReversalProduct L m b a := by
  have walk (t : Nat) : ∀ j : Int, 0 ≤ j → j + (t : Int) = (L : Int) →
      m*numeralAt b (reversedDigits (L : Int) a) j t + c j = numeralAt b a j t := by
    induction t with
    | zero =>
      intro j hj hL
      have h : j = (L : Int) := by omega
      subst j
      simp [numeralAt, H.final_zero]
    | succ t ih =>
      intro j hj hL
      have tail := ih (j+1) (by omega) (by omega)
      have one := H.column j hj (by omega)
      have e := congrArg (fun x : Int => b*x) tail
      simp only [numeralAt,reversedDigits]
      grind
  have g := walk L 0 (by omega) (by omega)
  simpa [H.first_zero, ReversalProduct] using g

/-- From only actual numeral equality and valid digits, the ordinary
division algorithm supplies the exact column model, including both
boundary carries and every numerical carry bound. -/
theorem reversal_product_gives_columns {L : Nat} {m b : Int} {a : Int → Int}
    (H : ValidDigits L m b a) (prod : ReversalProduct L m b a) :
    Columns (L : Int) m b a (canonicalCarries L m b a) := by
  let r := reversedDigits (L : Int) a
  let C := schoolCarry m b r
  have hm := H.multiplier_ge
  have hmb := H.multiplier_lt_base
  have length := H.length_ge
  have bp : 0 < b := by omega
  have step (i t : Nat) (hi : i < L)
      (e : m * numeralAt b r i (t+1) + C i = numeralAt b a i (t+1)) :
      (m*r i+C i = a i+b*C (i+1)) ∧
      (m*numeralAt b r ((i : Int)+1) t+C (i+1) =
       numeralAt b a ((i : Int)+1) t) := by
    have bounds := H.digit i (by omega) (by omega)
    simp only [numeralAt] at e
    let x := numeralAt b r ((i : Int)+1) t
    let y := numeralAt b a ((i : Int)+1) t
    have eq : m*r i+C i = a i+b*(y-m*x) := by dsimp [x,y]; grind
    have newc : C (i+1) = y-m*x := by
      change (m*r i+C i)/b = y-m*x
      rw [eq, Int.add_mul_ediv_left _ _ (by omega),
          Int.ediv_eq_zero_of_lt bounds.1 bounds.2, Int.zero_add]
    constructor
    · rwa [newc]
    · change m*x+C (i+1)=y
      rw [newc]
      omega
  have inv (i : Nat) (bound : i ≤ L) :
      m*numeralAt b r i (L-i) + C i = numeralAt b a i (L-i) := by
    induction i with
    | zero => simpa [r,C,schoolCarry,ReversalProduct] using prod
    | succ k ih =>
      have h₀ := ih (by omega)
      have diff : L-k=(L-(k+1))+1 := by omega
      rw [diff] at h₀
      have p := (step k (L-(k+1)) (by omega) h₀).2
      simpa using p
  have endc : C L=0 := by
    have e := inv L (by omega)
    simpa [numeralAt] using e
  have bounds (i : Nat) (bound : i ≤ L) : 0 ≤ C i ∧ C i ≤ m-1 := by
    induction i with
    | zero =>
      change 0 ≤ (0:Int) ∧ (0:Int) ≤ m-1
      omega
    | succ i ih =>
      have old := ih (by omega)
      have digit := H.digit ((L : Int)-1-(i : Int)) (by omega) (by omega)
      change 0 ≤ r i ∧ r i < b at digit
      have np := Int.mul_nonneg (show 0 ≤ m by omega) digit.1
      have mp := Int.mul_le_mul_of_nonneg_left (show r i ≤ b-1 by omega) (show 0 ≤ m by omega)
      have lim : m*r i + C i < m*b := by grind
      change 0 ≤ (m*r i+C i)/b ∧ (m*r i+C i)/b ≤ m-1
      have d := Int.ediv_lt_of_lt_mul bp lim
      exact ⟨Int.ediv_nonneg (by omega) (by omega), by omega⟩
  refine { length_ge := by omega, multiplier_ge := hm, multiplier_lt_base := hmb,
           units_pos := H.units_pos, leading_pos := H.leading_pos, digits := H.digit,
           first_zero := ?_, final_zero := ?_, carries := ?_, column := ?_ }
  · rfl
  · simpa [canonicalCarries,r,C] using endc
  · intro j hj₀ hjN
    exact bounds j.toNat (by omega)
  · intro j hj₀ hjN
    have e := inv j.toNat (by omega)
    have diff : L-j.toNat=(L-(j.toNat+1))+1 := by omega
    rw [diff] at e
    have p := (step j.toNat (L-(j.toNat+1)) (by omega) e).1
    have cast : (j.toNat : Int)=j := Int.toNat_of_nonneg hj₀
    have cast' : (j+1).toNat=j.toNat+1 := by omega
    simpa only [canonicalCarries, cast', r, reversedDigits, C, cast] using p

/-- The principal classification starting with a place-value equality,
not an assumed list of carries or an assumed multiplication algorithm. -/
theorem numeral_symmetric_iff_dvd {L : Nat} {m b : Int} {a : Int → Int}
    (H : ValidDigits L m b a) (prod : ReversalProduct L m b a) :
    Symmetric (L : Int) (canonicalCarries L m b a) ↔ m+1 ∣ b :=
  symmetric_iff_dvd (reversal_product_gives_columns H prod)

theorem numeral_carries_and_digits {L : Nat} {m b : Int} {a : Int → Int}
    (H : ValidDigits L m b a) (prod : ReversalProduct L m b a)
    (hs : Symmetric (L : Int) (canonicalCarries L m b a)) :
    (∀ j, 0 ≤ j → j ≤ (L : Int) →
      canonicalCarries L m b a j=0 ∨ canonicalCarries L m b a j=m-1) ∧
    Int.gcd (a 0) (a 1) = 1 :=
  ⟨carry_is_zero_or_max (reversal_product_gives_columns H prod) hs,
   unit_pair_gcd_one (reversal_product_gives_columns H prod) hs⟩

#print axioms one_digit_impossible
#print axioms columns_imply_reversal_product
#print axioms reversal_product_gives_columns
#print axioms numeral_symmetric_iff_dvd
#print axioms numeral_carries_and_digits

end SymmetricCarries
