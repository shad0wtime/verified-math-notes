import PositionalNumerals

/-!
# Failure of carry inheritance
Digit lists in the named finite examples are most significant first.
The general definitions and lifting theorem use the usual units-first
indices. No search, external arithmetic oracle, or finite approximation to
the quantified number of bases or the lower multiplier is assumed.
-/

namespace CarryInheritance
open SymmetricCarries

/-- An actual numeral, not a carry-only model. -/
def Palintiple (L : Nat) (m b : Int) (a : Int → Int) : Prop :=
  ValidDigits L m b a ∧ ReversalProduct L m b a

/-- Put the internal carries in the original numeral's order, highest first.
The two boundary zeros are removed, but any zeros inside are retained. -/
def inside (L : Nat) (c : Int → Int) : List Int :=
  List.ofFn (n := L-1) (fun i => c ((L : Int)-1-(i.val : Int)))

/-- Carries obtained from the actual numeral by ordinary successive divisions. -/
def carryWord (L : Nat) (m b : Int) (a : Int → Int) : List Int :=
  inside L (canonicalCarries L m b a)

/-- Read an MSB-first digit list at a units-first index on its valid interval. -/
def listDigit (digits : List Int) (j : Int) : Int :=
  digits.reverse[j.toNat]?.getD 0

def WordPal (m b : Int) (w : List Int) : Prop :=
  Palintiple w.length m b (listDigit w)

/-- A family member inherits the fixed lower multiplier and base. -/
def Inherits (L : Nat) (k G : Int) (a : Int → Int) (m b : Int) : Prop :=
  WordPal m b (carryWord L k G a)

theorem pal_of_columns {L : Nat} {m b : Int} {a c : Int → Int}
    (h : Columns (L : Int) m b a c) : Palintiple L m b a :=
  ⟨⟨by have := h.length_ge; omega, h.multiplier_ge, h.multiplier_lt_base,
     h.units_pos, h.leading_pos, h.digits⟩, columns_imply_reversal_product h⟩

/-- A legal column certificate has the unique carries obtained by division.
This also justifies using the same carry word after a change of base. -/
theorem columns_are_canonical {L : Nat} {k G : Int} {a c : Int → Int}
    (h : Columns (L : Int) k G a c) (j : Int) (hj : 0 ≤ j) (hL : j ≤ (L : Int)) :
    canonicalCarries L k G a j = c j := by
  have hp : 0 < G := by have := h.multiplier_ge; have := h.multiplier_lt_base; omega
  have go (i : Nat) (hi : i ≤ L) :
      schoolCarry k G (reversedDigits (L : Int) a) i = c i := by
    induction i with
    | zero => simpa [schoolCarry] using h.first_zero.symm
    | succ i ih =>
      have col := h.column (i : Int) (by omega) (by omega)
      have ad := h.digits (i : Int) (by omega) (by omega)
      simp only [schoolCarry, reversedDigits, ih (by omega)]
      rw [col, Int.add_mul_ediv_left _ _ (by omega),
          Int.ediv_eq_zero_of_lt ad.1 ad.2, Int.zero_add]
      congr 1
  have eq := go j.toNat (by omega)
  simpa [canonicalCarries, Int.toNat_of_nonneg hj] using eq

theorem identified_carry_word {L : Nat} {k G : Int} {a c : Int → Int}
    (h : Columns (L : Int) k G a c) :
    carryWord L k G a = inside L c := by
  unfold carryWord inside
  apply congrArg List.ofFn
  funext i
  have hi := i.isLt
  exact columns_are_canonical h _ (by omega) (by omega)

/-- The coefficient added to digit j in a fixed-carry base lift. -/
def liftCoefficient (N k : Int) (c : Int → Int) (j : Int) : Int :=
  k*c (N-j) + c (j+1)

def liftedDigit (N k t : Int) (a c : Int → Int) (j : Int) : Int :=
  a j + t*liftCoefficient N k c j

/-- Fixed-carry lifting works for arbitrary admissible length, multiplier,
base, digit and carry data, and arbitrary nonnegative integer shift. -/
theorem fixed_carry_lift {N k G t : Int} {a c : Int → Int}
    (h : Columns N k G a c) (ht : 0 ≤ t) :
    Columns N k (G+t*(k*k-1)) (liftedDigit N k t a c) c := by
  have hk := h.multiplier_ge
  have hN := h.length_ge
  have hG := h.multiplier_lt_base
  have kp : 0 ≤ k := by omega
  have hm : 0 ≤ k*k-1 := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) kp
    grind
  have newbase := Int.mul_nonneg ht hm
  have bounds (j : Int) (hj : 0 ≤ j) (hjN : j < N) :
      0 ≤ liftCoefficient N k c j ∧ liftCoefficient N k c j ≤ k*k-1 := by
    have r := h.carries (N-j) (by omega) (by omega)
    have s := h.carries (j+1) (by omega) (by omega)
    have l := Int.mul_nonneg kp r.1
    have u := Int.mul_le_mul_of_nonneg_left r.2 kp
    unfold liftCoefficient
    grind
  have posDigit (j : Int) (j0 : 0 ≤ j) (jN : j < N) (p : 0 < a j) :
      0 < liftedDigit N k t a c j := by
    have z := Int.mul_nonneg ht (bounds j j0 jN).1
    unfold liftedDigit
    omega
  refine { length_ge := hN, multiplier_ge := hk, multiplier_lt_base := by omega,
           units_pos := posDigit 0 (by omega) (by omega) h.units_pos,
           leading_pos := posDigit (N-1) (by omega) (by omega) h.leading_pos,
           digits := ?_, first_zero := h.first_zero, final_zero := h.final_zero,
           carries := h.carries, column := ?_ }
  · intro j j0 jN
    have d := h.digits j j0 jN
    have q := bounds j j0 jN
    have z := Int.mul_nonneg ht q.1
    have up := Int.mul_le_mul_of_nonneg_left q.2 ht
    unfold liftedDigit
    omega
  · intro j j0 jN
    have col := h.column j j0 jN
    simp only [liftedDigit, liftCoefficient, show N-(N-1-j)=j+1 by omega,
      show N-1-j+1=N-j by omega]
    grind

/-- The lift phrased solely in terms of the original positional-numeral
object and the unique grade-school carry word. -/
theorem actual_numeral_lift {L : Nat} {k G t : Int} {a : Int → Int}
    (h : Palintiple L k G a) (ht : 0 ≤ t) :
    ∃ a', Palintiple L k (G+t*(k*k-1)) a' ∧
      carryWord L k (G+t*(k*k-1)) a' = carryWord L k G a := by
  have hcol := reversal_product_gives_columns h.1 h.2
  have hnew := fixed_carry_lift hcol ht
  exact ⟨_, pal_of_columns hnew, identified_carry_word hnew⟩

/-- A bounded presentation of exactly the Columns fields, so concrete
certificates check via kernel reduction of finite propositions. -/
abbrev FiniteColumns (L : Nat) (k G : Int) (a c : Int → Int) : Prop :=
  2 ≤ L ∧ 2 ≤ k ∧ k < G ∧ 0 < a 0 ∧ 0 < a ((L : Int)-1) ∧
  c 0 = 0 ∧ c L = 0 ∧
  (∀ i : Fin L, 0 ≤ a i.val ∧ a i.val < G ∧
     k*a ((L : Int)-1-(i.val : Int))+c i.val = a i.val+G*c ((i.val : Int)+1)) ∧
  (∀ i : Fin (L+1), 0 ≤ c i.val ∧ c i.val ≤ k-1)

theorem columns_from_finite {L : Nat} {k G : Int} {a c : Int → Int}
    (H : FiniteColumns L k G a c) : Columns (L : Int) k G a c := by
  obtain ⟨len,km,kG,d0,dL,c0,cL,data,cs⟩ := H
  refine ⟨by omega,km,kG,d0,dL,?_,c0,cL,?_,?_⟩
  · intro j j0 jL
    have e := data ⟨j.toNat, by omega⟩
    simpa [Int.toNat_of_nonneg j0] using And.intro e.1 e.2.1
  · intro j j0 jL
    simpa [Int.toNat_of_nonneg j0] using cs ⟨j.toNat, by omega⟩
  · intro j j0 jL
    have e := data ⟨j.toNat, by omega⟩
    simpa [Int.toNat_of_nonneg j0] using e.2.2

def A : List Int := [37842,15076875,23654402,7]
def B : List Int := [37842,15093093,1875748,1666986,13332874,6300208,
  12332973,4974769,7699754,5974670,9025193,10607889,8025292,9266232,
  25208569,23654405,7]
def U : List Int := [4375,2788,7]
def V : List Int := [4375,4663,1714,1484,1962,1669,1105,1424,920,2281,
  1165,2466,308,346,2791,7]

/-- Reinsert both boundary zeros into an MSB-first internal carry list. -/
def fullCarry (w : List Int) : Int → Int := listDigit (0 :: w ++ [0])

private theorem colA : Columns (4:Int) 4781 25846085 (listDigit A) (fullCarry U) :=
  columns_from_finite (L := 4) (by decide)
private theorem colB : Columns (17:Int) 4781 25846085 (listDigit B) (fullCarry V) :=
  columns_from_finite (L := 17) (by decide)
private theorem colU : Columns (3:Int) 577 4781 (listDigit U) (fullCarry [336,528]) :=
  columns_from_finite (L := 3) (by decide)

theorem witness_products :
    Palintiple 4 4781 25846085 (listDigit A) ∧
    Palintiple 17 4781 25846085 (listDigit B) :=
  ⟨pal_of_columns (L := 4) colA, pal_of_columns (L := 17) colB⟩

theorem witness_words :
    carryWord 4 4781 25846085 (listDigit A) = U ∧
    carryWord 17 4781 25846085 (listDigit B) = V := by
  constructor
  · exact (identified_carry_word (L := 4) colA).trans (by decide)
  · exact (identified_carry_word (L := 17) colB).trans (by decide)

theorem good_lower : WordPal 577 4781 U :=
  pal_of_columns (L := 3) colU

/-- The entire lower numeral is not divisible by its reversal. This rules
out *every* candidate at once; it is not merely a failed trial at 577. -/
theorem bad_lower : ∀ m : Int, ¬ WordPal m 4781 V := by
  let f := listDigit V
  let n := numeralAt 4781 f 0 16
  let r := numeralAt 4781 (reversedDigits 16 f) 0 16
  have nondiv : ¬ r ∣ n := by decide
  intro m h
  have prod : m*r = n := h.2
  exact nondiv ⟨m, by rw [← prod, Int.mul_comm]⟩

/-- Main theorem of the manuscript: ordinary positional numerals at every
listed base with the *same* upper multiplier as the lower base. Their
actual complete internal carry words are the two explicit words U and V;
one inherits, and the other fails for every lower multiplier. -/
theorem counterexample_in_every_lifted_base (t : Nat) :
    let G : Int := 25846085 + 22857960*(t : Int)
    ∃ a b : Int → Int,
      Palintiple 4 4781 G a ∧ Palintiple 17 4781 G b ∧
      carryWord 4 4781 G a = U ∧ carryWord 17 4781 G b = V ∧
      Inherits 4 4781 G a 577 4781 ∧
      ∀ m : Int, ¬ Inherits 17 4781 G b m 4781 := by
  dsimp only
  let t' : Int := t
  have ht : 0 ≤ t' := by omega
  have e : 25846085+t'*(4781*4781-1) = 25846085+22857960*(t : Int) := by
    dsimp [t']; omega
  obtain ⟨a,ha,wa⟩ := actual_numeral_lift witness_products.1 ht
  obtain ⟨b,hb,wb⟩ := actual_numeral_lift witness_products.2 ht
  rw [e] at ha wa hb wb
  have qa := wa.trans witness_words.1
  have qb := wb.trans witness_words.2
  refine ⟨a,b,ha,hb,qa,qb,?_,?_⟩
  · simpa [Inherits,qa] using good_lower
  · simpa [Inherits,qb] using bad_lower

/-- The explicit negation of the proposed universal inheritance implication.
The existence of one successful member is part of the premise. -/
theorem equal_upper_multiplier_lower_base_not_sufficient :
    ¬ (∀ (k G m : Int), 2 ≤ k → k < G → 2 ≤ m → m < k →
      (∃ (L : Nat) (a : Int → Int), Palintiple L k G a ∧ Inherits L k G a m k) →
      ∀ (L : Nat) (a : Int → Int), Palintiple L k G a →
        ∃ m' : Int, Inherits L k G a m' k) := by
  intro univ
  obtain ⟨a,b,ha,hb,_,_,ga,bb⟩ := counterexample_in_every_lifted_base 0
  obtain ⟨m,hm⟩ := univ 4781 25846085 577 (by decide) (by decide) (by decide)
    (by decide) ⟨4,a,ha,ga⟩ 17 b hb
  exact bb m hm

#print axioms columns_are_canonical
#print axioms identified_carry_word
#print axioms fixed_carry_lift
#print axioms actual_numeral_lift
#print axioms columns_from_finite
#print axioms witness_products
#print axioms witness_words
#print axioms good_lower
#print axioms bad_lower
#print axioms counterexample_in_every_lifted_base
#print axioms equal_upper_multiplier_lower_base_not_sufficient

end CarryInheritance
