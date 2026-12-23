import Std

/-!
# Symmetric carries in a reversed multiplication

All indices and digit values are integers. Total functions `a` and `c` allow
ordinary subtraction at reflected indices; only their values in the indicated
finite intervals occur in any hypothesis. Original incoming carries are the
ones at positions 0,...,N-1, **not** the final outgoing zero at N.
-/

namespace SymmetricCarries

/-- Units-first base-b column multiplication of a digit string by the
reversal of that same string, with the conventional carry bounds.  The
one-digit case is excluded: a positive single digit cannot be a nontrivial
multiple of itself. -/
structure Columns (N m b : Int) (a c : Int → Int) : Prop where
  length_ge : 2 ≤ N
  multiplier_ge : 2 ≤ m
  multiplier_lt_base : m < b
  units_pos : 0 < a 0
  leading_pos : 0 < a (N - 1)
  digits : ∀ j, 0 ≤ j → j < N → 0 ≤ a j ∧ a j < b
  first_zero : c 0 = 0
  final_zero : c N = 0
  carries : ∀ j, 0 ≤ j → j ≤ N → 0 ≤ c j ∧ c j ≤ m - 1
  column : ∀ j, 0 ≤ j → j < N →
    m * a (N - 1 - j) + c j = a j + b * c (j + 1)

def Symmetric (N : Int) (c : Int → Int) : Prop :=
  ∀ j, 0 ≤ j → j < N → c j = c (N - 1 - j)

private theorem cancelPos {t x y : Int} (ht : 0 < t) (h : t*x = t*y) :
    x = y := by
  by_cases h₁ : x < y
  · have := Int.mul_lt_mul_of_pos_left h₁ ht
    omega
  · by_cases h₂ : y < x
    · have := Int.mul_lt_mul_of_pos_left h₂ ht
      omega
    · omega

/-- An integer homogeneous operator cannot shrink an integer vector by a
positive factor strictly less than 1. Its first positive coordinate would
give an infinite strictly decreasing sequence of positive integers. -/
private theorem noShrink {ι : Type} (T : (ι → Int) → ι → Int)
    (hom : ∀ (s : Int) (u : ι → Int) (j : ι),
      T (fun t => s * u t) j = s * T u j)
    (n k : Int) (hk : 0 < k) (hkn : k < n) (i : ι)
    (u : ι → Int) (hp : 0 < u i)
    (he : ∀ j, n * T u j = k * u j) : False := by
  have hn : 0 < n := by omega
  have eqi := he i
  have hp' : 0 < T u i := by
    by_cases h : 0 < T u i
    · exact h
    · have h₁ := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ n by omega)
          (show T u i ≤ 0 by omega)
      have h₂ := Int.mul_pos hk hp
      omega
  have smaller : T u i < u i := by
    by_cases h : T u i < u i
    · exact h
    · have h₁ := Int.mul_le_mul_of_nonneg_left (show u i ≤ T u i by omega)
          (show 0 ≤ n by omega)
      have h₂ := Int.mul_lt_mul_of_pos_right hkn hp
      omega
  have hx : (fun j => n * T u j) = (fun j => k * u j) := funext he
  have he' (j : ι) : n * T (T u) j = k * T u j := by
    calc
      n * T (T u) j = T (fun t => n * T u t) j := (hom n (T u) j).symm
      _ = T (fun t => k * u t) j := congrArg (fun v => T v j) hx
      _ = k * T u j := hom k u j
  exact noShrink T hom n k hk hkn i (T u) hp' he'
termination_by (u i).toNat
decreasing_by omega

private theorem paired {N m b : Int} {a c : Int → Int} (H : Columns N m b a c)
    (j : Int) (hj₀ : 0 ≤ j) (hjN : j < N) :
    (m*m - 1) * a j = b * (m * c (N-j) + c (j+1)) -
      (m * c (N-1-j) + c j) := by
  have e₁ := H.column j hj₀ hjN
  have e₂ := H.column (N-1-j) (by omega) (by omega)
  rw [show N-1-(N-1-j) = j by omega, show N-1-j+1 = N-j by omega] at e₂
  have h₃ := congrArg (fun x : Int => m*x) e₂
  grind

private def cut (N : Int) (c : Int → Int) (j : Int) : Int :=
  if 0 ≤ j ∧ j < N then c j else 0

private theorem reduced {N m b : Int} {a c : Int → Int}
    (H : Columns N m b a c) (hs : Symmetric N c)
    (j : Int) (hj₀ : 0 ≤ j) (hjN : j < N) :
    (m*m-1)*a j =
      b*(m*cut N c (j-1) + cut N c (j+1)) - (m+1)*cut N c j := by
  have hprev : c (N-j) = cut N c (j-1) := by
    by_cases z : j = 0
    · subst j
      simp [cut, H.final_zero]
    · have hr : 0 ≤ j-1 ∧ j-1 < N := by omega
      rw [show cut N c (j-1) = c (j-1) from ite_eq_left hr]
      simpa only [show N-1-(j-1)=N-j by omega] using (hs (j-1) hr.1 hr.2).symm
  have hnext : c (j+1) = cut N c (j+1) := by
    by_cases z : j+1=N
    · rw [z, H.final_zero]
      simp [cut]
    · have hr : 0 ≤ j+1 ∧ j+1 < N := by omega
      simp [cut, hr]
  have mid : cut N c j = c j := ite_eq_left ⟨hj₀,hjN⟩
  have p := paired H j hj₀ hjN
  rw [hprev, hnext, ← hs j hj₀ hjN] at p
  rw [mid]
  grind

private def op (N m : Int) (a : Int → Int) (v : Int → Int) (j : Int) : Int :=
  if 0 ≤ j ∧ j < N then a 0 * (m * v (j-1) + v (j+1)) - a j * v 1 else 0

/-- Strong necessity: the units digit is exactly b/(m+1) and the first
positive carry is the maximum possible carry. -/
theorem symmetric_forces_units {N m b : Int} {a c : Int → Int}
    (H : Columns N m b a c) (hs : Symmetric N c) :
    c 1 = m-1 ∧ b = (m+1)*a 0 := by
  have hn := H.length_ge
  have hm := H.multiplier_ge
  have hb := H.multiplier_lt_base
  have hA := H.units_pos
  have r₀ := reduced H hs 0 (by omega) (by omega)
  have hz : (m*m-1)*a 0 = b*c 1 := by
    simpa [cut, show (0:Int)<N by omega, show (1:Int)<N by omega, H.first_zero] using r₀
  have hd : 0 < m*m-1 := by
    have t := Int.mul_pos (show 0 < m-1 by omega) (show 0 < m+1 by omega)
    grind
  have ck_pos : 0 < c 1 := by
    by_cases hh : 0 < c 1
    · exact hh
    · have t := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b by omega)
          (show c 1 ≤ 0 by omega)
      have s := Int.mul_pos hd hA
      omega
  have hom (s : Int) (v : Int → Int) (j : Int) :
      op N m a (fun t => s*v t) j = s * op N m a v j := by
    by_cases hr : 0 ≤ j ∧ j < N <;> simp [op, hr] <;> grind
  have hcut1 : cut N c 1 = c 1 := ite_eq_left (by omega)
  have he (j : Int) : (m-1) * op N m a (cut N c) j = c 1 * cut N c j := by
    by_cases hr : 0 ≤ j ∧ j < N
    · have R := reduced H hs j hr.1 hr.2
      simp only [op, ite_eq_left hr, hcut1]
      apply cancelPos (show 0 < m+1 by omega)
      have e₁ := congrArg (fun x : Int => x * (m*cut N c (j-1) + cut N c (j+1))) hz
      have e₂ := congrArg (fun x : Int => x*c 1) R
      grind
    · simp [op, cut, hr]
  have hcu := H.carries 1 (by omega) (by omega)
  have hc : c 1 = m-1 := by
    by_cases h : c 1 < m-1
    · exact False.elim (noShrink (op N m a) hom (m-1) (c 1) ck_pos h 1 (cut N c)
        (by rwa [hcut1]) he)
    · omega
  refine ⟨hc, ?_⟩
  rw [hc] at hz
  apply cancelPos (show 0 < m-1 by omega)
  grind

/-- Converse, without any assumption of carry symmetry. -/
theorem base_divisible_forces_symmetry {N m b : Int} {a c : Int → Int}
    (H : Columns N m b a c) (hab : m+1 ∣ b) : Symmetric N c := by
  obtain ⟨q, hq⟩ := hab
  intro j hj₀ hjN
  have hm := H.multiplier_ge
  have cp := H.carries j hj₀ (by omega)
  have cr := H.carries (N-1-j) (by omega) (by omega)
  have eq := paired H j hj₀ hjN
  let w := q*(m*c (N-j)+c (j+1)) - (m-1)*a j - c (N-1-j)
  have dw : c j - c (N-1-j) = (m+1)*w := by
    dsimp [w]
    rw [hq] at eq
    grind
  have w₀ : w = 0 := by
    by_cases hp : 0 < w
    · have t := Int.mul_le_mul_of_nonneg_left (show 1 ≤ w by omega) (show 0 ≤ m+1 by omega)
      simp at t
      omega
    · by_cases hneg : w < 0
      · have t := Int.mul_le_mul_of_nonneg_left (show w ≤ -1 by omega) (show 0 ≤ m+1 by omega)
        simp at t
        omega
      · omega
  rw [w₀, Int.mul_zero] at dw
  omega

/-- The complete all-base equivalence for every existing palintiple. -/
theorem symmetric_iff_dvd {N m b : Int} {a c : Int → Int}
    (H : Columns N m b a c) : Symmetric N c ↔ m+1 ∣ b := by
  constructor
  · intro h
    exact ⟨a 0, (symmetric_forces_units H h).2⟩
  · exact base_divisible_forces_symmetry H

#print axioms symmetric_forces_units
#print axioms base_divisible_forces_symmetry
#print axioms symmetric_iff_dvd

end SymmetricCarries

/-!
# Stronger conclusion
This section proves the remaining carry-shape and digit-primitivity claims.
It is a separate checkpoint; the earlier source is unchanged.
-/
namespace SymmetricCarries

private theorem normalized {N m b : Int} {a c : Int → Int}
    (H : Columns N m b a c) (hs : Symmetric N c)
    (j : Int) (hj₀ : 0 ≤ j) (hjN : j < N) :
    (m-1)*a j =
      a 0*(m*cut N c (j-1)+cut N c (j+1)) - cut N c j := by
  have eq := reduced H hs j hj₀ hjN
  rw [(symmetric_forces_units H hs).2] at eq
  have hm := H.multiplier_ge
  apply cancelPos (show 0 < m+1 by omega)
  grind

/-- A finite modular recurrence. Starting from positions zero and one, a
power of q annihilates every coordinate modulo n. The recurrence then lets
us remove one factor q simultaneously from every coordinate until all are zero
modulo n. No unjustified inversion modulo a composite modulus is needed. -/
private theorem annihilate (N n m q : Int) (a u : Int → Int)
    (start : u 0 = 0) (next : u 1 = n)
    (out : ∀ j, j < 0 ∨ N ≤ j → u j = 0)
    (recurrence : ∀ j, 0 ≤ j → j < N →
      n*a j = q*(m*u (j-1)+u (j+1)) - u j) :
    ∀ j, n ∣ u j := by
  have pre (k : Nat) : ∀ j : Int, 0 ≤ j → j < N → j ≤ (k : Int)+1 →
      n ∣ q^k * u j := by
    induction k with
    | zero =>
      intro j j₀ jN bound
      have cases : j = 0 ∨ j = 1 := by omega
      rcases cases with h | h <;> subst j
      · simp [start]
      · simp [next]
    | succ k ih =>
      intro j j₀ jN bound
      rw [Int.pow_succ]
      by_cases h : j ≤ (k : Int)+1
      · obtain ⟨x,hx⟩ := ih j j₀ jN h
        refine ⟨q*x, ?_⟩
        have eq := congrArg (fun t : Int => q*t) hx
        grind
      · have jp : 0 ≤ j-1 := by omega
        obtain ⟨x,hx⟩ := ih (j-1) jp (by omega) (by omega)
        obtain ⟨y,hy⟩ := ih (j-2) (by omega) (by omega) (by omega)
        have eq := recurrence (j-1) jp (by omega)
        rw [show j-1-1 = j-2 by omega, show j-1+1 = j by omega] at eq
        refine ⟨q^k*a (j-1) + x - q*m*y, ?_⟩
        have e := congrArg (fun t : Int => q^k*t) eq
        have ey := congrArg (fun t : Int => q*m*t) hy
        grind
  have strip (k : Nat) : (∀ j, n ∣ q^k * u j) → ∀ j, n ∣ u j := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro all
      apply ih
      intro j
      by_cases hr : 0 ≤ j ∧ j < N
      · obtain ⟨x,hx⟩ := all (j-1)
        obtain ⟨y,hy⟩ := all (j+1)
        rw [Int.pow_succ] at hx hy
        have eq := recurrence j hr.1 hr.2
        refine ⟨m*x+y-q^k*a j, ?_⟩
        have e := congrArg (fun t : Int => q^k*t) eq
        have ex := congrArg (fun t : Int => m*t) hx
        grind
      · have h₀ := out j (by omega)
        simp [h₀]
  apply strip N.toNat
  intro j
  by_cases hr : 0 ≤ j ∧ j < N
  · apply pre N.toNat j hr.1 hr.2
    have cast := Int.ofNat_toNat N
    omega
  · simp [out j (by omega)]

/-- Holt's original divisibility claim for every carry, including c(N). -/
theorem every_carry_divisible {N m b : Int} {a c : Int → Int}
    (H : Columns N m b a c) (hs : Symmetric N c)
    (j : Int) (hj₀ : 0 ≤ j) (hjN : j ≤ N) : m-1 ∣ c j := by
  have hn := H.length_ge
  have one := (symmetric_forces_units H hs).1
  have z : cut N c 0 = 0 := by
    simp [cut, show (0:Int) < N by omega, H.first_zero]
  have o : cut N c 1 = m-1 := by
    simp [cut, show (1:Int) < N by omega, one]
  have out (i : Int) (hr : i < 0 ∨ N ≤ i) : cut N c i = 0 := by
    simp [cut, show ¬(0 ≤ i ∧ i < N) by omega]
  have all := annihilate N (m-1) m (a 0) a (cut N c) z o out (normalized H hs)
  by_cases last : j=N
  · subst j
    simp [H.final_zero]
  · have hr : 0 ≤ j ∧ j < N := by omega
    rw [← show cut N c j = c j from ite_eq_left hr]
    exact all j

theorem carry_is_zero_or_max {N m b : Int} {a c : Int → Int}
    (H : Columns N m b a c) (hs : Symmetric N c)
    (j : Int) (hj₀ : 0 ≤ j) (hjN : j ≤ N) : c j = 0 ∨ c j = m-1 := by
  have hm := H.multiplier_ge
  have hr := H.carries j hj₀ hjN
  obtain ⟨w,hw⟩ := every_carry_divisible H hs j hj₀ hjN
  have hp : 0 < m-1 := by omega
  by_cases hz : w=0
  · left; simp [hz] at hw; exact hw
  · by_cases neg : w<0
    · have t := Int.mul_lt_mul_of_pos_left neg hp
      simp at t
      omega
    · by_cases high : 1<w
      · have t := Int.mul_lt_mul_of_pos_left high hp
        simp at t
        omega
      · right
        have h : w=1 := by omega
        simpa [h] using hw

theorem adjacent_units_digits {N m b : Int} {a c : Int → Int}
    (H : Columns N m b a c) (hs : Symmetric N c) :
    a 1 = a 0 - 1 := by
  have hn := H.length_ge
  have hm := H.multiplier_ge
  have hp : 0 < m-1 := by omega
  have z : cut N c 0 = 0 := by simp [cut, show (0:Int)<N by omega, H.first_zero]
  have o : cut N c 1 = m-1 := by
    simp [cut, show (1:Int)<N by omega, (symmetric_forces_units H hs).1]
  have t : cut N c 2 = 0 ∨ cut N c 2 = m-1 := by
    by_cases h : (2:Int)<N
    · simpa [cut, h] using carry_is_zero_or_max H hs 2 (by omega) (by omega)
    · left
      simp [cut, h]
  have eq := normalized H hs 1 (by omega) (by omega)
  rw [show (1:Int)-1=0 by decide, show (1:Int)+1=2 by decide, z, o] at eq
  rcases t with h | h
  · rw [h] at eq
    have h₁ := H.digits 1 (by omega) (by omega)
    have t := Int.mul_nonneg (show 0 ≤ m-1 by omega) h₁.1
    grind
  · rw [h] at eq
    apply cancelPos hp
    grind

/-- Equivalently: the (positive) gcd of all digits is one. This formulation
exposes the universal property and is meaningful without indexing a list. -/
theorem digits_primitive {N m b : Int} {a c : Int → Int}
    (H : Columns N m b a c) (hs : Symmetric N c) :
    ∀ z : Int, (∀ j, 0 ≤ j → j < N → z ∣ a j) → z ∣ 1 := by
  intro z h
  have hn := H.length_ge
  have h₀ := h 0 (by omega) (by omega)
  have h₁ := h 1 (by omega) (by omega)
  have g := Int.dvd_sub h₀ h₁
  have adj := adjacent_units_digits H hs
  rwa [show a 0 - a 1 = 1 by omega] at g

/-- In fact the first two units-end digits already have gcd one. -/
theorem unit_pair_gcd_one {N m b : Int} {a c : Int → Int}
    (H : Columns N m b a c) (hs : Symmetric N c) :
    Int.gcd (a 0) (a 1) = 1 := by
  apply Int.gcd_eq_one_iff.mpr
  intro z h₀ h₁
  have g := Int.dvd_sub h₀ h₁
  have adj := adjacent_units_digits H hs
  rwa [show a 0 - a 1 = 1 by omega] at g

private def fourDigits (m q t : Int) : Int :=
  if t=0 then q else if t=1 then q-1 else if t=2 then m*q-1
  else if t=3 then m*q else 0

private def fourCarries (m t : Int) : Int :=
  if t=1 ∨ t=2 then m-1 else 0

private theorem four_cases {t : Int} (h₁ : 0 ≤ t) (h₂ : t < 4) :
    t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega

/-- An explicit construction, so the criterion is not vacuous: most to
least significant digits are (m*q, m*q-1, q-1, q) with b=(m+1)*q. -/
theorem exists_symmetric_iff (m b : Int) (hm : 2 ≤ m) (hb : m < b) :
    (∃ (N : Int) (a c : Int → Int), Columns N m b a c ∧ Symmetric N c)
      ↔ m+1 ∣ b := by
  constructor
  · rintro ⟨N,a,c,H,h⟩
    exact (symmetric_iff_dvd H).mp h
  · rintro ⟨q, hq⟩
    have hqp : 0 < q := by
      by_cases h : 0 < q
      · exact h
      · have t := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m+1 by omega)
            (show q ≤ 0 by omega)
        omega
    have hp := Int.mul_pos (show 0 < m by omega) hqp
    have bf : b=m*q+q := by grind
    refine ⟨4, fourDigits m q, fourCarries m, ?_, ?_⟩
    · refine { length_ge := by decide, multiplier_ge := hm, multiplier_lt_base := hb,
               units_pos := ?_, leading_pos := ?_, digits := ?_,
               first_zero := ?_, final_zero := ?_, carries := ?_, column := ?_ }
      · simpa [fourDigits] using hqp
      · simpa [fourDigits] using hp
      · intro j h₁ h₂
        rcases four_cases h₁ h₂ with h|h|h|h <;> subst j <;> simp [fourDigits] <;> omega
      · simp [fourCarries]
      · simp [fourCarries]
      · intro j h₁ h₂
        unfold fourCarries
        split <;> omega
      · intro j h₁ h₂
        rcases four_cases h₁ h₂ with h|h|h|h <;> subst j <;> simp [fourDigits,fourCarries] <;> grind
    · intro j h₁ h₂
      rcases four_cases h₁ h₂ with h|h|h|h <;> subst j <;> simp [fourCarries]

#print axioms every_carry_divisible
#print axioms carry_is_zero_or_max
#print axioms adjacent_units_digits
#print axioms digits_primitive
#print axioms unit_pair_gcd_one
#print axioms exists_symmetric_iff
end SymmetricCarries
