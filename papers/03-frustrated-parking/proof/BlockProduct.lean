import Std

/-!
# Normal form of the block-cut recurrence for frustrated parking
The proof is elementary finite arithmetic, including the cases of zero free
coordinates, zero initial occupancy, and an empty list of blocks. No parking
bijection is assumed or introduced as an axiom. The recurrence itself is an
explicit function. Linking its values to the physical count is a SEPARATE
combinatorial step not established in this file.
-/
namespace FrustratedParking.BlockProduct

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | h+1 => prefixSum f h + f (h+1)

/-- `rect a b` counts placements of b stars separated by a bars. -/
def rect : Nat → Nat → Nat
  | 0,_ => 1
  | a+1,b => prefixSum (rect a) b

@[simp] theorem rect_zero_right (a : Nat) : rect a 0 = 1 := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

theorem rect_pascal (d h : Nat) :
    rect (d+1) (h+1) = rect (d+1) h + rect d (h+1) := rfl

/-- Ordinary binomial coefficient, defined by Pascal's triangle. -/
def binom : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | n+1,k+1 => binom n k + binom n (k+1)

@[simp] theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

theorem binom_above {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [binom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [binom,ih (show n < k by omega),ih (show n < k+1 by omega)]

@[simp] theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binom,ih,binom_above (Nat.lt_succ_self n)]

theorem rect_binom (a b : Nat) : rect a b = binom (a+b) b := by
  induction a generalizing b with
  | zero => simp [rect]
  | succ a ih =>
    induction b with
    | zero => simp
    | succ b ib =>
      rw [rect_pascal,ib,ih]
      simp [binom,Nat.succ_add]

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

theorem fact_pos (a : Nat) : 0 < fact a := by
  induction a with
  | zero => decide
  | succ a ih => exact Nat.mul_pos (by omega) ih

theorem rect_factorial (a b : Nat) :
    rect a b * fact a * fact b = fact (a+b) := by
  induction a generalizing b with
  | zero => simp [rect,fact]
  | succ a ih =>
    induction b with
    | zero => simp [fact]
    | succ b ib =>
      calc
        _ = (a+1) * (rect a (b+1) * fact a * fact (b+1)) +
            (b+1) * (rect (a+1) b * fact (a+1) * fact b) := by
              rw [rect_pascal,Nat.add_mul,Nat.add_mul]
              simp only [fact]
              ac_rfl
        _ = (a+1) * fact (a+(b+1)) + (b+1) * fact ((a+1)+b) := by rw [ih,ib]
        _ = fact ((a+1)+(b+1)) := by
              have e : (a+1)+b = a+(b+1) := by omega
              have e' : ((a+1)+(b+1)) = (a+(b+1))+1 := by omega
              rw [e,← Nat.add_mul,e']; rfl

/-- Mark k stars and redistribute the j unmarked ones. -/
theorem marked_stars (D k j : Nat) :
    rect D (k+j) * rect k j = rect D k * rect (D+k) j := by
  have hf := Nat.mul_pos (fact_pos D) (Nat.mul_pos (fact_pos k) (fact_pos j))
  apply Nat.eq_of_mul_eq_mul_right hf
  calc
    _ = rect D (k+j) * fact D * (rect k j * fact k * fact j) := by ac_rfl
    _ = fact (D+(k+j)) := by rw [rect_factorial,rect_factorial]
    _ = fact ((D+k)+j) := by rw [Nat.add_assoc]
    _ = rect (D+k) j * fact (D+k) * fact j := (rect_factorial _ _).symm
    _ = rect (D+k) j * (rect D k * fact D * fact k) * fact j :=
      congrArg (fun x => rect (D+k) j * x * fact j) (rect_factorial D k).symm
    _ = _ := by ac_rfl

/-- An extra free coordinate consumes any number 0,...,h of the occupied
units. Repeated prefix sums are exactly the weak-composition summation. -/
def allocate : Nat → (Nat → Nat) → Nat → Nat
  | 0,f => f
  | t+1,f => prefixSum (allocate t f)

theorem prefix_mul (c : Nat) (f : Nat → Nat) (h : Nat) :
    prefixSum (fun j => c * f j) h = c * prefixSum f h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [prefixSum,ih,Nat.mul_add]

theorem allocate_rect (D t c h : Nat) :
    allocate t (fun j => c * rect D j) h = c * rect (D+t) h := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    rw [allocate]
    have e : allocate t (fun j => c * rect D j) = fun j => c * rect (D+t) j := funext ih
    rw [e,prefix_mul]
    rfl

/-- In a manuscript block `k` is the number of leaders, and `free` is
length minus the number of leaders that are required lucky. -/
structure Block where
  k : Nat
  free : Nat
  deriving DecidableEq, Repr

/-- First cut chooses k distinguished occupied positions from the tail's
j+k; the initial h is distributed between j and the free coordinates. -/
def peel : List Block → Nat → Nat
  | [],_ => 1
  | b::bs,h => allocate b.free (fun j => rect b.k j * peel bs (b.k+j)) h

/-- D = tail length + tail leader count - tail required-lucky count. -/
def dim : List Block → Nat
  | [] => 0
  | b::bs => dim bs + b.k + b.free

def factors : List Block → Nat
  | [] => 1
  | b::bs => rect (dim bs) b.k * factors bs

/-- General simplification of the block recurrence. Includes all degenerate
cases, in particular a block in which every coordinate is forced to zero. -/
theorem peel_product (bs : List Block) (h : Nat) :
    peel bs h = factors bs * rect (dim bs) h := by
  induction bs generalizing h with
  | nil => simp [peel,factors,dim,rect]
  | cons b bs ih =>
    change allocate b.free (fun j => rect b.k j * peel bs (b.k+j)) h = _
    have e : (fun j => rect b.k j * peel bs (b.k+j)) =
             (fun j => (rect (dim bs) b.k * factors bs) * rect (dim bs + b.k) j) := by
      funext j
      rw [ih]
      calc
        _ = (rect (dim bs) (b.k+j) * rect b.k j) * factors bs := by ac_rfl
        _ = _ := by rw [marked_stars]; ac_rfl
    rw [e,allocate_rect]
    rfl

/-- The headline arithmetic closed form, in ordinary binomial notation. -/
def binomialFactors : List Block → Nat
  | [] => 1
  | b::bs => binom (dim bs + b.k) b.k * binomialFactors bs

theorem factors_eq (bs : List Block) : factors bs = binomialFactors bs := by
  induction bs <;> simp_all [factors,binomialFactors,rect_binom]

theorem peel_binomial_product (bs : List Block) (h : Nat) :
    peel bs h = binom (dim bs + h) h * binomialFactors bs := by
  rw [peel_product,factors_eq,rect_binom,Nat.mul_comm]

end FrustratedParking.BlockProduct

#print axioms FrustratedParking.BlockProduct.peel_binomial_product
