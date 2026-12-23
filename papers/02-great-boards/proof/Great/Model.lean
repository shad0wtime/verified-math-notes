import Std
namespace Great

/- Coordinate convention: hole 0 is the center. Ring r (zero based) has
vertices v r j at angle r*45° + j*90°, j modulo four. Its circumradius
is (sqrt 2)^r. The extra quarter turns in this spiral numbering make
translation of a shell by one ring literally addition of four. -/
def v (r j : Nat) := 1 + 4*r + (j%4)

structure Triple where
  a : Nat
  b : Nat
  c : Nat
  deriving Repr, DecidableEq
def Triple.rev (m : Triple) : Triple := ⟨m.c,m.b,m.a⟩
inductive Pattern where
  | side (r j : Nat)       -- a square side and its midpoint
  | radial (r j : Nat)     -- three successive holes on a positive ray
  | across (p : Bool) (j : Nat) -- either innermost opposite pair and center
  | central (p : Bool) (j : Nat) -- center and first two holes on a positive ray
  deriving Repr
def pIndex : Bool → Nat | false => 0 | true => 1
def Pattern.pts : Pattern → Triple
  | .side r j => ⟨v (r+1) j, v r (j+1), v (r+1) (j+1)⟩
  | .radial r j => ⟨v r j, v (r+2) (j+3), v (r+4) (j+2)⟩
  | .across p j => ⟨v (pIndex p) j, 0, v (pIndex p) (j+2)⟩
  | .central p j => ⟨0, v (pIndex p) j, v (pIndex p+2) (j+3)⟩
def Geom (m : Triple) : Prop := ∃ p : Pattern, m = p.pts ∨ m = p.pts.rev

abbrev State := Nat → Bool
def reg (lo hi : Nat) : State := fun i => decide (lo ≤ i ∧ i < hi)
def board (n : Nat) : State := reg 0 (4*n+1)
def shell (k n : Nat) : State := reg (4*k+1) (4*(k+n)+1)
def peg (x : Nat) : State := fun i => decide (x=i)
def vacancy (A : State) (x : Nat) : State := fun i => A i && !(peg x i)
def toggled (m : Triple) (s : State) : State :=
  fun i => s i ^^ (decide (m.a=i) || decide (m.b=i) || decide (m.c=i))
def Enabled (A s : State) (m : Triple) : Prop :=
  A m.a = true ∧ A m.b = true ∧ A m.c = true ∧
  s m.a = true ∧ s m.b = true ∧ s m.c = false

/-- Finite reachability by forward peg-solitaire jumps only. -/
inductive Play (A : State) : State → State → Prop where
  | nil (s) : Play A s s
  | cons {m s t} : Geom m → Enabled A s m → Play A (toggled m s) t → Play A s t

theorem Play.append {A s t u : State} (h : Play A s t) (k : Play A t u) : Play A s u := by
  induction h with
  | nil => exact k
  | cons geom en _ ih => exact .cons geom en (ih k)

def Universal (A : State) : Prop := ∀ s t, A s = true → A t = true → Play A (vacancy A s) (peg t)

/- Word encoding is only a witness format; it cannot introduce new jumps. -/
def codecPattern (w : Nat) : Pattern :=
  let r := w/32
  let j := (w/8)%4
  match (w/2)%4 with
  | 0 => .side r j
  | 1 => .radial r j
  | 2 => .across ((r%2)==1) j
  | _ => .central ((r%2)==1) j
def moveOf (w : Nat) : Triple :=
  if w%2=0 then (codecPattern w).pts else (codecPattern w).pts.rev
theorem moveOf_geom (w : Nat) : Geom (moveOf w) := by
  refine ⟨codecPattern w, ?_⟩
  unfold moveOf
  split <;> simp_all

def bitState (z : Nat) : State := z.testBit
def mask (m : Triple) := 2^m.a ||| 2^m.b ||| 2^m.c
theorem bitState_toggle (z : Nat) (m : Triple) :
    bitState (z ^^^ mask m) = toggled m (bitState z) := by
  funext i; simp [bitState, mask, toggled, Nat.testBit_two_pow]

def can (A : State) (z : Nat) (m : Triple) : Bool :=
  A m.a && A m.b && A m.c && z.testBit m.a && z.testBit m.b && !z.testBit m.c
theorem can_sound {A z m} (h : can A z m = true) : Enabled A (bitState z) m := by
  simpa [can, Enabled, bitState, Bool.and_eq_true, and_assoc] using h

def run (A : State) : List Nat → Nat → Option Nat
  | [], z => some z
  | w::ws, z => let m := moveOf w
                 if can A z m then run A ws (z ^^^ mask m) else none

theorem run_sound {A : State} {ws z t} (h : run A ws z = some t) :
    Play A (bitState z) (bitState t) := by
  induction ws generalizing z with
  | nil => simp [run] at h; subst t; exact .nil _
  | cons w ws ih =>
    simp only [run] at h
    split at h
    next hc =>
      apply Play.cons (moveOf_geom w) (can_sound hc)
      rw [← bitState_toggle]; exact ih h
    next => contradiction

def fullMask (lo hi : Nat) := (2^hi-1) ^^^ (2^lo-1)
theorem bitState_full {lo hi : Nat} (hle : lo ≤ hi) :
    bitState (fullMask lo hi) = reg lo hi := by
  funext i; simp [bitState, fullMask, reg, Nat.testBit_xor]
  by_cases h : i < lo
  · have hh : i < hi := by omega
    simp [h, hh]
  · have hh : lo ≤ i := by omega
    simp [h,hh]

theorem bitState_peg (t : Nat) : bitState (2^t) = peg t := by
  funext i; simp [bitState, peg, Nat.testBit_two_pow]

theorem bitState_vacant {lo hi s : Nat} (hs : reg lo hi s = true) :
    bitState (fullMask lo hi ^^^ 2^s) = vacancy (reg lo hi) s := by
  have hmem : lo ≤ s ∧ s < hi := by simpa [reg] using hs
  have hle : lo ≤ hi := by omega
  funext i
  change ((fullMask lo hi ^^^ 2^s).testBit i) = _
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  change (bitState (fullMask lo hi) i ^^ decide (s=i)) = _
  rw [bitState_full hle]
  by_cases hx : s=i
  · subst i; simp [vacancy, peg, hs]
  · simp [vacancy, peg, hx]
end Great
