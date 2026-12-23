import Great.Model
namespace Great
/- Each route is a nonnegative integer whose base-512 digits, least
significant first, are jump codes. All witnesses are untrusted numerals. -/
def unpack : Nat → Nat → List Nat | 0,_ => [] | k+1,w => w%512 :: unpack k (w/512)
def batch (A : State) (start steps : Nat) : Nat → List Nat → Bool
  | _,[] => true
  | t,w::ws => (run A (unpack steps w) start == some (2^t)) && batch A start steps (t+1) ws

theorem batch_sound {A : State} {start steps t i : Nat} {ws : List Nat}
    (h : batch A start steps t ws = true) (hi : i < ws.length) :
    Play A (bitState start) (peg (t+i)) := by
  induction ws generalizing t i with
  | nil => simp at hi
  | cons w ws ih =>
    have hh := Bool.and_eq_true_iff.mp h
    cases i with
    | zero =>
      have hrun : run A (unpack steps w) start = some (2^t) := by simpa using hh.1
      have p := run_sound hrun
      rw [bitState_peg] at p
      simpa using p
    | succ i =>
      have qi : i < ws.length := by simpa using hi
      have p := ih hh.2 qi
      have he : t+1+i = t+(i+1) := by omega
      rw [he] at p; exact p

theorem kernelRow {lo hi s steps : Nat} {ws : List Nat}
    (hs : reg lo hi s=true) (len : ws.length=hi-lo)
    (checked : batch (reg lo hi) (fullMask lo hi ^^^ 2^s) steps lo ws = true) :
    ∀ t, reg lo hi t=true → Play (reg lo hi) (vacancy (reg lo hi) s) (peg t) := by
  intro t hm
  have ht : lo ≤ t ∧ t < hi := by simpa [reg] using hm
  have q : t-lo < ws.length := by omega
  have p := batch_sound checked q
  have e : lo + (t-lo) = t := by omega
  rw [e,bitState_vacant hs] at p
  exact p
end Great
