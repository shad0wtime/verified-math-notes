import Std

/-!
# Successful no-wrap Tchuka Ruma plays and all-length certificates

A word lists ordinary pits from farthest to nearest the store.  Hand 0 means
that the unique free start of the current scoring turn is still ahead; a
positive hand is counted immediately before visiting a pit. The empty-word
constructor permits exactly one seed left for the store, so the relation
recognizes complete scoring moves, not stopped or unsuccessful moves.
-/
namespace Sowing

abbrev Word := List Nat

/-- Each pair is (new pit content, hand leaving this pit). -/
def choices : Nat → Nat → List (Nat × Nat)
  | 0, 0     => [(0,0)]
  | 0, v+1   => [(v+1,0), (0,v+1)] -- skip or take all from this free start
  | 1, 0     => []                  -- a last seed landing into an empty pit loses
  | 1, v+1   => [(0,v+2)]          -- forced relay takes old pile and last seed
  | h+2, v   => [(v+1,h+1)]        -- deposit one seed and pass on

inductive Sow : Nat → Word → Word → Prop
  | store : Sow 1 [] []
  | pit {h v out nh xs ys} :
      (out,nh) ∈ choices h v → Sow nh xs ys → Sow h (v::xs) (out::ys)

inductive Play (k n : Nat) : Nat → Word → Prop
  | start : Play k n 0 (List.replicate n k)
  | score {r before after} : Play k n r before → Sow 0 before after → Play k n (r+1) after

theorem sow_length {h x y} (hs : Sow h x y) : y.length = x.length := by
  induction hs with
  | store => rfl
  | pit _ _ ih => simp [ih]

theorem play_length {k n r b} (hp : Play k n r b) : b.length = n := by
  induction hp with
  | start => simp
  | score _ hs ih => exact (sow_length hs).trans ih

theorem prefix_play {k n r b} (hp : Play k n r b) :
    ∀ i, i ≤ r → ∃ a, Play k n i a := by
  induction hp with
  | start =>
    intro i hi
    have heq : i=0 := by omega
    subst i
    exact ⟨_, .start⟩
  | @score r x y hp hs ih =>
    intro i hi; by_cases h : i=r+1
    · subst i; exact ⟨_, .score hp hs⟩
    · exact ih i (by omega)

structure Node where
  final : Bool
  edges : List (Nat × Nat)
  deriving Inhabited
abbrev Graph := Array Node

/-- Explicit default for out-of-range entries. -/
def lookup (a : Array α) (i : Nat) (d : α) : α :=
  if h : i < a.size then a[i] else d

def node (g : Graph) (q : Nat) : Node := lookup g q ⟨false,[]⟩

/-- Nondeterministic word acceptance from a specified state. -/
def Accept (g : Graph) (q : Nat) : Word → Prop
  | [] => (node g q).final = true
  | v::vs => ∃ s, (v,s) ∈ (node g q).edges ∧ Accept g s vs

def uniform (k : Nat) : Graph := #[⟨true, [(k,0)]⟩]
def empty : Graph := #[]

theorem uniform_accept (k n : Nat) : Accept (uniform k) 0 (List.replicate n k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨0, List.Mem.head _, ih⟩

theorem empty_rejects (q : Nat) (b : Word) : ¬Accept empty q b := by
  cases b with
  | nil => simp [Accept,node,lookup,empty]
  | cons _ _ => simp [Accept,node,lookup,empty]

/-- Image code of an old graph state and the physical hand: 0 is unreachable;
1 is dead (no successful suffix); i+2 designates state i of the new graph. -/
abbrev MapTable := Array (Array Nat)
def row (t : MapTable) (q : Nat) : Array Nat := lookup t q #[]
def code (t : MapTable) (q h : Nat) : Nat := lookup (row t q) h 0

def cellOK (a b : Graph) (t : MapTable) (q h : Nat) : Bool :=
  let m := code t q h
  m == 0 ||
   (decide (((node a q).final = true ∧ h = 1) →
               (2 ≤ m ∧ (node b (m-2)).final = true)) &&
    (node a q).edges.all (fun e => (choices h e.1).all (fun z =>
      let d := code t e.2 z.2
      decide (d ≠ 0 ∧ (2 ≤ d → 2 ≤ m ∧ (z.1,d-2) ∈ (node b (m-2)).edges)))))

def tableOK (a b : Graph) (t : MapTable) : Bool :=
  (List.range t.size).all (fun q =>
    (List.range (row t q).size).all (fun h => cellOK a b t q h))

theorem cell_from_table {a b t q h}
    (ok : tableOK a b t = true) (seen : code t q h ≠ 0) : cellOK a b t q h = true := by
  have hq : q < t.size := by
    by_cases hq : q < t.size
    · exact hq
    · simp [code,row,lookup,hq] at seen
  have hh : h < (row t q).size := by
    by_cases hh : h < (row t q).size
    · exact hh
    · simp [code,lookup,hh] at seen
  exact List.all_eq_true.mp
    (List.all_eq_true.mp ok q (List.mem_range.mpr hq)) h (List.mem_range.mpr hh)

/-- Certificate soundness, by induction on a real, complete sowing move.
No trust is placed in the program which proposes the finite tables. -/
theorem simulate {a b t} (ok : tableOK a b t = true) {h xs ys}
    (move : Sow h xs ys) :
    ∀ q, code t q h ≠ 0 → Accept a q xs →
       2 ≤ code t q h ∧ Accept b (code t q h - 2) ys := by
  induction move with
  | store =>
    intro q seen acc
    have hc := cell_from_table ok seen
    simp [cellOK,seen,List.all_eq_true] at hc
    have f : (node a q).final = true := acc
    rcases hc.1 with hn | hp
    · simp [f] at hn
    · exact hp
  | @pit h v out nh xs ys pick rest ih =>
    intro q seen acc
    obtain ⟨s,ed,tail⟩ := acc
    have hc := cell_from_table ok seen
    simp [cellOK,seen,List.all_eq_true] at hc
    have nxt := hc.2 v s ed out nh pick
    have tail' := ih s nxt.1 tail
    rcases nxt.2 with d | tr
    · have := tail'.1; omega
    · exact ⟨tr.1, _, tr.2, tail'.2⟩

/-- The final layer may be empty.  A dead initial code is legal; if there were
a real complete move the simulation theorem itself would rule it out. -/
structure Layer (a b : Graph) where
  t : MapTable
  valid : tableOK a b t = true
  rootSeen : code t 0 0 ≠ 0
  rootAt : code t 0 0 - 2 = 0

def Covers (k r : Nat) (a : Graph) : Prop :=
  ∀ n w, Play k n r w → Accept a 0 w

theorem covers0 (k : Nat) : Covers k 0 (uniform k) := by
  intro n w hw; cases hw; exact uniform_accept _ _

theorem next_covers {k r a b} (c : Covers k r a) (l : Layer a b) : Covers k (r+1) b := by
  intro n w hw
  cases hw with
  | score hp hs =>
    have h := (simulate l.valid hs 0 l.rootSeen (c n _ hp)).2
    rwa [l.rootAt] at h

theorem ceiling {k m} (c : Covers k (m+1) empty) {n r b} (hp : Play k n r b) :
    r ≤ m := by
  by_cases h : r ≤ m
  · exact h
  · obtain ⟨w,hw⟩ := prefix_play hp (m+1) (by omega)
    exact (empty_rejects 0 w (c n w hw)).elim

/-- One-sided shortest-path certificate (lower bounds suffice). -/
def dist (d : Array Nat) (q : Nat) := lookup d q 0
def distOK (g : Graph) (d : Array Nat) : Bool :=
  (List.range d.size).all (fun q =>
    decide ((node g q).final = true → dist d q = 0) &&
    (node g q).edges.all (fun e => decide (dist d q ≤ 1 + dist d e.2)))

theorem dist_bound {g d} (hd : distOK g d = true) :
    ∀ (w : Word) (q : Nat), Accept g q w → dist d q ≤ w.length := by
  intro w; induction w with
  | nil =>
    intro q h
    by_cases hq : q < d.size
    · have c := List.all_eq_true.mp hd q (List.mem_range.mpr hq)
      simp [List.all_eq_true] at c
      have f : (node g q).final = true := h
      rcases c.1 with hn | hp
      · simp [f] at hn
      · simp [hp]
    · simp [dist,lookup,hq]
  | cons x xs ih =>
    intro q h; obtain ⟨s,ed,h⟩ := h
    by_cases hq : q < d.size
    · have c := List.all_eq_true.mp hd q (List.mem_range.mpr hq)
      simp [List.all_eq_true] at c
      have z := c.2 x s ed
      have u := ih s h
      simp only [List.length_cons]; omega
    · simp [dist,lookup,hq]

theorem least_bound {k r a d} (c : Covers k r a) (hd : distOK a d = true)
    {n w} (hp : Play k n r w) : dist d 0 ≤ n := by
  simpa [play_length hp] using dist_bound hd w 0 (c n w hp)

/-- A concrete witness records each resulting pit and the hand after it.
Everything is checked against exactly the same rule relation as the upper bound. -/
def moveOK : Nat → Word → Word → List Nat → Bool
  | h, [], [], [] => h == 1
  | h, v::xs, z::ys, j::hs =>
      decide ((z,j) ∈ choices h v) && moveOK j xs ys hs
  | _, _, _, _ => false

theorem move_of_ok {h x y hands} (ok : moveOK h x y hands = true) : Sow h x y := by
  induction x generalizing h y hands with
  | nil =>
    cases y <;> cases hands <;> simp [moveOK] at ok
    subst h; exact .store
  | cons x xs ih =>
    cases y with
    | nil => cases hands <;> simp [moveOK] at ok
    | cons z ys =>
      cases hands with
      | nil => simp [moveOK] at ok
      | cons j js =>
        simp [moveOK] at ok
        exact .pit ok.1 (ih ok.2)

abbrev Trace := List (Word × List Nat)
def traceOK : Word → Trace → Bool
  | _, [] => true
  | w, (b,hs)::ts => moveOK 0 w b hs && traceOK b ts

theorem trace_play {k n r w} (hp : Play k n r w) (t : Trace)
    (ok : traceOK w t = true) : ∃ b, Play k n (r+t.length) b := by
  induction t generalizing r w with
  | nil => exact ⟨_,hp⟩
  | cons z t ih =>
    obtain ⟨b,hs⟩ := z
    simp [traceOK] at ok
    obtain ⟨c,hc⟩ := ih (.score hp (move_of_ok ok.1)) ok.2
    exact ⟨c,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hc⟩

theorem witness {k n} (t : Trace) (ok : traceOK (List.replicate n k) t = true) :
    ∃ b, Play k n t.length b := by
  simpa using trace_play (.start (k:=k) (n:=n)) t ok

end Sowing
