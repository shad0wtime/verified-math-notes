import Sowing
/-! Same game model as Sowing.lean. This storage interface reads packed integer
certificates directly rather than constructing arrays of every possible edge. Its
soundness proof is independent of how the total functions are represented. -/
namespace Sowing.Packed
abbrev Graph := Nat → Node
def node (g : Graph) (q : Nat) : Node := g q
/-- Nondeterministic word acceptance from a specified state. -/
def Accept (g : Graph) (q : Nat) : Word → Prop
  | [] => (node g q).final = true
  | v::vs => ∃ s, (v,s) ∈ (node g q).edges ∧ Accept g s vs

def uniform (k q : Nat) : Node := if q=0 then ⟨true,[(k,0)]⟩ else ⟨false,[]⟩
def empty (_ : Nat) : Node := ⟨false,[]⟩

theorem uniform_accept (k n : Nat) : Accept (uniform k) 0 (List.replicate n k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨0, List.Mem.head _, ih⟩

theorem empty_rejects (q : Nat) (b : Word) : ¬Accept empty q b := by
  cases b with
  | nil => simp [Accept,node,empty]
  | cons _ _ => simp [Accept,node,empty]

structure MapTable where
  size : Nat
  hands : Nat
  read : Nat → Nat
def code (t : MapTable) (q h : Nat) : Nat :=
  if q < t.size ∧ h < t.hands then t.read (q*t.hands+h) else 0

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

theorem allBelow_spec {f n} (ok : allBelow f n = true) {i} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at ok
    by_cases h : i=n
    · simpa [h] using ok.1
    · exact ih ok.2 (by omega)
def cellOK (a b : Graph) (t : MapTable) (q h : Nat) : Bool :=
  let m := code t q h
  m == 0 ||
   (decide (((node a q).final = true ∧ h = 1) →
               (2 ≤ m ∧ (node b (m-2)).final = true)) &&
    (node a q).edges.all (fun e => (choices h e.1).all (fun z =>
      let d := code t e.2 z.2
      decide (d ≠ 0 ∧ (2 ≤ d → 2 ≤ m ∧ (z.1,d-2) ∈ (node b (m-2)).edges)))))

def tableOK (a b : Graph) (t : MapTable) : Bool :=
  allBelow (fun q => allBelow (fun h => cellOK a b t q h) t.hands) t.size

theorem cell_from_table {a b t q h} (ok : tableOK a b t = true) (seen : code t q h ≠ 0) :
    cellOK a b t q h = true := by
  by_cases h' : q < t.size ∧ h < t.hands
  · exact allBelow_spec (allBelow_spec ok h'.1) h'.2
  · simp [code,h'] at seen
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

/-- Unsigned fields packed in groups of 16 per natural number. -/
def readField (width mask : Nat) (blob : Nat → Nat) (i : Nat) : Nat :=
  ((blob (i / 16)) >>> ((i % 16)*width)) &&& mask

def decodeEdges (sb sm eb em : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, w =>
    let e := w &&& em
    if e=0 then [] else
      ((e-1) >>> sb, (e-1) &&& sm) :: decodeEdges sb sm eb em n (w >>> eb)

def packedGraph (n maxE sb eb width : Nat) (blob : Nat → Nat) (q : Nat) : Node :=
  if q < n then
    let s := readField width (2^width-1) blob q
    ⟨s % 2 == 1,decodeEdges sb (2^sb-1) eb (2^eb-1) maxE (s >>> 1)⟩
  else ⟨false,[]⟩

def packedMap (n hands width : Nat) (blob : Nat → Nat) : MapTable :=
  ⟨n,hands,readField width (2^width-1) blob⟩

end Sowing.Packed
