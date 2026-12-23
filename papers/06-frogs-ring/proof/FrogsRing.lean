import Std

/-!
# Dudeney's Frogs' Ring: an exact, unbounded length spectrum
Equal populations. Number stones clockwise with a fixed cut before the first
entry. The order on the three tile types is white < hole < black. A phase pair
records the cyclic displacement of the two labelled blocks; see `Board` below.
All computations and proofs use Lean's ordinary kernel (no native_decide).
-/
set_option linter.unusedSimpArgs false
namespace FrogsRing

inductive Tile where
  | W | H | B
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr
open Tile
abbrev Word := List Tile

/-- Atomic directed, non-wrapping moves; either direction's jump must cross
exactly one opposite-colour frog. -/
inductive Atom : Word → Word → Prop
  | ws : Atom [W,H] [H,W]
  | bs : Atom [H,B] [B,H]
  | wj : Atom [W,B,H] [H,B,W]
  | bj : Atom [H,W,B] [B,W,H]

/-- The last two indices flag the moving frog's crossing of the cut, respectively
clockwise by a white or anticlockwise by a black. These are precisely the four
internal rewrite patterns above and the six possible splits at the cut. -/
inductive Move : Word → Word → Nat → Nat → Prop
  | inside (u v : Word) {x y} (e : Atom x y) :
      Move (u ++ x ++ v) (u ++ y ++ v) 0 0
  | ws (m : Word) : Move (H::m ++ [W]) (W::m ++ [H]) 1 0
  | wj₁ (m : Word) : Move (H::m ++ [W,B]) (W::m ++ [H,B]) 1 0
  | wj₂ (m : Word) : Move (B::H::m ++ [W]) (B::W::m ++ [H]) 1 0
  | bs (m : Word) : Move (B::m ++ [H]) (H::m ++ [B]) 0 1
  | bj₁ (m : Word) : Move (B::m ++ [H,W]) (H::m ++ [B,W]) 0 1
  | bj₂ (m : Word) : Move (W::B::m ++ [H]) (W::H::m ++ [B]) 0 1

/-- Exactly t physical moves, with total cut crossings a,b (not residues). -/
inductive Walk : Nat → Nat → Nat → Word → Word → Prop
  | nil (x) : Walk 0 0 0 x x
  | snoc {t a b c d x y z} : Walk t a b x y → Move y z c d →
      Walk (t+1) (a+c) (b+d) x z

def init (n : Nat) : Word := List.replicate n W ++ [H] ++ List.replicate n B
def goal (n : Nat) : Word := List.replicate n B ++ [H] ++ List.replicate n W
def Good (n : Nat) (s : Word) : Prop :=
  s.count W = n ∧ s.count B = n ∧ s.count H = 1

/-- Inversion count, using the order white < hole < black. -/
def score : Word → Nat
  | [] => 0
  | W::s => score s
  | H::s => score s + s.count W
  | B::s => score s + s.count W + s.count H

theorem score_append (x y : Word) :
  score (x ++ y) = score x + score y + x.count H * y.count W +
          x.count B * (y.count W + y.count H) := by
  induction x with
  | nil => simp [score]
  | cons a s ih =>
    cases a <;>
      simp [score, ih, List.count_cons, List.count_append, Nat.add_mul, Nat.mul_add] <;>
      omega

theorem move_counts {x y a b} (e : Move x y a b) (c : Tile) :
    x.count c = y.count c := by
  cases e with
  | inside u v q => cases q <;> cases c <;> simp [List.count_cons] <;> omega
  | _ => cases c <;> simp [List.count_cons] <;> omega

theorem move_score {x y a b n} (e : Move x y a b) (good : Good n x) :
    score y + (n+1)*(a+b) = score x + 1 := by
  rcases good with ⟨hw,hb,hh⟩
  cases e with
  | inside u v q =>
    cases q <;>
      simp [score_append, score, List.count_cons, Nat.add_mul, Nat.mul_add] <;> omega
  | _ =>
    simp [score_append, score, List.count_cons, Nat.mul_add, Nat.add_mul] at * <;> omega

theorem walk_counts {t a b x y} (e : Walk t a b x y) (c : Tile) :
    x.count c = y.count c := by
  induction e with
  | nil => rfl
  | snoc _ m ih => exact ih.trans (move_counts m c)

theorem walk_score {x y t a b n} (e : Walk t a b x y) (g : Good n x) :
    score y + (n+1)*(a+b) = score x + t := by
  induction e with
  | nil => simp
  | snoc w m ih =>
    have g' := g
    rcases g' with ⟨hw,hb,hh⟩
    have h := move_score m ⟨(walk_counts w W).symm.trans hw,
       (walk_counts w B).symm.trans hb, (walk_counts w H).symm.trans hh⟩
    specialize ih g
    simp only [Nat.mul_add] at *; omega

theorem count_rep (n : Nat) (a c : Tile) :
    (List.replicate n a).count c = if a = c then n else 0 := by
  cases a <;> cases c <;> simp [List.count_replicate]

theorem score_rep (n : Nat) (a : Tile) : score (List.replicate n a) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => cases a <;> simp [List.replicate_succ, score, ih, count_rep]

theorem good_init (n) : Good n (init n) := by
  simp [Good, init, count_rep, List.count_cons]
theorem score_init (n) : score (init n) = 0 := by
  simp [init, score_append, score_rep, count_rep, score, List.count_cons]
theorem score_goal (n) : score (goal n) = n*n+2*n := by
  simp [goal, score_append, score_rep, count_rep, score, List.count_cons, Nat.mul_add]
  omega

theorem length_from_wraps {n t a b} (e : Walk t a b (init n) (goal n)) :
    t = n*n + 2*n + (n+1)*(a+b) := by
  have h := walk_score e (good_init n)
  simpa [score_goal, score_init] using h.symm



theorem Walk.join {t u a b c d x y z} (p : Walk t a b x y)
    (q : Walk u c d y z) : Walk (t+u) (a+c) (b+d) x z := by
  induction q with
  | nil => simpa using p
  | snoc q m ih => simpa [Nat.add_assoc] using Walk.snoc (ih p) m

/-- Reachability remembering exact windings but suppressing the clock. -/
def R (a b : Nat) (x y : Word) := ∃t, Walk t a b x y
theorem R.id (x) : R 0 0 x x := ⟨0, .nil _⟩
theorem R.one {a b x y} (e : Move x y a b) : R a b x y :=
  ⟨1, by simpa using Walk.snoc (Walk.nil x) e⟩
theorem R.join {a b c d x y z} (p : R a b x y) (q : R c d y z) :
    R (a+c) (b+d) x z := by
  rcases p with ⟨t,p⟩; rcases q with ⟨u,q⟩; exact ⟨_,p.join q⟩
theorem R.repeat {a b x} (p : R a b x x) (s : Nat) : R (s*a) (s*b) x x := by
  induction s with
  | zero => simpa using R.id x
  | succ s ih => simpa [Nat.succ_mul] using ih.join p

/-- Non-wrapping derivations are ordinary local rewrites in arbitrary contexts. -/
inductive Linear : Word → Word → Prop
  | refl (x) : Linear x x
  | atom {x y} : Atom x y → Linear x y
  | frame (u v : Word) {x y} : Linear x y → Linear (u++x++v) (u++y++v)
  | trans {x y z} : Linear x y → Linear y z → Linear x z

theorem Linear.realizeFrame {x y} (p : Linear x y) (u v) :
    R 0 0 (u++x++v) (u++y++v) := by
  induction p generalizing u v with
  | refl => exact R.id _
  | atom a => exact R.one (Move.inside u v a)
  | frame s t _ ih => simpa [List.append_assoc] using ih (u++s) (t++v)
  | trans _ _ ih jh => exact (ih u v).join (jh u v)
theorem Linear.realize {x y} (p : Linear x y) : R 0 0 x y := by
  simpa using p.realizeFrame [] []

/-- Reflection in the line together with time reversal preserves legality. -/
theorem Atom.revTime {x y} (e : Atom x y) : Atom y.reverse x.reverse := by
  cases e <;> first | exact .ws | exact .bs | exact .wj | exact .bj
theorem Linear.revTime {x y} (p : Linear x y) : Linear y.reverse x.reverse := by
  induction p with
  | refl => exact .refl _
  | atom e => exact .atom e.revTime
  | frame u v _ ih => simpa [List.reverse_append, List.append_assoc] using
                         Linear.frame v.reverse u.reverse ih
  | trans _ _ ih jh => exact jh.trans ih

/-- Mirror and interchange colours, without reversing time. -/
def swap : Tile → Tile | W => B | B => W | H => H
def mir (w : Word) : Word := (w.map swap).reverse
@[simp] theorem mir_append (a b : Word) : mir (a++b) = mir b ++ mir a := by
  simp [mir]
@[simp] theorem mir_cons (x : Tile) (s : Word) : mir (x::s) = mir s ++ [swap x] := by simp [mir]
@[simp] theorem mir_rep (t : Tile) (n : Nat) :
    mir (List.replicate n t) = List.replicate n (swap t) := by simp [mir]
theorem Atom.mirror {x y} (e : Atom x y) : Atom (mir x) (mir y) := by
  cases e <;> first | exact .ws | exact .bs | exact .wj | exact .bj
theorem Linear.mirror {x y} (p : Linear x y) : Linear (mir x) (mir y) := by
  induction p with
  | refl => exact .refl _
  | atom e => exact .atom e.mirror
  | frame u v _ ih => simpa [List.append_assoc] using Linear.frame (mir v) (mir u) ih
  | trans _ _ ih jh => exact ih.trans jh

def alt (x y : Tile) : Nat → Word
  | 0 => []
  | n+1 => x :: y :: alt x y n

theorem alt_snoc (x y) (n) : alt x y (n+1) = alt x y n ++ [x,y] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun l => x::y::l) ih
@[simp] theorem alt_reverse (x y) (n) :
    (alt x y n).reverse = alt y x n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [alt, List.reverse_cons, ih, List.append_assoc] using
                    (alt_snoc y x n).symm
@[simp] theorem mir_alt (x y) (n) : mir (alt x y n) = alt (swap y) (swap x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mir ([x,y] ++ alt x y n) = _
    rw [mir_append, ih, alt_snoc]
    rfl

theorem alt_shift (x y) (n) : x::(alt y x n ++ [y]) = alt x y (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun l => x::y::l) ih

/-- Jump all n whites in an alternating block. The hole travels left. -/
theorem whiteSweep (n : Nat) : Linear (alt W B n ++ [H]) (H::alt B W n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have p := Linear.frame [W,B] [] ih
    have q := Linear.frame [] (alt B W n) (Linear.atom Atom.wj)
    exact (by simpa [alt] using p : Linear (alt W B (n+1) ++ [H])
                      (W::B::H::alt B W n)) |>.trans (by simpa [alt] using q)

/-- By mirror symmetry, jump all n blacks to the left into the vacancy. -/
theorem blackSweep (n : Nat) : Linear (H::alt W B n) (alt B W n ++ [H]) := by
  have p := (whiteSweep n).mirror
  change Linear (mir (alt W B n ++ [H])) (mir ([H] ++ alt B W n)) at p
  simpa only [mir_append, mir_cons, mir_alt, swap, List.singleton_append, show mir [H] = [H] from rfl] using p

/-- The growing half of a zero-wrap exchange; either orientation of the
alternating state is reachable by mirror symmetry. -/
theorem half (n : Nat) : Linear (init n) (alt W B n ++ [H]) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have p := Linear.frame [W] [B] ih
    have q := Linear.frame [W] [B] (whiteSweep n)
    have r := Linear.frame [] (alt B W n ++ [B]) (Linear.atom Atom.ws)
    have e1 : init (n+1) = [W] ++ init n ++ [B] := by
      simp only [init, List.replicate_succ (a:=W), List.replicate_succ' (a:=B),
                 List.cons_append, List.singleton_append, List.nil_append, List.append_assoc]
    have a : Linear (init (n+1)) (W::H::(alt B W n ++ [B])) := by
      rw [e1]; exact p.trans q
    have b : Linear (init (n+1)) (H::alt W B (n+1)) := by
      apply a.trans; simpa only [List.nil_append, List.cons_append,
                     alt_shift W B n] using r
    have s := b.mirror
    change Linear (mir (init (n+1))) (mir ([H] ++ alt W B (n+1))) at s
    simpa only [init, mir_append, mir_rep, mir_alt, swap, show mir [H] = [H] from rfl,
               List.append_assoc] using s

theorem tailPath (n : Nat) : Linear (alt W B n ++ [H]) (goal n) := by
  have q := (half n).revTime
  apply (whiteSweep n).trans
  simpa only [List.reverse_append, List.reverse_replicate, alt_reverse, init, goal,
     show [H].reverse = [H] from rfl, List.reverse_cons, List.singleton_append, List.append_assoc] using q

/-- One circuit of each colour at the same alternating board. -/
theorem whiteCircuit (m : Nat) :
    R 1 0 (alt W B (m+1) ++ [H]) (alt W B (m+1) ++ [H]) := by
  let u := alt B W m ++ [B]
  have a := (whiteSweep (m+1)).realize
  have b := R.one (Move.ws u)
  have x : alt B W (m+1) = u ++ [W] := by
    rw [alt_snoc]; simp [u, List.append_assoc]
  have y : W::u = alt W B (m+1) := alt_shift W B m
  rw [x] at a
  have p : R 1 0 (alt W B (m+1) ++ [H]) ((W::u) ++ [H]) := by
    simpa only [List.cons_append, Nat.zero_add] using a.join b
  simpa only [y] using p

theorem blackCircuit (m : Nat) :
    R 0 1 (alt W B (m+1) ++ [H]) (alt W B (m+1) ++ [H]) := by
  have a := R.one (Move.bj₂ (alt W B m))
  have b := (Linear.frame [W] [B] (blackSweep m)).realize
  have c := (Linear.frame (W::alt B W m) [] (Linear.atom Atom.bs)).realize
  have cc : R 0 0 ([W] ++ (alt B W m ++ [H]) ++ [B]) (alt W B (m+1) ++ [H]) := by
    rw [← alt_shift W B m]; simpa [List.append_assoc] using c
  simpa [alt,List.append_assoc] using (a.join b).join cc

theorem all_windings {n : Nat} (hn : 0 < n) (a b : Nat) :
    R a b (init n) (goal n) := by
  cases n with
  | zero => omega
  | succ m =>
    have u := (whiteCircuit m).repeat a
    have v := (blackCircuit m).repeat b
    simpa using (((half (m+1)).realize.join u).join v).join (tailPath (m+1)).realize




/-! ## Independent literal model with a frog ID on every occupied stone
The preceding construction contains no IDs. We now prove that its shadow moves
lift to the ordinary labelled rules, and conversely that every ordinary move
projects to a shadow move with the specified cut-crossing flags. -/
inductive Frog where
  | white (id : Nat) | black (id : Nat) | hole
  deriving DecidableEq, Repr
open Frog
abbrev Stones := List Frog
def shade : Frog → Tile | white _ => W | black _ => B | hole => H
def shape (s : Stones) : Word := s.map shade
def whiteID : Frog → Option Nat | white i => some i | _ => none
def blackID : Frog → Option Nat | black i => some i | _ => none
def whites (s : Stones) := s.filterMap whiteID
def blacks (s : Stones) := s.filterMap blackID

inductive TaggedAtom : Stones → Stones → Prop
  | ws (i) : TaggedAtom [white i,hole] [hole,white i]
  | bs (j) : TaggedAtom [hole,black j] [black j,hole]
  | wj (i j) : TaggedAtom [white i,black j,hole] [hole,black j,white i]
  | bj (i j) : TaggedAtom [hole,white i,black j] [black j,white i,hole]

inductive TaggedMove : Stones → Stones → Nat → Nat → Prop
  | inside (u v : Stones) {x y} (e : TaggedAtom x y) :
      TaggedMove (u ++ x ++ v) (u ++ y ++ v) 0 0
  | ws (m) (i) : TaggedMove (hole::m ++ [white i]) (white i::m ++ [hole]) 1 0
  | wj₁ (m) (i j) : TaggedMove (hole::m ++ [white i,black j]) (white i::m ++ [hole,black j]) 1 0
  | wj₂ (m) (i j) : TaggedMove (black j::hole::m ++ [white i]) (black j::white i::m ++ [hole]) 1 0
  | bs (m) (j) : TaggedMove (black j::m ++ [hole]) (hole::m ++ [black j]) 0 1
  | bj₁ (m) (i j) : TaggedMove (black j::m ++ [hole,white i]) (hole::m ++ [black j,white i]) 0 1
  | bj₂ (m) (i j) : TaggedMove (white i::black j::m ++ [hole]) (white i::hole::m ++ [black j]) 0 1

inductive TaggedWalk : Nat → Nat → Nat → Stones → Stones → Prop
  | nil (x) : TaggedWalk 0 0 0 x x
  | snoc {t a b c d x y z} : TaggedWalk t a b x y → TaggedMove y z c d →
      TaggedWalk (t+1) (a+c) (b+d) x z

theorem TaggedAtom.erase {u v} (e : TaggedAtom u v) : Atom (shape u) (shape v) := by
  cases e <;> first | exact .ws | exact .bs | exact .wj | exact .bj
theorem TaggedMove.erase {u v a b} (e : TaggedMove u v a b) :
    Move (shape u) (shape v) a b := by
  cases e with
  | inside u v e => simpa [shape] using Move.inside (shape u) (shape v) e.erase
  | ws m i => simpa [shape,shade] using Move.ws (shape m)
  | wj₁ m i j => simpa [shape,shade] using Move.wj₁ (shape m)
  | wj₂ m i j => simpa [shape,shade] using Move.wj₂ (shape m)
  | bs m j => simpa [shape,shade] using Move.bs (shape m)
  | bj₁ m i j => simpa [shape,shade] using Move.bj₁ (shape m)
  | bj₂ m i j => simpa [shape,shade] using Move.bj₂ (shape m)
theorem TaggedWalk.erase {s f t a b} (p : TaggedWalk t a b s f) :
    Walk t a b (shape s) (shape f) := by
  induction p with
  | nil => exact .nil _
  | snoc _ m ih => exact ih.snoc m.erase

theorem splitMap {x y z : Word} {s : Stones} (e : shape s = x++y++z) :
    ∃ u v w, s=u++v++w ∧ shape u=x ∧ shape v=y ∧ shape w=z := by
  rcases List.map_eq_append_iff.mp e with ⟨uv,w,rfl,h,hz⟩
  rcases List.map_eq_append_iff.mp h with ⟨u,v,rfl,hx,hy⟩
  exact ⟨u,v,w,rfl,hx,hy,hz⟩

@[simp] theorem shape_nil {s : Stones} : shape s = [] ↔ s=[] := List.map_eq_nil_iff
@[simp] theorem shape_W {s : Stones} {x : Word} :
    shape s = W::x ↔ ∃ i u, s=white i::u ∧ shape u=x := by
  constructor
  · intro e; rcases List.map_eq_cons_iff.mp e with ⟨f,u,rfl,h,h'⟩
    cases f <;> simp [shade] at h
    exact ⟨_,_,rfl,h'⟩
  · rintro ⟨_,_,rfl,rfl⟩; rfl
@[simp] theorem shape_B {s : Stones} {x : Word} :
    shape s = B::x ↔ ∃ i u, s=black i::u ∧ shape u=x := by
  constructor
  · intro e; rcases List.map_eq_cons_iff.mp e with ⟨f,u,rfl,h,h'⟩
    cases f <;> simp [shade] at h
    exact ⟨_,_,rfl,h'⟩
  · rintro ⟨_,_,rfl,rfl⟩; rfl
@[simp] theorem shape_H {s : Stones} {x : Word} :
    shape s = H::x ↔ ∃ u, s=hole::u ∧ shape u=x := by
  constructor
  · intro e; rcases List.map_eq_cons_iff.mp e with ⟨f,u,rfl,h,h'⟩
    cases f <;> simp [shade] at h
    exact ⟨_,rfl,h'⟩
  · rintro ⟨_,rfl,rfl⟩; rfl

theorem Atom.lift {x y} (e : Atom x y) {s} (hs : shape s=x) :
    ∃ r, TaggedAtom s r ∧ shape r=y := by
  cases e with
  | ws =>
    simp at hs; obtain ⟨i,rfl⟩ := hs
    exact ⟨_,.ws i,rfl⟩
  | bs =>
    simp at hs; obtain ⟨_,rfl,j,rfl⟩ := hs
    exact ⟨_,.bs j,rfl⟩
  | wj =>
    simp at hs; obtain ⟨i,_,rfl,j,rfl⟩ := hs
    exact ⟨_,.wj i j,rfl⟩
  | bj =>
    simp at hs; obtain ⟨_,rfl,i,_,rfl,j,rfl⟩ := hs
    exact ⟨_,.bj i j,rfl⟩

theorem Move.lift {x y a b} (e : Move x y a b) {s} (hs : shape s=x) :
    ∃ r, TaggedMove s r a b ∧ shape r=y := by
  cases e with
  | inside u v atom =>
    obtain ⟨f,m,g,rfl,hf,hm,hg⟩ := splitMap hs
    obtain ⟨r,k,hr⟩ := atom.lift hm
    exact ⟨_,.inside f g k, by simp [shape] at hf hg hr ⊢; simp [hf,hg,hr]⟩
  | ws m =>
    obtain ⟨p,s,q,rfl,hp,hm,hq⟩ := splitMap (x:=[H]) (y:=m) (z:=[W]) hs
    simp at hp hq; obtain ⟨i,rfl⟩ := hq; subst p
    exact ⟨_,.ws s i, by simp [shape,shade] at hm ⊢; rw [hm]⟩
  | wj₁ m =>
    obtain ⟨p,s,q,rfl,hp,hm,hq⟩ := splitMap (x:=[H]) (y:=m) (z:=[W,B]) hs
    simp at hp hq; obtain ⟨i,_,rfl,j,rfl⟩ := hq; subst p
    exact ⟨_,.wj₁ s i j, by simp [shape,shade] at hm ⊢; rw [hm]⟩
  | wj₂ m =>
    obtain ⟨p,s,q,rfl,hp,hm,hq⟩ := splitMap (x:=[B,H]) (y:=m) (z:=[W]) hs
    simp at hp hq; obtain ⟨j,rfl⟩ := hp; obtain ⟨i,rfl⟩ := hq
    exact ⟨_,.wj₂ s i j, by simp [shape,shade] at hm ⊢; rw [hm]⟩
  | bs m =>
    obtain ⟨p,s,q,rfl,hp,hm,hq⟩ := splitMap (x:=[B]) (y:=m) (z:=[H]) hs
    simp at hp hq; obtain ⟨j,rfl⟩ := hp; subst q
    exact ⟨_,.bs s j, by simp [shape,shade] at hm ⊢; rw [hm]⟩
  | bj₁ m =>
    obtain ⟨p,s,q,rfl,hp,hm,hq⟩ := splitMap (x:=[B]) (y:=m) (z:=[H,W]) hs
    simp at hp hq; obtain ⟨j,rfl⟩ := hp; obtain ⟨_,rfl,i,rfl⟩ := hq
    exact ⟨_,.bj₁ s i j, by simp [shape,shade] at hm ⊢; rw [hm]⟩
  | bj₂ m =>
    obtain ⟨p,s,q,rfl,hp,hm,hq⟩ := splitMap (x:=[W,B]) (y:=m) (z:=[H]) hs
    simp at hp hq; obtain ⟨i,_,rfl,j,rfl⟩ := hp; subst q
    exact ⟨_,.bj₂ s i j, by simp [shape,shade] at hm ⊢; rw [hm]⟩

theorem Walk.lift {x y a b t} (p : Walk t a b x y) {s} (hs : shape s=x) :
    ∃ r, TaggedWalk t a b s r ∧ shape r=y := by
  induction p with
  | nil => exact ⟨_,.nil _,hs⟩
  | snoc p m ih =>
    obtain ⟨r,k,hr⟩ := ih hs
    obtain ⟨f,l,hf⟩ := m.lift hr
    exact ⟨_,k.snoc l,hf⟩



/-- Read black IDs clockwise and white IDs counterclockwise. A cut crossing
changes the appropriate list by one left rotation; the other is unchanged. -/
def left (v : List Nat) := match v with | [] => [] | i::s => s++[i]
def turn (d : Nat) (v : List Nat) := if d=0 then v else left v

theorem TaggedMove.orders {s r a b} (m : TaggedMove s r a b) :
    (whites r).reverse = turn a (whites s).reverse ∧ blacks r = turn b (blacks s) := by
  cases m with
  | inside u v e =>
    cases e <;> simp [whites,blacks,whiteID,blackID,turn,List.filterMap_cons,List.append_assoc]
  | _ => simp [whites,blacks,whiteID,blackID,turn,left,List.filterMap_cons,List.append_assoc]
theorem TaggedMove.flags {s r a b} (m : TaggedMove s r a b) : a≤1 ∧ b≤1 := by
  cases m <;> decide

def strip (n a : Nat) : Nat → List Nat
  | 0 => []
  | s+1 => a%n :: strip n (a+1) s
def orbit (n a : Nat) := strip n a n

theorem strip_snoc (n a s : Nat) :
    strip n a (s+1) = strip n a s ++ [(a+s)%n] := by
  induction s generalizing a with
  | zero => simp [strip]
  | succ s ih =>
    change a%n :: strip n (a+1) (s+1) = a%n :: (strip n (a+1) s ++ [_])
    rw [ih, show a+1+s=a+(s+1) by omega]

theorem strip_congr {n a b} (h : a%n=b%n) (s) : strip n a s = strip n b s := by
  induction s generalizing a b with
  | zero => rfl
  | succ s ih =>
    have p : (a+1)%n=(b+1)%n := by
      rw [Nat.add_mod, h, ← Nat.add_mod]
    simp only [strip, h, ih p]

theorem orbit_congr {n a b} (h : a%n=b%n) : orbit n a=orbit n b := strip_congr h n
theorem orbit_left {n} (h : 0<n) (a) : left (orbit n a) = orbit n (a+1) := by
  cases n with
  | zero => omega
  | succ m =>
    change strip (m+1) (a+1) m ++ [a%(m+1)] = strip (m+1) (a+1) (m+1)
    rw [strip_snoc, show a+1+m = a+(m+1) by omega, Nat.add_mod_right]

theorem left_map (f : Nat → Nat) (s) :
    left (s.map f) = (left s).map f := by cases s <;> simp [left]

theorem turn_orbit {n d} (hn : 0<n) (hd : d≤1) (a) (f : Nat → Nat) :
    turn d ((orbit n a).map f) = (orbit n (a+d)).map f := by
  have split : d=0 ∨ d=1 := by omega
  rcases split with rfl | rfl
  · simp [turn]
  · simp [turn, left_map, orbit_left hn]

theorem TaggedWalk.orders {n t a b x y u v} (p : TaggedWalk t a b x y)
    (hn : 0<n) (fw fb : Nat → Nat)
    (hx : (whites x).reverse = (orbit n u).map fw)
    (hy : blacks x = (orbit n v).map fb) :
    (whites y).reverse = (orbit n (u+a)).map fw ∧ blacks y = (orbit n (v+b)).map fb := by
  induction p with
  | nil => simpa using And.intro hx hy
  | snoc p m ih =>
    obtain ⟨a,b⟩ := ih hx hy
    obtain ⟨c,d⟩ := m.orders
    obtain ⟨cw,cb⟩ := m.flags
    rw [a,turn_orbit hn cw] at c
    rw [b,turn_orbit hn cb] at d
    simpa [Nat.add_assoc] using And.intro c d

/-- A board is exactly determined by its shape and its two ordered ID lists. -/
theorem stones_ext {x y : Stones} (h : shape x = shape y)
    (hw : whites x = whites y) (hb : blacks x = blacks y) : x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [shape]
  | cons tag x ih =>
    cases y with
    | nil => simp [shape] at h
    | cons tag' y =>
      cases tag <;> cases tag' <;>
        simp_all [shape,shade,whites,blacks,whiteID,blackID,List.filterMap_cons] <;>
        apply ih <;> simp_all

/-- Slot labels in paper numbering. For whites we read clockwise from the
left, so reverse our counterclockwise list and the names 0,...,n−1.
Black slot j carries label (j+l) mod n. -/
def wOrd (n a : Nat) := ((orbit n a).map (fun i=>n-1-i)).reverse
def bOrd (n b : Nat) := orbit n b
def start (n : Nat) : Stones := (wOrd n 0).map white ++ [hole] ++ (bOrd n 0).map black
def finish (n k l : Nat) : Stones := (bOrd n l).map black ++ [hole] ++ (wOrd n k).map white

@[simp] theorem length_strip (n a s) : (strip n a s).length=s := by
  induction s generalizing a with
  | zero => rfl
  | succ s ih => simp [strip,ih]
@[simp] theorem length_orbit (n a) : (orbit n a).length=n := length_strip _ _ _
@[simp] theorem length_wOrd (n a) : (wOrd n a).length=n := by simp [wOrd]
@[simp] theorem length_bOrd (n a) : (bOrd n a).length=n := length_orbit _ _

@[simp] theorem shade_whites (l : List Nat) : (l.map white).map shade = List.replicate l.length W := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa only [List.map_cons, List.length_cons, List.replicate_succ,shade] using congrArg (List.cons W) ih
@[simp] theorem shade_blacks (l : List Nat) : (l.map black).map shade = List.replicate l.length B := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa only [List.map_cons, List.length_cons, List.replicate_succ,shade] using congrArg (List.cons B) ih
@[simp] theorem shape_start (n) : shape (start n)=init n := by
  simp only [start,shape,List.map_append,shade_whites,shade_blacks,length_wOrd,length_bOrd,
             init,show [hole].map shade=[H] from rfl]
@[simp] theorem shape_finish (n k l) : shape (finish n k l)=goal n := by
  simp only [finish,shape,List.map_append,shade_whites,shade_blacks,length_wOrd,length_bOrd,
             goal,show [hole].map shade=[H] from rfl]

@[simp] theorem white_white (l : List Nat) : (l.map white).filterMap whiteID = l := by
  induction l <;> simp_all [whiteID]
@[simp] theorem white_black (l : List Nat) : (l.map black).filterMap whiteID = [] := by
  induction l <;> simp_all [whiteID]
@[simp] theorem black_white (l : List Nat) : (l.map white).filterMap blackID = [] := by
  induction l <;> simp_all [blackID]
@[simp] theorem black_black (l : List Nat) : (l.map black).filterMap blackID = l := by
  induction l <;> simp_all [blackID]

@[simp] theorem whites_start (n) : whites (start n)=wOrd n 0 := by
  simp only [start,whites,List.filterMap_append,white_white,white_black,
       show [hole].filterMap whiteID=[] from rfl,List.append_nil]
@[simp] theorem whites_finish (n k l) : whites (finish n k l)=wOrd n k := by
  simp only [finish,whites,List.filterMap_append,white_white,white_black,
       show [hole].filterMap whiteID=[] from rfl,List.nil_append]
@[simp] theorem blacks_start (n) : blacks (start n)=bOrd n 0 := by
  simp only [start,blacks,List.filterMap_append,black_white,black_black,
       show [hole].filterMap blackID=[] from rfl,List.nil_append]
@[simp] theorem blacks_finish (n k l) : blacks (finish n k l)=bOrd n l := by
  simp only [finish,blacks,List.filterMap_append,black_white,black_black,
       show [hole].filterMap blackID=[] from rfl,List.append_nil]

theorem start_orders {t a b n f} (p : TaggedWalk t a b (start n) f) (hn : 0<n) :
    whites f = wOrd n a ∧ blacks f = bOrd n b := by
  obtain ⟨w,b⟩ := p.orders (u:=0) (v:=0) hn (fun i => n-1-i) id
     (by simp [wOrd]) (by simp [bOrd])
  exact ⟨by simpa [wOrd] using congrArg List.reverse w, by simpa [bOrd] using b⟩



theorem wOrd_inj_mod {n a b} (hn : 0<n) (h : wOrd n a = wOrd n b) : a%n=b%n := by
  cases n with
  | zero => omega
  | succ n =>
    have e := congrArg (fun s : List Nat => s.reverse.head?) h
    simp [wOrd,orbit,strip] at e
    have ha := Nat.mod_lt a (Nat.succ_pos n)
    have hb := Nat.mod_lt b (Nat.succ_pos n)
    simp only [Nat.succ_eq_add_one] at *
    omega
theorem bOrd_inj_mod {n a b} (hn : 0<n) (h : bOrd n a = bOrd n b) : a%n=b%n := by
  cases n with
  | zero => omega
  | succ n =>
    have e := congrArg List.head? h; simpa [bOrd,orbit,strip] using e

/-- Only moves of labelled frogs appear in the length predicate; it does not
refer to inversions, phases or the claimed progression. Flags just record which
primitive move constructor occurred and are existentially forgotten. -/
def Attainable (n k l t : Nat) : Prop :=
  ∃ a b, TaggedWalk t a b (start n) (finish n k l)

theorem labelled_iff_shadow {n k l t} (hn : 0<n) :
    Attainable n k l t ↔
      ∃ a b, Walk t a b (init n) (goal n) ∧ a%n=k%n ∧ b%n=l%n := by
  constructor
  · rintro ⟨a,b,p⟩
    obtain ⟨h,j⟩ := start_orders p hn
    rw [whites_finish] at h
    rw [blacks_finish] at j
    exact ⟨a,b,by simpa using p.erase,wOrd_inj_mod hn h.symm,bOrd_inj_mod hn j.symm⟩
  · rintro ⟨a,b,p,h,j⟩
    obtain ⟨y,e,hy⟩ := p.lift (shape_start n)
    obtain ⟨yw,yb⟩ := start_orders e hn
    have fy : y = finish n k l := by
      apply stones_ext
      · simpa using hy
      · simp only [whites_finish,yw,wOrd,orbit_congr h]
      · simp only [blacks_finish,yb,bOrd,orbit_congr j]
    exact ⟨a,b,fy ▸ e⟩

theorem formula_expand (n k l a b : Nat) :
    n*n+2*n+(n+1)*((k+n*a)+(l+n*b)) =
    n*n+2*n+(n+1)*(k+l) + n*(n+1)*(a+b) := by
  rw [show (k+n*a)+(l+n*b)=k+l+n*(a+b) by rw [Nat.mul_add]; omega, Nat.mul_add]
  ac_rfl

/-- Full exact spectrum for every positive balanced population, every target
rotation pair, and every natural length (not merely a shortest path). -/
theorem balanced_spectrum {n k l t : Nat} (hn : 0<n) (hk : k<n) (hl : l<n) :
    Attainable n k l t ↔
      ∃ h : Nat, t = n*n+2*n+(n+1)*(k+l)+n*(n+1)*h := by
  rw [labelled_iff_shadow hn]
  constructor
  · rintro ⟨a,b,e,ha,hb⟩
    refine ⟨a/n+b/n,?_⟩
    rw [Nat.mod_eq_of_lt hk] at ha
    rw [Nat.mod_eq_of_lt hl] at hb
    have xa : k+n*(a/n)=a := by simpa only [ha] using Nat.mod_add_div a n
    have xb : l+n*(b/n)=b := by simpa only [hb] using Nat.mod_add_div b n
    calc t = n*n+2*n+(n+1)*(a+b) := length_from_wraps e
         _ = _ := by simpa only [xa,xb] using formula_expand n k l (a/n) (b/n)
  · rintro ⟨h,ht⟩
    obtain ⟨u,e⟩ := all_windings hn (k+n*h) l
    have eqt : u=t := by
      rw [ht,length_from_wraps e]; simpa using formula_expand n k l h 0
    exact ⟨k+n*h,l,eqt ▸ e,by simp,rfl⟩

/-- Dudeney's specified (far-end) target, with twelve frogs on thirteen stones. -/
theorem dudeney_twelve (t : Nat) :
    Attainable 6 5 5 t ↔ ∃ h : Nat, t=118+42*h := by
  simpa using (balanced_spectrum (n:=6) (k:=5) (l:=5) (t:=t)
    (by decide) (by decide) (by decide))



/-! ## Cross-check the target formulas against labelled physical slot numbers
These are the literal labels during the final snapshot, not extra hypotheses. -/
theorem get_strip {i s : Nat} (h : i<s) (n a : Nat) :
    (strip n a s)[i]? = some ((a+i)%n) := by
  induction s generalizing i a with
  | zero => omega
  | succ s ih =>
    cases i with
    | zero => simp [strip]
    | succ i =>
      simp only [strip,List.getElem?_cons_succ]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (i:=i) (by omega) (a+1)

theorem reverse_index_mod {n k r : Nat} (hk : k<n) (hr : r<n) :
    n-1-((k+(n-1-r))%n) = (r+n-k)%n := by
  by_cases h : k≤r
  · rw [Nat.mod_eq_of_lt (a:=k+(n-1-r)) (by omega),
        Nat.mod_eq_sub_mod (a:=r+n-k) (b:=n) (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (a:=k+(n-1-r)) (b:=n) (by omega),
        Nat.mod_eq_of_lt (a:=k+(n-1-r)-n) (by omega),
        Nat.mod_eq_of_lt (a:=r+n-k) (by omega)]; omega

theorem white_label_at_slot {n k r} (hk : k<n) (hr : r<n) :
    (wOrd n k)[r]? = some ((r+n-k)%n) := by
  unfold wOrd
  rw [List.getElem?_reverse (by simpa using hr),List.getElem?_map,List.length_map,
      length_orbit]
  change Option.map _ (strip n k n)[n-1-r]? = _
  rw [get_strip (by omega),Option.map_some,reverse_index_mod hk hr]

theorem black_label_at_slot {n l r} (hr : r<n) :
    (bOrd n l)[r]? = some ((l+r)%n) := get_strip hr n l

theorem paper_white_slot {n k i} (hk : k<n) (hi : i<n) :
    (wOrd n k)[(i+k)%n]? = some i := by
  rw [white_label_at_slot hk (Nat.mod_lt _ (by omega))]
  congr 1
  by_cases h : i+k<n
  · rw [Nat.mod_eq_of_lt h,show i+k+n-k = i+n by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
  · rw [Nat.mod_eq_sub_mod (a:=i+k) (b:=n) (by omega),
        Nat.mod_eq_of_lt (a:=i+k-n) (by omega),
        show i+k-n+n-k = i by omega,Nat.mod_eq_of_lt hi]

theorem paper_black_slot {n l j} (hl : l<n) (hj : j<n) :
    (bOrd n l)[(j+n-l)%n]? = some j := by
  rw [black_label_at_slot (Nat.mod_lt _ (by omega))]
  congr 1
  by_cases h : j<l
  · rw [Nat.mod_eq_of_lt (a:=j+n-l) (by omega),
        show l+(j+n-l)=j+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  · rw [Nat.mod_eq_sub_mod (a:=j+n-l) (b:=n) (by omega),
        Nat.mod_eq_of_lt (a:=j+n-l-n) (by omega),
        show l+(j+n-l-n)=j by omega,Nat.mod_eq_of_lt hj]

theorem wOrd_zero (n) : wOrd n 0 = List.range n := by
  apply List.ext_getElem?
  intro i; by_cases hi : i<n
  · rw [white_label_at_slot (by omega) hi]; simp [hi,Nat.mod_eq_of_lt hi]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
theorem bOrd_zero (n) : bOrd n 0 = List.range n := by
  apply List.ext_getElem?
  intro i; by_cases hi : i<n
  · rw [black_label_at_slot hi]; simp [hi,Nat.mod_eq_of_lt hi]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem start_is_paper_start (n) : start n =
    (List.range n).map white ++ [hole] ++ (List.range n).map black := by
  simp [start,wOrd_zero,bOrd_zero]

/-- An independent explicit ID check for Dudeney's far-end exchange. -/
example : start 6 = [white 0,white 1,white 2,white 3,white 4,white 5,hole,
                     black 0,black 1,black 2,black 3,black 4,black 5] := rfl
example : finish 6 5 5 = [black 5,black 0,black 1,black 2,black 3,black 4,hole,
                          white 1,white 2,white 3,white 4,white 5,white 0] := rfl

/-- Whenever a legal path reaches the exchanged colour blocks, all labels are
forced by the two wrapping phases, irrespective of how the path got there. -/
theorem ending_is_finish {n t a b f} (hn : 0<n)
    (e : TaggedWalk t a b (start n) f) (hf : shape f = goal n) :
    f = finish n (a%n) (b%n) := by
  obtain ⟨hw,hb⟩ := start_orders e hn
  apply stones_ext
  · simpa using hf
  · simp only [whites_finish,hw,wOrd,orbit_congr (show a%n=(a%n)%n by simp)]
  · simp only [blacks_finish,hb,bOrd,orbit_congr (show b%n=(b%n)%n by simp)]

/-- Dudeney prescribes only the two far-end frog identities, rather than a
complete target permutation. On the exchanged shape these are precisely
his frog 12 at the original frog 1's stone, and frog 1 at frog 12's stone. -/
def DudeneyAttainable (t : Nat) : Prop :=
  ∃ f a b, TaggedWalk t a b (start 6) f ∧ shape f=goal 6 ∧
       f[0]? = some (black 5) ∧ f[12]? = some (white 0)

theorem far_pair_fixes_rotations (k l : Fin 6) :
    ((finish 6 k l)[0]? = some (black 5) ∧ (finish 6 k l)[12]? = some (white 0)) ↔
      k.val=5 ∧ l.val=5 := by
  have both : ∀ i j : Fin 6,
      ((finish 6 i j)[0]? = some (black 5) ∧ (finish 6 i j)[12]? = some (white 0)) ↔
        i.val=5 ∧ j.val=5 := by decide
  exact both k l

theorem problem_48_exact (t : Nat) : DudeneyAttainable t ↔ ∃ h : Nat, t=118+42*h := by
  rw [← dudeney_twelve]
  constructor
  · rintro ⟨f,a,b,p,goalShape,h0,h12⟩
    have eq := ending_is_finish (by decide : 0<6) p goalShape
    rw [eq] at h0 h12
    obtain ⟨ka,lb⟩ := (far_pair_fixes_rotations ⟨a%6,Nat.mod_lt _ (by decide)⟩
      ⟨b%6,Nat.mod_lt _ (by decide)⟩).mp ⟨h0,h12⟩
    change a%6=5 at ka; change b%6=5 at lb
    rw [ka,lb] at eq; exact ⟨a,b,eq ▸ p⟩
  · rintro ⟨a,b,p⟩
    exact ⟨_,a,b,p,shape_finish 6 5 5,rfl,rfl⟩

#print axioms balanced_spectrum
#print axioms dudeney_twelve
#print axioms problem_48_exact
#print axioms start_is_paper_start
#print axioms paper_white_slot
#print axioms paper_black_slot
end FrogsRing


