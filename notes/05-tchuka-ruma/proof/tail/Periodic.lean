import Sowing

/-!
# Infinite no-wrap scoring histories and periodic starts

Pits are zero-indexed: pit 0 is the nearest ordinary pit, not the store.
`hand t d` is the hand just after passing pit d on turn t. Thus
`hand t 0 = 1` is exactly the final successful drop into the store.
All local transitions use the original finite-game `Sowing.choices`.
-/
namespace Sowing.Descents
open Sowing

def Eventually (p : Nat → Prop) : Prop := ∃ T, ∀ t, T ≤ t → p t

structure History where
  start : Nat → Nat
  pile : Nat → Nat → Nat
  hand : Nat → Nat → Nat
  move : ∀ t d, (pile (t+1) d, hand t d) ∈ choices (hand t (d+1)) (pile t d)
  support : ∀ t d, hand t d = 0 ↔ start t < d
  score : ∀ t, hand t 0 = 1

def word (v : Nat → Nat) : Nat → Word
  | 0 => []
  | d+1 => v d :: word v d

/-- Cutting any turn at a boundary is an actual sowing in the original sense.
At or beyond the first boundary above its start the incoming hand is zero. -/
theorem history_sow (G : History) (t n : Nat) :
    Sow (G.hand t n) (word (G.pile t) n) (word (G.pile (t+1)) n) := by
  induction n with
  | zero => simpa [word,G.score t] using Sow.store
  | succ n ih => exact .pit (G.move t n) ih

theorem history_sow_from_start (G : History) (t n : Nat) (above : G.start t < n) :
    Sow 0 (word (G.pile t) n) (word (G.pile (t+1)) n) := by
  simpa [(G.support t n).mpr above] using history_sow G t n

private theorem skip_data {h v z : Nat} (s : (z,0) ∈ choices h v) :
    h=0 ∧ z=v := by
  cases h with
  | zero => cases v <;> simp_all [choices]
  | succ h => cases h with
    | zero => cases v <;> simp [choices] at s
    | succ h => simp [choices] at s

/-- Only the skip/pick decision at a free start can be nondeterministic. -/
private theorem same_choice {h v x j y l : Nat}
    (p : (x,j) ∈ choices h v) (q : (y,l) ∈ choices h v)
    (flag : j=0 ↔ l=0) : x=y ∧ j=l := by
  cases h with
  | zero =>
    cases v with
    | zero => simp [choices] at p q; obtain ⟨rfl,rfl⟩ := p; exact ⟨q.1.symm,q.2.symm⟩
    | succ v =>
      simp [choices] at p q
      rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all
  | succ h =>
    cases h with
    | zero =>
      cases v with
      | zero => simp [choices] at p
      | succ v => simp [choices] at p q; exact ⟨p.1.trans q.1.symm,p.2.trans q.2.symm⟩
    | succ h => simp [choices] at p q; exact ⟨p.1.trans q.1.symm,p.2.trans q.2.symm⟩

private theorem long_hand {h v x j : Nat} (p : (x,j) ∈ choices h v) (big : 2≤h) :
    j+1=h := by
  cases h with
  | zero => omega
  | succ h => cases h with
    | zero => omega
    | succ h => simp [choices] at p; omega

private theorem relay_empty {v x j : Nat} (p : (x,j) ∈ choices 1 v) : x=0 := by
  cases v with
  | zero => simp [choices] at p
  | succ v => exact (by simpa [choices] using p : x=0 ∧ j=v+2).1

/-- For legal nonzero incoming streams, equal eventual inputs give equal eventual
outputs even if the piles initially differ. If a relay occurs, it synchronizes
the two pile states. If none occurs, both outgoing hands just decrease by one. -/
theorem stream_locality {v w i i' o o' : Nat → Nat}
    (left : ∀ t, (v (t+1), o t) ∈ choices (i t) (v t))
    (right : ∀ t, (w (t+1), o' t) ∈ choices (i' t) (w t))
    (same : Eventually (fun t => i t=i' t))
    (pos : Eventually (fun t => 0<i t)) :
    Eventually (fun t => o t=o' t) := by
  obtain ⟨A, hs⟩ := same
  obtain ⟨B, hp⟩ := pos
  let T := max A B
  have eqs (t : Nat) (ht : T≤t) := hs t (Nat.le_trans (Nat.le_max_left ..) ht)
  have ips (t : Nat) (ht : T≤t) := hp t (Nat.le_trans (Nat.le_max_right ..) ht)
  by_cases hits : ∃ t, T≤t ∧ i t=1
  · obtain ⟨r, hr, h1⟩ := hits
    have l := left r
    have q := right r
    rw [← eqs r hr, h1] at q
    rw [h1] at l
    have agree : v (r+1)=w (r+1) := (relay_empty l).trans (relay_empty q).symm
    have step (t : Nat) (ht : r+1 ≤ t) (vw : v t=w t) :
        v (t+1)=w (t+1) ∧ o t=o' t := by
      have hi := ips t (by omega)
      have e := eqs t (by omega)
      have l := left t
      have q := right t
      rw [← e,← vw] at q
      apply same_choice l q
      constructor
      · intro z
        rw [z] at l
        have := (skip_data l).1
        omega
      · intro z
        rw [z] at q
        have := (skip_data q).1
        omega
    have allp (j : Nat) : v (r+1+j)=w (r+1+j) := by
      induction j with
      | zero => exact agree
      | succ j ih => exact (step (r+1+j) (by omega) ih).1
    refine ⟨r+1,fun t ht => (step t ht ?_).2⟩
    simpa [Nat.add_sub_of_le ht] using allp (t-(r+1))
  · refine ⟨T,?_⟩
    intro t ht
    have notOne : i t≠1 := fun h => hits ⟨t,ht,h⟩
    have h := ips t ht
    have e := eqs t ht
    have x := long_hand (left t) (by omega)
    have y := long_hand (right t) (by omega)
    omega

/-- Two successive incoming last seeds cannot relay at an ordinary pit:
the first one emptied it. -/
theorem no_eventual_last_seed (G : History) (d : Nat) :
    ¬ Eventually (fun t => G.hand t (d+1)=1) := by
  rintro ⟨T,h⟩
  have first := G.move T d
  have next := G.move (T+1) d
  rw [h T (by omega)] at first
  rw [h (T+1) (by omega), relay_empty first] at next
  simp [choices] at next

private def roof (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => max (roof s t) (s t+1)

private theorem before_roof {s : Nat → Nat} {n j : Nat} (hj : j<n) :
    s j < roof s n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : j=n
    · subst j; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right ..)
    · exact Nat.lt_of_lt_of_le (ih (by omega)) (Nat.le_max_left ..)

private theorem untouched (G : History) (n d : Nat)
    (out : ∀ t, t<n → G.start t<d) : G.pile n d=G.pile 0 d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have p := G.move n d
    rw [(G.support n d).mpr (out n (by omega))] at p
    exact (skip_data p).2.trans (ih (fun t h => out t (by omega)))

/-- Two spatially translated outer halves receive the same single turn if
the starts are translated by the same distance and the outer piles match. -/
theorem translated_turn (G : History) {t u a D : Nat}
    (ss : G.start u=G.start t+a) (pp : ∀ d, D≤d → G.pile t d=G.pile u (d+a)) :
    ∀ d, D≤d → G.hand t d=G.hand u (d+a) ∧ G.pile (t+1) d=G.pile (u+1) (d+a) := by
  have loop : ∀ q d, G.start t+1-d=q → D≤d →
      G.hand t d=G.hand u (d+a) ∧ G.pile (t+1) d=G.pile (u+1) (d+a) := by
    intro q
    induction q with
    | zero =>
      intro d he hd
      have x := (G.support t d).mpr (by omega)
      have y := (G.support u (d+a)).mpr (by omega)
      have l := G.move t d
      have r := G.move u (d+a)
      rw [x] at l
      rw [y] at r
      exact ⟨x.trans y.symm,(skip_data l).2.trans ((pp d hd).trans (skip_data r).2.symm)⟩
    | succ q ih =>
      intro d he hd
      have ri := (ih (d+1) (by omega) (by omega)).1
      have ord : d+1+a=d+a+1 := by omega
      rw [ord] at ri
      have l := G.move t d
      have r := G.move u (d+a)
      rw [← ri,← pp d hd] at r
      have eq := same_choice l r (by rw [G.support,G.support,ss]; omega)
      exact ⟨eq.2,eq.1⟩
  exact fun d hd => loop _ d rfl hd

/-- Periodic starts and a matching tail generate translated incoming streams at
some cut D. No periodicity of the interior pile histories is assumed. -/
theorem translated_cut (G : History) {m a : Nat}
    (starts : Eventually (fun t => G.start (t+m)=G.start t+a))
    (tail : Eventually (fun d => G.pile 0 d=G.pile 0 (d+a))) :
    ∃ D, Eventually (fun t => G.hand t D=G.hand (t+m) (D+a)) := by
  obtain ⟨T,hs⟩ := starts
  obtain ⟨d₀,hp⟩ := tail
  let D := max d₀ (roof G.start (T+m))
  have fresh (n d : Nat) (le : n≤T+m) (hd : D≤d) : G.pile n d=G.pile 0 d := by
    apply untouched
    intro j hj
    have l : G.start j < roof G.start (T+m) := before_roof (by omega)
    have cut : roof G.start (T+m) ≤ D := Nat.le_max_right ..
    omega
  have init (d : Nat) (hd : D≤d) : G.pile T d=G.pile (T+m) (d+a) := by
    have lower : d₀ ≤ D := Nat.le_max_left ..
    exact (fresh T d (by omega) hd).trans ((hp d (by omega)).trans (fresh (T+m) (d+a) (by omega) (by omega)).symm)
  have allp (j : Nat) : ∀ d, D≤d → G.pile (T+j) d=G.pile (T+j+m) (d+a) := by
    induction j with
    | zero => simpa using init
    | succ j ih =>
      intro d hd
      have z := (translated_turn G (hs (T+j) (by omega)) ih d hd).2
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using z
  refine ⟨D,T,?_⟩
  intro t ht
  have ij : T+(t-T)=t := by omega
  have p := allp (t-T)
  rw [ij] at p
  exact (translated_turn G (hs t ht) p D (Nat.le_refl _)).1

/-- Periodic translations of the starts of an infinite scoring history are
impossible whenever they match the eventual spatial period of the initial board
and the starts eventually pass every fixed pit. This covers both tail types in
the bounded-descents proof. -/
theorem periodic_start_obstruction (G : History) {m a : Nat}
    (nontrivial : 0<a)
    (outward : ∀ d, Eventually (fun t => d<G.start t))
    (starts : Eventually (fun t => G.start (t+m)=G.start t+a))
    (tail : Eventually (fun d => G.pile 0 d=G.pile 0 (d+a))) : False := by
  obtain ⟨D,cut⟩ := translated_cut G starts tail
  have descend (d : Nat) (hi : Eventually (fun t => G.hand t (d+1)=G.hand (t+m) (d+1+a))) :
      Eventually (fun t => G.hand t d=G.hand (t+m) (d+a)) := by
    have ph := outward d
    obtain ⟨T,e⟩ := ph
    have pos : Eventually (fun t => 0<G.hand t (d+1)) := by
      refine ⟨T,?_⟩; intro t ht
      have := e t ht
      have sup := G.support t (d+1)
      omega
    have hi' : Eventually (fun t => G.hand t (d+1)=G.hand (t+m) (d+a+1)) := by
      have v : d+1+a=d+a+1 := by omega
      simpa only [v] using hi
    apply stream_locality (v:=fun t=>G.pile t d) (w:=fun t=>G.pile (t+m) (d+a)) (left:=fun t=>G.move t d) (right:=?_ ) hi' pos
    intro t
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using G.move (t+m) (d+a)
  have travel : ∀ d, Eventually (fun t => G.hand t d=G.hand (t+m) (d+a)) →
      Eventually (fun t => G.hand t 0=G.hand (t+m) a) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => exact fun h => ih (descend d h)
  obtain ⟨T,z⟩ := travel D cut
  cases a with
  | zero => omega
  | succ a =>
    apply no_eventual_last_seed G a
    refine ⟨T+m,?_⟩
    intro t ht
    have he := z (t-m) (by omega)
    have time : t-m+m=t := by omega
    change G.hand (t-m) 0 = G.hand (t-m+m) (a+1) at he
    rw [time,G.score] at he
    exact he.symm

#print axioms history_sow
#print axioms stream_locality
#print axioms periodic_start_obstruction

end Sowing.Descents

