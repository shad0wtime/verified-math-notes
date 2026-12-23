import Sowing

/-! A turn is read left to right by `Sow`, while a column reads turns in
chronological order.  These are equivalent descriptions of the *same* game. -/
namespace Sowing.Cutoff
open Sowing

inductive Col : List Nat → Nat → List Nat → Nat → Prop where
  | nil {v} : Col [] v [] v
  | cons {h hs v z j js w} : (z,j) ∈ choices h v → Col hs z js w →
      Col (h::hs) v (j::js) w

/-- A rectangular stack of moves with the specified incoming hands. -/
def Rows : List Nat → Word → Word → Prop
  | [], a, b => a = b
  | h::hs, a, b => ∃ c, Sow h a c ∧ Rows hs c b

theorem rows_empty {hs b} (rr : Rows hs [] b) :
    (∀ h ∈ hs, h=1) ∧ b=[] := by
  induction hs with
  | nil => exact ⟨by simp, rr.symm⟩
  | cons h hs ih =>
    rcases rr with ⟨c, sow, rest⟩
    cases sow
    obtain ⟨hands,final⟩ := ih rest
    exact ⟨by simpa using hands,final⟩

theorem empty_rows {hs : List Nat} (hh : ∀ h ∈ hs, h=1) : Rows hs [] [] := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    have eq := hh h (by simp)
    subst h
    exact ⟨[],.store,ih (fun x hx => hh x (by simp [hx]))⟩

theorem split_pit {hs v a b} (rr : Rows hs (v::a) b) :
    ∃ js w tail, b=w::tail ∧ Col hs v js w ∧ Rows js a tail := by
  induction hs generalizing v a b with
  | nil => exact ⟨[],v,a,rr.symm,.nil,rfl⟩
  | cons h hs ih =>
    obtain ⟨c,sow,rr⟩ := rr
    cases sow with
    | @pit _ _ out j _ mids picked sub =>
      obtain ⟨js,w,tail,eq,cc,others⟩ := ih rr
      exact ⟨j::js,w,tail,eq,.cons picked cc,mids,sub,others⟩

theorem join_pit {hs js v w} (cc : Col hs v js w) {a b}
    (rr : Rows js a b) : Rows hs (v::a) (w::b) := by
  induction cc generalizing a b with
  | nil => exact congrArg (_ :: ·) rr
  | cons pick _ ih =>
    obtain ⟨mid,sow,rest⟩ := rr
    exact ⟨_ , .pit pick sow, ih rest⟩

/-- A walk of n uniform pit columns; the dropped value is the final pit
content, which never affects another column. -/
inductive Walk (k : Nat) : List Nat → Nat → List Nat → Prop where
  | nil {hs} : Walk k hs 0 hs
  | cons {hs js ts w n} : Col hs k js w → Walk k js n ts →
      Walk k hs (n+1) ts

theorem walk_append {k x y z n m} (p : Walk k x n y) (q : Walk k y m z) :
    Walk k x (n+m) z := by
  induction p with
  | nil => simpa using q
  | cons c _ ih => simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using (Walk.cons c (ih q))

theorem walk_of_rows {k n hs b} (rr : Rows hs (List.replicate n k) b) :
    ∃ ts, Walk k hs n ts ∧ ∀ h ∈ ts, h=1 := by
  induction n generalizing hs b with
  | zero => exact ⟨hs,.nil,(rows_empty rr).1⟩
  | succ n ih =>
    rw [List.replicate_succ] at rr
    obtain ⟨js,w,tail,_,c,rr⟩ := split_pit rr
    obtain ⟨ts,p,hh⟩ := ih rr
    exact ⟨ts,.cons c p,hh⟩

theorem rows_of_walk {k hs n ts} (p : Walk k hs n ts) (hh : ∀ h ∈ ts,h=1) :
    ∃ b, Rows hs (List.replicate n k) b := by
  induction p with
  | nil => exact ⟨[],empty_rows hh⟩
  | cons c _ ih =>
    obtain ⟨b,rr⟩ := ih hh
    exact ⟨_, by simpa [List.replicate_succ] using join_pit c rr⟩

theorem rows_snoc {hs x y z h} (rr : Rows hs x y) (s : Sow h y z) :
    Rows (hs++[h]) x z := by
  induction hs generalizing x with
  | nil => exact ⟨z,by simpa [show x=y from rr] using s,rfl⟩
  | cons i hs ih =>
    obtain ⟨c,t,rr⟩ := rr
    exact ⟨c,t,ih rr⟩

theorem rows_of_play {k n r b} (p : Play k n r b) :
    Rows (List.replicate r 0) (List.replicate n k) b := by
  induction p with
  | start => rfl
  | score _ s ih =>
    rw [List.replicate_succ']
    exact rows_snoc ih s

theorem play_of_rows_aux {k n t x r b} (hp : Play k n t x)
    (rr : Rows (List.replicate r 0) x b) : Play k n (t+r) b := by
  induction r generalizing t x with
  | zero =>
    have he : x=b := rr
    simpa [he] using hp
  | succ r ih =>
    rw [List.replicate_succ] at rr
    obtain ⟨c,s,rr⟩ := rr
    simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using ih (.score hp s) rr

theorem feasible_iff_walk (k n r : Nat) :
    (∃ b, Play k n r b) ↔
      ∃ ts, Walk k (List.replicate r 0) n ts ∧ ∀ h ∈ ts,h=1 := by
  constructor
  · rintro ⟨b,p⟩
    exact walk_of_rows (rows_of_play p)
  · rintro ⟨ts,p,hh⟩
    obtain ⟨b,rr⟩ := rows_of_walk p hh
    exact ⟨b, by simpa using play_of_rows_aux Play.start rr⟩

end Sowing.Cutoff
