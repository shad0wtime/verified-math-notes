import Sowing
namespace Sowing

abbrev InverseMap := Array (Nat × Nat)
def back (t : InverseMap) (q : Nat) := lookup t q (0,0)
def inverseOK (a b : Graph) (t : InverseMap) : Bool :=
 (List.range t.size).all fun i =>
  let p := back t i
  decide ((node b i).final = true → (node a p.1).final = true ∧ p.2=1) &&
  (node b i).edges.all fun z =>
     decide (z.2 < t.size) &&
     (node a p.1).edges.any fun e =>
        let d := back t z.2
        (d.1==e.2) && decide ((z.1,d.2) ∈ choices p.2 e.1)

/-- Every accepted output path lifts to a genuine prior word and an actual turn.
Unlike the upper-bound simulation, this direction is useful for exact languages. -/
theorem inverse_simulate {a b t} (ok : inverseOK a b t = true) :
  ∀ ys i, i < t.size → Accept b i ys →
    ∃ xs, Accept a (back t i).1 xs ∧ Sow (back t i).2 xs ys := by
  intro ys; induction ys with
  | nil =>
    intro i hi acc
    have hc := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
    have hb : (node b i).final = true := acc
    simp [hb] at hc
    exact ⟨[],hc.1.1,hc.1.2 ▸ Sow.store⟩
  | cons z ys ih =>
    intro i hi acc
    obtain ⟨j,he,hy⟩ := acc
    have hc := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
    rw [Bool.and_eq_true] at hc
    have hs := List.all_eq_true.mp hc.2 (z,j) he
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at hs
    obtain ⟨v,hv,link,hact⟩ := hs.2
    obtain ⟨xs,hxs,hsow⟩ := ih j hs.1 hy
    exact ⟨v.1::xs,⟨v.2,hv,link ▸ hxs⟩,.pit hact hsow⟩

def Realizes (k r : Nat) (g : Graph) : Prop :=
  ∀ w, Accept g 0 w → Play k w.length r w

theorem realizes0 (k : Nat) : Realizes k 0 (uniform k) := by
  have u : ∀ w, Accept (uniform k) 0 w → w=List.replicate w.length k := by
    intro w; induction w with
    | nil => simp
    | cons v vs ih =>
      intro h
      obtain ⟨j,e,tail⟩ := h
      have t : v=k ∧ j=0 := by simpa [uniform,node,lookup] using e
      obtain ⟨rfl,rfl⟩ := t
      simp [List.replicate_succ,←ih tail]
  intro w h
  have e := u w h
  have h0 := Play.start (k:=k) (n:=w.length)
  rwa [←e] at h0

theorem realizes_succ {k r a b t} (ha : Realizes k r a)
    (ok : inverseOK a b t = true) (seen : 0<t.size) (rt : back t 0=(0,0)) :
    Realizes k (r+1) b := by
  intro w hw
  obtain ⟨x,hx,hs⟩ := inverse_simulate ok w 0 seen hw
  rw [rt] at hx hs
  have h := Play.score (ha x hx) hs
  rw [sow_length hs]; exact h

end Sowing
