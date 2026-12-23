import CarryBounds
import Chunk
namespace Sowing.Packed

/-- Each reachable state of the final input DFA has exactly one associated hand.
The inverse lookup carries its own checked back-pointer, so no correctness of a
hash table or of the certificate generator is assumed. -/
structure Frontier where
  n : Nat
  state : Nat → Nat
  hand : Nat → Nat
  indexPlusOne : Nat → Nat

def frontCell (g : Graph) (cap : Nat) (f : Frontier) (i : Nat) : Bool :=
  let q := f.state i
  let h := f.hand i
  decide (h = 0 → (node g q).final = false) &&
  (node g q).edges.all (fun e =>
    (reverseChoices cap h e.1).all (fun a =>
       let j := f.indexPlusOne e.2 - 1
       decide (0 < f.indexPlusOne e.2 ∧ j < f.n ∧ f.state j = e.2 ∧ f.hand j = a.2)))

def FrontRegion (g : Graph) (cap : Nat) (f : Frontier) (lo hi : Nat) : Prop :=
   ∀ i, lo≤i → i<hi → frontCell g cap f i = true

theorem checkFront {g cap f lo hi}
   (ok : allBelow (fun j => frontCell g cap f (lo+j)) (hi-lo)=true) : FrontRegion g cap f lo hi := by
  intro i hlo hhi
  have z := allBelow_spec ok (i:=i-lo) (by omega)
  have e : lo+(i-lo)=i := by omega
  rwa [e] at z

theorem joinFront {g cap f lo mid hi} (l : FrontRegion g cap f lo mid) (r : FrontRegion g cap f mid hi) :
  FrontRegion g cap f lo hi := by
  intro i hlo hhi; by_cases h:i<mid
  · exact l i hlo h
  · exact r i (by omega) hhi

theorem frontierBlocks {g cap f} (ok : FrontRegion g cap f 0 f.n) {h x y e}
   (mv : Backward cap h x y e) (endHand : e=0) :
   ∀ i, i<f.n → f.hand i=h → ¬Accept g (f.state i) x := by
  induction mv with
  | nil =>
    intro i hi hand acc
    have hc := ok i (by omega) hi
    have hh : f.hand i=0 := hand.trans endHand
    have fa : (node g (f.state i)).final=true := acc
    simp [frontCell,hh,fa] at hc
  | @step h v z nh xs ys e tr rest ih =>
    intro i hi hand acc
    obtain ⟨s,edge,tail⟩ := acc
    have hc := ok i (by omega) hi
    simp [frontCell,List.all_eq_true] at hc
    have hinst := hc.2 v s edge z nh (hand ▸ tr)
    obtain ⟨_,hj,hstate,hhand⟩ := hinst
    apply ih endHand _ hj hhand; rw [hstate]; exact tail

end Sowing.Packed
