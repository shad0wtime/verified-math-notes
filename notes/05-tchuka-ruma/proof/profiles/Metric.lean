import Chunk
namespace Sowing.Packed

structure Metric where
  n : Nat
  value : Nat → Nat
def height (d : Metric) (i : Nat) := if i<d.n then d.value i else 0
def goodDistance (g : Graph) (d : Metric) (q : Nat) : Bool :=
  decide ((node g q).final = true → height d q = 0) &&
  (node g q).edges.all (fun e => decide (height d q ≤ 1+height d e.2))

def DistRegion (g : Graph) (d : Metric) (lo hi : Nat) : Prop :=
  ∀ q, lo≤q → q<hi → goodDistance g d q=true

theorem distRegion {g d lo hi}
  (ok : allBelow (fun i => goodDistance g d (lo+i)) (hi-lo) = true) : DistRegion g d lo hi := by
  intro q hlo hhi
  have h := allBelow_spec ok (i:=q-lo) (by omega)
  have e : lo+(q-lo)=q := by omega
  rwa [e] at h

theorem joinDist {g d lo mid hi} (a : DistRegion g d lo mid) (b : DistRegion g d mid hi) :
  DistRegion g d lo hi := by
  intro q hlo hhi; by_cases h : q<mid
  · exact a q hlo h
  · exact b q (by omega) hhi

theorem metricBound {g d} (ok : DistRegion g d 0 d.n) :
  ∀ w q, Accept g q w → height d q ≤ w.length := by
  intro w
  induction w with
  | nil =>
    intro q h
    by_cases hq : q<d.n
    · have c := ok q (by omega) hq
      have hf : (node g q).final=true := h
      simp [goodDistance,hf] at c
      simp [c.1]
    · simp [height,hq]
  | cons v vs ih =>
    intro q h
    obtain ⟨s,edge,rest⟩ := h
    by_cases hq : q<d.n
    · have c := ok q (by omega) hq
      simp [goodDistance,List.all_eq_true] at c
      have u := c.2 v s edge
      have h := ih s rest
      simp only [List.length_cons]; omega
    · simp [height,hq]

theorem metricLeast {k r g d} (covers : Covers k r g) (ok : DistRegion g d 0 d.n) {n w}
   (hp : Play k n r w) : height d 0 ≤ n := by
  simpa [play_length hp] using metricBound ok w 0 (covers n w hp)
end Sowing.Packed
