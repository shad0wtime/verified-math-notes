import Cut
import PhysicalCounting
import Geometry

namespace FrustratedParking.Assembly
open Cut Counting BlockProduct Geometry

def blockLen (groups : List Group) : Nat :=
  (groups.map (fun g => g.followers+1)).sum

def carCount : List (List Group) → Nat
  | [] => 0
  | g::gs => blockLen g + carCount gs

def specBlocks (shapes : List (List Group)) : List Block :=
  shapes.map (fun g => ⟨g.length,freeCount (groupKinds g)⟩)

/-- Every within-block comparison is specified by the group sizes. Different
groups use strictly increasing preferences; adjacent blocks have no comparison
constraint. Compatible forces only the prescribed lucky leaders, and rejects
luck on a follower, which actual parking cannot exhibit. -/
def groupedGood : List (List Group) → Street → Street → Prop
  | [], v, ps => v = [] ∧ ps = []
  | g::gs,v,ps =>
    ∃ labels q bs w, labels.Pairwise (· < ·) ∧ labels.length = g.length ∧
      ps = groupPrefs g labels ++ q ∧
      drive (groupPrefs g labels) v = some (bs,w) ∧ compatible (groupKinds g) bs ∧
      groupedGood gs w q

noncomputable def groupedPairs (shapes : List (List Group)) (h : Nat) : List (Street × Street) := by
  classical
  exact sigmaEnum (layouts (carCount shapes) (road (carCount shapes+h)))
    (fun v => (words (road (carCount shapes+h)) (carCount shapes)).filter
      (fun ps => decide (groupedGood shapes v ps)))

theorem groupedPairs_spec (shapes : List (List Group)) (h : Nat) (v ps : Street) :
    (v,ps) ∈ groupedPairs shapes h ↔
      v.Sublist (road (carCount shapes+h)) ∧ v.length=carCount shapes ∧
      ps.length=carCount shapes ∧ (∀ x ∈ ps, x < carCount shapes+h) ∧
      groupedGood shapes v ps := by
  classical
  simp [groupedPairs,sigmaEnum_spec,layouts_spec,words_spec,road,and_assoc]

theorem groupedPairs_nodup (shapes : List (List Group)) (h : Nat) :
    (groupedPairs shapes h).Nodup := by
  classical
  apply sigmaEnum_nodup _ _ (layouts_nodup _ _ (road_nodup _))
  intro v hv
  exact List.Pairwise.filter _ (words_nodup _ (road_nodup _) _)

theorem grouped_occupancy (shapes : List (List Group)) (h : Nat) (a : Street × Street)
    (ha : a ∈ groupedPairs shapes h) :
    (occupiedRoad (carCount shapes+h) a.1).length = h := by
  obtain ⟨v,ps⟩ := a
  obtain ⟨sub,sz,_⟩ := (groupedPairs_spec shapes h v ps).mp ha
  have eq := occupiedRoad_length sub
  change (occupiedRoad (carCount shapes+h) v).length = h
  omega

end FrustratedParking.Assembly
