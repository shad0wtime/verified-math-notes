import Sowing
namespace Sowing

theorem skip_before (p x : Word) {y : Word} (h : Sow 0 x y) :
    Sow 0 (p ++ x) (p ++ y) := by
  induction p with
  | nil => exact h
  | cons z zs ih =>
    apply Sow.pit (v:=z) (h:=0) (out:=z) (nh:=0) _ ih
    cases z <;> simp [choices]

theorem pad {k n r b} (hp : Play k n r b) (m : Nat) :
    Play k (m+n) r (List.replicate m k ++ b) := by
  induction hp with
  | start => simpa [List.replicate_append_replicate] using (Play.start (k:=k) (n:=m+n))
  | score hp hs ih => exact .score ih (skip_before _ _ hs)

def Feasible (k n r : Nat) := ∃ b, Play k n r b

theorem extend {k m n r} (hp : Feasible k m r) (hn : m≤n) : Feasible k n r := by
  obtain ⟨w,hw⟩ := hp
  obtain h : n-m+m=n := by omega
  exact ⟨_,h ▸ pad hw (n-m)⟩

theorem exactThreshold {k m r} (lower : ∀ n w, Play k n r w → m≤n) (hw : Feasible k m r)
    (n : Nat) : Feasible k n r ↔ m ≤ n :=
  ⟨fun ⟨w,h⟩ => lower n w h, fun h => extend hw h⟩

def enough (n : Nat) : Option Nat → Prop
  | some m => m ≤ n
  | none => False
end Sowing
