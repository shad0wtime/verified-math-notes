import K1
import Padding
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open Sowing
namespace Profile1
private def d1 : Array Nat := #[1,0,1]
private theorem low1 {n b} (hp : Play 1 n 1 b) : 1 ≤ n := least_bound K1.c1 (d:=d1) (by decide +kernel) hp
private def d2 : Array Nat := #[3,6,2,5,1,4,0,3,2,1]
private theorem low2 {n b} (hp : Play 1 n 2 b) : 3 ≤ n := least_bound K1.c2 (d:=d2) (by decide +kernel) hp
private def d3 : Array Nat := #[3,10,2,9,1,8,0,4,7,3,6,2,5,1,4,3,2,1]
private theorem low3 {n b} (hp : Play 1 n 3 b) : 3 ≤ n := least_bound K1.c3 (d:=d3) (by decide +kernel) hp
private def d4 : Array Nat := #[7,6,5,4,3,2,1,0,4,3,2,1]
private theorem low4 {n b} (hp : Play 1 n 4 b) : 7 ≤ n := least_bound K1.c4 (d:=d4) (by decide +kernel) hp
private def d5 : Array Nat := #[7,6,5,4,8,3,7,2,6,1,5,0,4,3,2,1]
private theorem low5 {n b} (hp : Play 1 n 5 b) : 7 ≤ n := least_bound K1.c5 (d:=d5) (by decide +kernel) hp
private def d6 : Array Nat := #[11,10,9,8,7,6,5,4,3,2,1,0]
private theorem low6 {n b} (hp : Play 1 n 6 b) : 11 ≤ n := least_bound K1.c6 (d:=d6) (by decide +kernel) hp
private def d7 : Array Nat := #[11,10,9,8,7,6,5,4,3,2,1,0]
private theorem low7 {n b} (hp : Play 1 n 7 b) : 11 ≤ n := least_bound K1.c7 (d:=d7) (by decide +kernel) hp
private def w1 : Trace := [([0],[1])]
private theorem att1 : Feasible 1 1 1 := witness w1 (by decide +kernel)
private def w3 : Trace := [([1,1,0],[0,0,1]),([0,0,1],[1,2,1]),([0,0,0],[0,0,1])]
private theorem att3 : Feasible 1 3 3 := witness w3 (by decide +kernel)
private def w5 : Trace := [([1,1,1,1,1,1,0],[0,0,0,0,0,0,1]),([0,0,2,0,2,0,1],[1,2,1,2,1,2,1]),([0,0,2,0,2,0,0],[0,0,0,0,0,0,1]),([0,0,0,1,0,1,1],[0,0,2,1,3,2,1]),([0,0,0,1,0,1,0],[0,0,0,0,0,0,1])]
private theorem att5 : Feasible 1 7 5 := witness w5 (by decide +kernel)
private def w7 : Trace := [([1,1,1,1,1,1,1,1,1,1,0],[0,0,0,0,0,0,0,0,0,0,1]),([0,0,2,0,2,0,2,0,2,0,1],[1,2,1,2,1,2,1,2,1,2,1]),([0,0,2,0,2,0,2,0,2,0,0],[0,0,0,0,0,0,0,0,0,0,1]),([0,0,2,0,2,0,0,1,0,1,1],[0,0,0,0,0,0,2,1,3,2,1]),([0,0,2,0,2,0,0,1,0,1,0],[0,0,0,0,0,0,0,0,0,0,1]),([0,0,0,1,0,1,1,0,1,0,1],[0,0,2,1,3,2,1,2,1,2,1]),([0,0,0,1,0,1,1,0,1,0,0],[0,0,0,0,0,0,0,0,0,0,1])]
private theorem att7 : Feasible 1 11 7 := witness w7 (by decide +kernel)
private theorem cls1 (n : Nat) : Feasible 1 n 1 ↔ 1 ≤ n :=
  exactThreshold (fun _ _ h => low1 h) (by obtain ⟨b,h⟩ := att1; exact prefix_play h 1 (by decide)) n
private theorem cls2 (n : Nat) : Feasible 1 n 2 ↔ 3 ≤ n :=
  exactThreshold (fun _ _ h => low2 h) (by obtain ⟨b,h⟩ := att3; exact prefix_play h 2 (by decide)) n
private theorem cls3 (n : Nat) : Feasible 1 n 3 ↔ 3 ≤ n :=
  exactThreshold (fun _ _ h => low3 h) (by obtain ⟨b,h⟩ := att3; exact prefix_play h 3 (by decide)) n
private theorem cls4 (n : Nat) : Feasible 1 n 4 ↔ 7 ≤ n :=
  exactThreshold (fun _ _ h => low4 h) (by obtain ⟨b,h⟩ := att5; exact prefix_play h 4 (by decide)) n
private theorem cls5 (n : Nat) : Feasible 1 n 5 ↔ 7 ≤ n :=
  exactThreshold (fun _ _ h => low5 h) (by obtain ⟨b,h⟩ := att5; exact prefix_play h 5 (by decide)) n
private theorem cls6 (n : Nat) : Feasible 1 n 6 ↔ 11 ≤ n :=
  exactThreshold (fun _ _ h => low6 h) (by obtain ⟨b,h⟩ := att7; exact prefix_play h 6 (by decide)) n
private theorem cls7 (n : Nat) : Feasible 1 n 7 ↔ 11 ≤ n :=
  exactThreshold (fun _ _ h => low7 h) (by obtain ⟨b,h⟩ := att7; exact prefix_play h 7 (by decide)) n
def threshold : Nat → Option Nat
  | 0 => some 0
  | 1 => some 1
  | 2 => some 3
  | 3 => some 3
  | 4 => some 7
  | 5 => some 7
  | 6 => some 11
  | 7 => some 11
  | _ => none
theorem classification (n : Nat) : ∀ r, Feasible 1 n r ↔ enough n (threshold r)
  | 0 => ⟨fun _ => Nat.zero_le n,fun _ => ⟨_, Play.start⟩⟩
  | 1 => cls1 n
  | 2 => cls2 n
  | 3 => cls3 n
  | 4 => cls4 n
  | 5 => cls5 n
  | 6 => cls6 n
  | 7 => cls7 n
  | z+8 => by
    change Feasible 1 n (z+8) ↔ False
    constructor
    · rintro ⟨b,hb⟩; have h := K1.bound hb; omega
    · intro h; contradiction
#print axioms classification
end Profile1
