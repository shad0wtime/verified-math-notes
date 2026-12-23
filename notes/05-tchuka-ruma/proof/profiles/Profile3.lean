import Seed3L14
import Padding
import Min3L01
import Min3L02
import Min3L03
import Min3L04
import Min3L05
import Min3L06
import Min3L07
import Min3L08
import Min3L09
import Min3L10
import Min3L11
import Min3L12
import Min3L13
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Sowing
open Sowing.Packed.Seed3
namespace Profile3
private def w1 : Trace := [([0,4,4],[3,2,1])]
private theorem att1 : Feasible 3 3 1 := witness w1 (by decide +kernel)
private def w2 : Trace := [([3,3,3,3,0,4,4],[0,0,0,0,3,2,1]),([0,4,4,0,1,5,5],[3,2,1,4,3,2,1])]
private theorem att2 : Feasible 3 7 2 := witness w2 (by decide +kernel)
private def w5 : Trace := [([3,3,3,3,3,0,4,4],[0,0,0,0,0,3,2,1]),([3,0,4,4,0,1,5,5],[0,3,2,1,4,3,2,1]),([0,1,5,0,1,2,6,6],[3,2,1,5,4,3,2,1]),([0,0,0,1,2,3,7,7],[0,1,6,5,4,3,2,1]),([0,0,0,1,2,0,8,8],[0,0,0,0,0,3,2,1])]
private theorem att5 : Feasible 3 8 5 := witness w5 (by decide +kernel)
private def w8 : Trace := [([3,3,3,3,3,3,3,3,3,0,4,4],[0,0,0,0,0,0,0,0,0,3,2,1]),([3,0,4,4,0,4,4,4,0,1,5,5],[0,3,2,1,4,3,2,1,4,3,2,1]),([3,0,4,0,1,5,5,0,1,2,6,6],[0,0,0,4,3,2,1,5,4,3,2,1]),([3,0,0,1,2,6,0,1,2,3,7,7],[0,0,4,3,2,1,6,5,4,3,2,1]),([3,0,0,1,2,6,0,1,2,0,8,8],[0,0,0,0,0,0,0,0,0,3,2,1]),([0,1,1,0,3,0,1,2,3,1,9,9],[3,2,1,2,1,7,6,5,4,3,2,1]),([0,0,0,1,0,1,2,3,0,2,10,10],[0,1,2,1,4,3,2,1,4,3,2,1]),([0,0,0,1,0,0,0,4,1,0,11,11],[0,0,0,0,0,1,3,2,1,3,2,1])]
private theorem att8 : Feasible 3 12 8 := witness w8 (by decide +kernel)
private def w10 : Trace := [([3,3,3,3,3,3,3,3,3,3,3,3,0,4,4],[0,0,0,0,0,0,0,0,0,0,0,0,3,2,1]),([3,3,3,3,0,4,4,0,4,4,4,0,1,5,5],[0,0,0,0,3,2,1,4,3,2,1,4,3,2,1]),([3,3,3,3,0,4,0,1,5,5,0,1,2,6,6],[0,0,0,0,0,0,4,3,2,1,5,4,3,2,1]),([3,3,3,3,0,4,0,1,5,5,0,0,0,7,7],[0,0,0,0,0,0,0,0,0,0,0,1,3,2,1]),([0,4,4,0,1,5,1,0,6,0,1,1,1,8,8],[3,2,1,4,3,2,1,2,1,6,5,4,3,2,1]),([0,4,0,1,2,6,0,1,0,1,2,2,2,9,9],[0,0,4,3,2,1,2,1,7,6,5,4,3,2,1]),([0,0,1,2,3,0,1,2,1,2,3,3,0,10,10],[0,4,3,2,1,7,6,5,4,3,2,1,3,2,1]),([0,0,1,2,3,0,1,2,1,0,4,0,1,11,11],[0,0,0,0,0,0,0,0,0,2,1,4,3,2,1]),([0,0,0,0,4,1,0,3,0,1,0,1,2,12,12],[0,0,1,3,2,1,2,1,2,1,5,4,3,2,1]),([0,0,0,0,4,1,0,3,0,1,0,0,0,13,13],[0,0,0,0,0,0,0,0,0,0,0,1,3,2,1])]
private theorem att10 : Feasible 3 15 10 := witness w10 (by decide +kernel)
private def w12 : Trace := [([3,3,3,3,3,3,3,3,3,3,3,3,3,0,4,4],[0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,1]),([3,0,4,4,0,4,4,4,0,4,4,4,0,1,5,5],[0,3,2,1,4,3,2,1,4,3,2,1,4,3,2,1]),([3,0,0,5,1,5,0,5,1,5,5,0,1,2,6,6],[0,0,4,3,2,1,5,4,3,2,1,5,4,3,2,1]),([3,0,0,5,1,0,1,6,2,6,0,1,2,3,7,7],[0,0,0,0,0,5,4,3,2,1,6,5,4,3,2,1]),([3,0,0,5,1,0,1,6,2,6,0,1,2,0,8,8],[0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,1]),([0,1,1,0,2,1,2,7,3,0,1,2,3,1,9,9],[3,2,1,6,5,4,3,2,1,7,6,5,4,3,2,1]),([0,1,1,0,2,1,0,8,0,1,2,3,0,2,10,10],[0,0,0,0,0,0,2,1,4,3,2,1,4,3,2,1]),([0,1,1,0,2,1,0,8,0,0,0,4,1,0,11,11],[0,0,0,0,0,0,0,0,0,1,3,2,1,3,2,1]),([0,0,0,1,0,2,1,0,1,1,1,5,2,1,12,12],[0,1,2,1,3,2,1,9,8,7,6,5,4,3,2,1]),([0,0,0,1,0,2,1,0,1,1,1,0,3,2,13,13],[0,0,0,0,0,0,0,0,0,0,0,5,4,3,2,1]),([0,0,0,1,0,2,1,0,1,0,0,1,0,3,14,14],[0,0,0,0,0,0,0,0,0,1,2,1,4,3,2,1]),([0,0,0,1,0,2,1,0,1,0,0,1,0,0,15,15],[0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,1])]
private theorem att12 : Feasible 3 16 12 := witness w12 (by decide +kernel)
private def w13 : Trace := [([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,4,4],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,1]),([3,0,4,4,0,4,4,4,0,4,4,4,0,4,4,4,0,4,4,4,0,1,5,5],[0,3,2,1,4,3,2,1,4,3,2,1,4,3,2,1,4,3,2,1,4,3,2,1]),([3,0,4,4,0,0,5,5,1,0,5,5,1,5,0,5,1,5,5,0,1,2,6,6],[0,0,0,0,0,4,3,2,1,5,4,3,2,1,5,4,3,2,1,5,4,3,2,1]),([0,1,5,0,1,1,6,6,0,1,0,6,2,6,1,6,0,6,0,1,2,3,7,7],[3,2,1,5,4,3,2,1,2,1,6,5,4,3,2,1,2,1,6,5,4,3,2,1]),([0,1,5,0,1,1,6,6,0,1,0,6,2,6,1,6,0,6,0,1,2,0,8,8],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,1]),([0,1,5,0,1,1,6,6,0,1,0,0,3,7,2,7,1,0,1,2,3,1,9,9],[0,0,0,0,0,0,0,0,0,0,0,6,5,4,3,2,1,7,6,5,4,3,2,1]),([0,1,5,0,1,1,0,7,1,2,1,1,0,8,3,8,0,1,0,3,0,2,10,10],[0,0,0,0,0,0,6,5,4,3,2,1,4,3,2,1,2,1,2,1,4,3,2,1]),([0,1,0,1,2,2,1,0,2,3,2,2,1,9,4,0,1,2,1,4,1,3,11,11],[0,0,5,4,3,2,1,8,7,6,5,4,3,2,1,9,8,7,6,5,4,3,2,1]),([0,1,0,1,2,2,1,0,2,3,2,2,1,9,4,0,1,2,1,4,1,0,12,12],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,1]),([0,1,0,1,0,3,0,1,0,4,3,0,2,10,0,1,2,3,2,0,2,1,13,13],[0,0,0,0,2,1,2,1,3,2,1,3,2,1,5,4,3,2,1,5,4,3,2,1]),([0,1,0,1,0,3,0,1,0,0,4,1,3,0,1,2,3,4,3,1,3,2,14,14],[0,0,0,0,0,0,0,0,0,4,3,2,1,11,10,9,8,7,6,5,4,3,2,1]),([0,1,0,1,0,3,0,1,0,0,0,2,4,1,0,3,0,5,4,2,0,3,15,15],[0,0,0,0,0,0,0,0,0,0,4,3,2,1,2,1,4,3,2,1,4,3,2,1]),([0,1,0,1,0,3,0,1,0,0,0,2,4,1,0,3,0,5,4,2,0,0,16,16],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,1])]
private theorem att13 : Feasible 3 24 13 := witness w13 (by decide +kernel)
private theorem cls1 (n : Nat) : Feasible 3 n 1 ↔ 3≤n :=
  exactThreshold (fun _ _ h => low1 h) (by obtain ⟨b,h⟩ := att1; exact prefix_play h 1 (by decide)) n
private theorem cls2 (n : Nat) : Feasible 3 n 2 ↔ 7≤n :=
  exactThreshold (fun _ _ h => low2 h) (by obtain ⟨b,h⟩ := att2; exact prefix_play h 2 (by decide)) n
private theorem cls3 (n : Nat) : Feasible 3 n 3 ↔ 8≤n :=
  exactThreshold (fun _ _ h => low3 h) (by obtain ⟨b,h⟩ := att5; exact prefix_play h 3 (by decide)) n
private theorem cls4 (n : Nat) : Feasible 3 n 4 ↔ 8≤n :=
  exactThreshold (fun _ _ h => low4 h) (by obtain ⟨b,h⟩ := att5; exact prefix_play h 4 (by decide)) n
private theorem cls5 (n : Nat) : Feasible 3 n 5 ↔ 8≤n :=
  exactThreshold (fun _ _ h => low5 h) (by obtain ⟨b,h⟩ := att5; exact prefix_play h 5 (by decide)) n
private theorem cls6 (n : Nat) : Feasible 3 n 6 ↔ 12≤n :=
  exactThreshold (fun _ _ h => low6 h) (by obtain ⟨b,h⟩ := att8; exact prefix_play h 6 (by decide)) n
private theorem cls7 (n : Nat) : Feasible 3 n 7 ↔ 12≤n :=
  exactThreshold (fun _ _ h => low7 h) (by obtain ⟨b,h⟩ := att8; exact prefix_play h 7 (by decide)) n
private theorem cls8 (n : Nat) : Feasible 3 n 8 ↔ 12≤n :=
  exactThreshold (fun _ _ h => low8 h) (by obtain ⟨b,h⟩ := att8; exact prefix_play h 8 (by decide)) n
private theorem cls9 (n : Nat) : Feasible 3 n 9 ↔ 15≤n :=
  exactThreshold (fun _ _ h => low9 h) (by obtain ⟨b,h⟩ := att10; exact prefix_play h 9 (by decide)) n
private theorem cls10 (n : Nat) : Feasible 3 n 10 ↔ 15≤n :=
  exactThreshold (fun _ _ h => low10 h) (by obtain ⟨b,h⟩ := att10; exact prefix_play h 10 (by decide)) n
private theorem cls11 (n : Nat) : Feasible 3 n 11 ↔ 16≤n :=
  exactThreshold (fun _ _ h => low11 h) (by obtain ⟨b,h⟩ := att12; exact prefix_play h 11 (by decide)) n
private theorem cls12 (n : Nat) : Feasible 3 n 12 ↔ 16≤n :=
  exactThreshold (fun _ _ h => low12 h) (by obtain ⟨b,h⟩ := att12; exact prefix_play h 12 (by decide)) n
private theorem cls13 (n : Nat) : Feasible 3 n 13 ↔ 24≤n :=
  exactThreshold (fun _ _ h => low13 h) (by obtain ⟨b,h⟩ := att13; exact prefix_play h 13 (by decide)) n
def threshold : Nat → Option Nat
  | 0 => some 0
  | 1 => some 3
  | 2 => some 7
  | 3 => some 8
  | 4 => some 8
  | 5 => some 8
  | 6 => some 12
  | 7 => some 12
  | 8 => some 12
  | 9 => some 15
  | 10 => some 15
  | 11 => some 16
  | 12 => some 16
  | 13 => some 24
  | _ => none
theorem classification (n : Nat) : ∀ r, Feasible 3 n r ↔ enough n (threshold r)
  | 0 => ⟨fun _ => Nat.zero_le n,fun _ => ⟨_,Play.start⟩⟩
  | 1 => cls1 n
  | 2 => cls2 n
  | 3 => cls3 n
  | 4 => cls4 n
  | 5 => cls5 n
  | 6 => cls6 n
  | 7 => cls7 n
  | 8 => cls8 n
  | 9 => cls9 n
  | 10 => cls10 n
  | 11 => cls11 n
  | 12 => cls12 n
  | 13 => cls13 n
  | z+14 => by
    change Feasible 3 n (z+14) ↔ False
    constructor
    · rintro ⟨b,hb⟩; have h := Sowing.Packed.Seed3.bound hb; omega
    · intro h; contradiction
#print axioms classification
end Profile3
