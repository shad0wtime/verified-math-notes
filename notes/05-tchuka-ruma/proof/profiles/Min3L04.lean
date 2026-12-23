import Seed3L04
import Metric
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace Sowing.Packed.Seed3
private def z4data (i : Nat) : Nat := (if i < 5 then (if i < 2 then (if i < 1 then 0x5a8c67252d8b6a83a9c8 else 0xa220c431906321459dca) else (if i < 3 then 0x9396d4b5aa4a552295b5 else (if i < 4 then 0xa4cef59d6b7ad6f7cd4b else 0x8b54ca218c4a1098908c))) else (if i < 8 then (if i < 6 then 0x52c635cdd05394e9392a else (if i < 7 then 0x7a5b14b7315492b99d68 else 0xa4198826289194950a4d)) else (if i < 9 then 0x5cd7779e254a1218b1cc else (if i < 10 then 0x7a98a92ace340880416d else 0x5b1696b58a239cb2bc67))))
private def z4 (i : Nat) : Nat := readField 5 31 z4data i
private def metric4 : Metric := ⟨176,z4⟩
private theorem d4r0t88 : DistRegion a4 metric4 0 88 := distRegion (by decide +kernel)
private theorem d4r88t176 : DistRegion a4 metric4 88 176 := distRegion (by decide +kernel)
private theorem d4r0t176 : DistRegion a4 metric4 0 176 := joinDist d4r0t88 d4r88t176
theorem low4 {n b} (h : Play 3 n 4 b) : 8≤n := metricLeast c4 d4r0t176 h
end Sowing.Packed.Seed3
