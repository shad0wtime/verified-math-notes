import Seed3L01
import Metric
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace Sowing.Packed.Seed3
private def z1data (i : Nat) : Nat := 0x31b
private def z1 (i : Nat) : Nat := readField 2 3 z1data i
private def metric1 : Metric := ⟨5,z1⟩
private theorem d1r0t5 : DistRegion a1 metric1 0 5 := distRegion (by decide +kernel)
theorem low1 {n b} (h : Play 3 n 1 b) : 3≤n := metricLeast c1 d1r0t5 h
end Sowing.Packed.Seed3
