import Seed3L02
import Metric
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace Sowing.Packed.Seed3
private def z2data (i : Nat) : Nat := (if i < 1 then 0x59d6451588614cd49947 else 0x73c100c44390d24)
private def z2 (i : Nat) : Nat := readField 5 31 z2data i
private def metric2 : Metric := ⟨28,z2⟩
private theorem d2r0t28 : DistRegion a2 metric2 0 28 := distRegion (by decide +kernel)
theorem low2 {n b} (h : Play 3 n 2 b) : 7≤n := metricLeast c2 d2r0t28 h
end Sowing.Packed.Seed3
