import Seed3L03
import Metric
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace Sowing.Packed.Seed3
private def z3data (i : Nat) : Nat := (if i < 2 then (if i < 1 then 0x6318a33969325ad39d48 else 0x5ad69548ad629092d110) else (if i < 3 then 0x749484c48c5a4e824cef else (if i < 4 then 0xb20993c4d8a5435a203 else 0xd73d8a741a05be2e)))
private def z3 (i : Nat) : Nat := readField 5 31 z3data i
private def metric3 : Metric := ⟨77,z3⟩
private theorem d3r0t77 : DistRegion a3 metric3 0 77 := distRegion (by decide +kernel)
theorem low3 {n b} (h : Play 3 n 3 b) : 8≤n := metricLeast c3 d3r0t77 h
end Sowing.Packed.Seed3
