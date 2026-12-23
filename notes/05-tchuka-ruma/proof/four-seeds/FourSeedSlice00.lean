import FourSeedData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sowing.Packed.Fourth
private theorem fv0t32 : FrontRegion A26 31 marked 0 32 := checkFront (by decide +kernel)
private theorem fv32t65 : FrontRegion A26 31 marked 32 65 := checkFront (by decide +kernel)
private theorem fv0t65 : FrontRegion A26 31 marked 0 65 := joinFront fv0t32 fv32t65
private theorem fv65t97 : FrontRegion A26 31 marked 65 97 := checkFront (by decide +kernel)
private theorem fv97t130 : FrontRegion A26 31 marked 97 130 := checkFront (by decide +kernel)
private theorem fv65t130 : FrontRegion A26 31 marked 65 130 := joinFront fv65t97 fv97t130
private theorem fv0t130 : FrontRegion A26 31 marked 0 130 := joinFront fv0t65 fv65t130
private theorem fv130t162 : FrontRegion A26 31 marked 130 162 := checkFront (by decide +kernel)
private theorem fv162t195 : FrontRegion A26 31 marked 162 195 := checkFront (by decide +kernel)
private theorem fv130t195 : FrontRegion A26 31 marked 130 195 := joinFront fv130t162 fv162t195
private theorem fv195t227 : FrontRegion A26 31 marked 195 227 := checkFront (by decide +kernel)
private theorem fv227t260 : FrontRegion A26 31 marked 227 260 := checkFront (by decide +kernel)
private theorem fv195t260 : FrontRegion A26 31 marked 195 260 := joinFront fv195t227 fv227t260
private theorem fv130t260 : FrontRegion A26 31 marked 130 260 := joinFront fv130t195 fv195t260
private theorem fv0t260 : FrontRegion A26 31 marked 0 260 := joinFront fv0t130 fv130t260
theorem good0 : FrontRegion A26 31 marked 0 260 := fv0t260
end Sowing.Packed.Fourth
