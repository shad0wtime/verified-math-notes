import FourSeedData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sowing.Packed.Fourth
private theorem fv2080t2112 : FrontRegion A26 31 marked 2080 2112 := checkFront (by decide +kernel)
private theorem fv2112t2145 : FrontRegion A26 31 marked 2112 2145 := checkFront (by decide +kernel)
private theorem fv2080t2145 : FrontRegion A26 31 marked 2080 2145 := joinFront fv2080t2112 fv2112t2145
private theorem fv2145t2177 : FrontRegion A26 31 marked 2145 2177 := checkFront (by decide +kernel)
private theorem fv2177t2210 : FrontRegion A26 31 marked 2177 2210 := checkFront (by decide +kernel)
private theorem fv2145t2210 : FrontRegion A26 31 marked 2145 2210 := joinFront fv2145t2177 fv2177t2210
private theorem fv2080t2210 : FrontRegion A26 31 marked 2080 2210 := joinFront fv2080t2145 fv2145t2210
private theorem fv2210t2242 : FrontRegion A26 31 marked 2210 2242 := checkFront (by decide +kernel)
private theorem fv2242t2275 : FrontRegion A26 31 marked 2242 2275 := checkFront (by decide +kernel)
private theorem fv2210t2275 : FrontRegion A26 31 marked 2210 2275 := joinFront fv2210t2242 fv2242t2275
private theorem fv2275t2307 : FrontRegion A26 31 marked 2275 2307 := checkFront (by decide +kernel)
private theorem fv2307t2340 : FrontRegion A26 31 marked 2307 2340 := checkFront (by decide +kernel)
private theorem fv2275t2340 : FrontRegion A26 31 marked 2275 2340 := joinFront fv2275t2307 fv2307t2340
private theorem fv2210t2340 : FrontRegion A26 31 marked 2210 2340 := joinFront fv2210t2275 fv2275t2340
private theorem fv2080t2340 : FrontRegion A26 31 marked 2080 2340 := joinFront fv2080t2210 fv2210t2340
theorem good8 : FrontRegion A26 31 marked 2080 2340 := fv2080t2340
end Sowing.Packed.Fourth
