import FourSeedData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sowing.Packed.Fourth
private theorem fv2600t2632 : FrontRegion A26 31 marked 2600 2632 := checkFront (by decide +kernel)
private theorem fv2632t2665 : FrontRegion A26 31 marked 2632 2665 := checkFront (by decide +kernel)
private theorem fv2600t2665 : FrontRegion A26 31 marked 2600 2665 := joinFront fv2600t2632 fv2632t2665
private theorem fv2665t2697 : FrontRegion A26 31 marked 2665 2697 := checkFront (by decide +kernel)
private theorem fv2697t2730 : FrontRegion A26 31 marked 2697 2730 := checkFront (by decide +kernel)
private theorem fv2665t2730 : FrontRegion A26 31 marked 2665 2730 := joinFront fv2665t2697 fv2697t2730
private theorem fv2600t2730 : FrontRegion A26 31 marked 2600 2730 := joinFront fv2600t2665 fv2665t2730
private theorem fv2730t2762 : FrontRegion A26 31 marked 2730 2762 := checkFront (by decide +kernel)
private theorem fv2762t2795 : FrontRegion A26 31 marked 2762 2795 := checkFront (by decide +kernel)
private theorem fv2730t2795 : FrontRegion A26 31 marked 2730 2795 := joinFront fv2730t2762 fv2762t2795
private theorem fv2795t2827 : FrontRegion A26 31 marked 2795 2827 := checkFront (by decide +kernel)
private theorem fv2827t2860 : FrontRegion A26 31 marked 2827 2860 := checkFront (by decide +kernel)
private theorem fv2795t2860 : FrontRegion A26 31 marked 2795 2860 := joinFront fv2795t2827 fv2827t2860
private theorem fv2730t2860 : FrontRegion A26 31 marked 2730 2860 := joinFront fv2730t2795 fv2795t2860
private theorem fv2600t2860 : FrontRegion A26 31 marked 2600 2860 := joinFront fv2600t2730 fv2730t2860
theorem good10 : FrontRegion A26 31 marked 2600 2860 := fv2600t2860
end Sowing.Packed.Fourth
