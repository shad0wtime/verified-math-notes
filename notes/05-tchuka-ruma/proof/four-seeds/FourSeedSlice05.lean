import FourSeedData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sowing.Packed.Fourth
private theorem fv1300t1332 : FrontRegion A26 31 marked 1300 1332 := checkFront (by decide +kernel)
private theorem fv1332t1365 : FrontRegion A26 31 marked 1332 1365 := checkFront (by decide +kernel)
private theorem fv1300t1365 : FrontRegion A26 31 marked 1300 1365 := joinFront fv1300t1332 fv1332t1365
private theorem fv1365t1397 : FrontRegion A26 31 marked 1365 1397 := checkFront (by decide +kernel)
private theorem fv1397t1430 : FrontRegion A26 31 marked 1397 1430 := checkFront (by decide +kernel)
private theorem fv1365t1430 : FrontRegion A26 31 marked 1365 1430 := joinFront fv1365t1397 fv1397t1430
private theorem fv1300t1430 : FrontRegion A26 31 marked 1300 1430 := joinFront fv1300t1365 fv1365t1430
private theorem fv1430t1462 : FrontRegion A26 31 marked 1430 1462 := checkFront (by decide +kernel)
private theorem fv1462t1495 : FrontRegion A26 31 marked 1462 1495 := checkFront (by decide +kernel)
private theorem fv1430t1495 : FrontRegion A26 31 marked 1430 1495 := joinFront fv1430t1462 fv1462t1495
private theorem fv1495t1527 : FrontRegion A26 31 marked 1495 1527 := checkFront (by decide +kernel)
private theorem fv1527t1560 : FrontRegion A26 31 marked 1527 1560 := checkFront (by decide +kernel)
private theorem fv1495t1560 : FrontRegion A26 31 marked 1495 1560 := joinFront fv1495t1527 fv1527t1560
private theorem fv1430t1560 : FrontRegion A26 31 marked 1430 1560 := joinFront fv1430t1495 fv1495t1560
private theorem fv1300t1560 : FrontRegion A26 31 marked 1300 1560 := joinFront fv1300t1430 fv1430t1560
theorem good5 : FrontRegion A26 31 marked 1300 1560 := fv1300t1560
end Sowing.Packed.Fourth
