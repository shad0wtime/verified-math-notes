import FourSeedData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sowing.Packed.Fourth
private theorem fv260t292 : FrontRegion A26 31 marked 260 292 := checkFront (by decide +kernel)
private theorem fv292t325 : FrontRegion A26 31 marked 292 325 := checkFront (by decide +kernel)
private theorem fv260t325 : FrontRegion A26 31 marked 260 325 := joinFront fv260t292 fv292t325
private theorem fv325t357 : FrontRegion A26 31 marked 325 357 := checkFront (by decide +kernel)
private theorem fv357t390 : FrontRegion A26 31 marked 357 390 := checkFront (by decide +kernel)
private theorem fv325t390 : FrontRegion A26 31 marked 325 390 := joinFront fv325t357 fv357t390
private theorem fv260t390 : FrontRegion A26 31 marked 260 390 := joinFront fv260t325 fv325t390
private theorem fv390t422 : FrontRegion A26 31 marked 390 422 := checkFront (by decide +kernel)
private theorem fv422t455 : FrontRegion A26 31 marked 422 455 := checkFront (by decide +kernel)
private theorem fv390t455 : FrontRegion A26 31 marked 390 455 := joinFront fv390t422 fv422t455
private theorem fv455t487 : FrontRegion A26 31 marked 455 487 := checkFront (by decide +kernel)
private theorem fv487t520 : FrontRegion A26 31 marked 487 520 := checkFront (by decide +kernel)
private theorem fv455t520 : FrontRegion A26 31 marked 455 520 := joinFront fv455t487 fv487t520
private theorem fv390t520 : FrontRegion A26 31 marked 390 520 := joinFront fv390t455 fv455t520
private theorem fv260t520 : FrontRegion A26 31 marked 260 520 := joinFront fv260t390 fv390t520
theorem good1 : FrontRegion A26 31 marked 260 520 := fv260t520
end Sowing.Packed.Fourth
