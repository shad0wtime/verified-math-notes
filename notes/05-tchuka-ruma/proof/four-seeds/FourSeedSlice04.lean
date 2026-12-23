import FourSeedData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sowing.Packed.Fourth
private theorem fv1040t1072 : FrontRegion A26 31 marked 1040 1072 := checkFront (by decide +kernel)
private theorem fv1072t1105 : FrontRegion A26 31 marked 1072 1105 := checkFront (by decide +kernel)
private theorem fv1040t1105 : FrontRegion A26 31 marked 1040 1105 := joinFront fv1040t1072 fv1072t1105
private theorem fv1105t1137 : FrontRegion A26 31 marked 1105 1137 := checkFront (by decide +kernel)
private theorem fv1137t1170 : FrontRegion A26 31 marked 1137 1170 := checkFront (by decide +kernel)
private theorem fv1105t1170 : FrontRegion A26 31 marked 1105 1170 := joinFront fv1105t1137 fv1137t1170
private theorem fv1040t1170 : FrontRegion A26 31 marked 1040 1170 := joinFront fv1040t1105 fv1105t1170
private theorem fv1170t1202 : FrontRegion A26 31 marked 1170 1202 := checkFront (by decide +kernel)
private theorem fv1202t1235 : FrontRegion A26 31 marked 1202 1235 := checkFront (by decide +kernel)
private theorem fv1170t1235 : FrontRegion A26 31 marked 1170 1235 := joinFront fv1170t1202 fv1202t1235
private theorem fv1235t1267 : FrontRegion A26 31 marked 1235 1267 := checkFront (by decide +kernel)
private theorem fv1267t1300 : FrontRegion A26 31 marked 1267 1300 := checkFront (by decide +kernel)
private theorem fv1235t1300 : FrontRegion A26 31 marked 1235 1300 := joinFront fv1235t1267 fv1267t1300
private theorem fv1170t1300 : FrontRegion A26 31 marked 1170 1300 := joinFront fv1170t1235 fv1235t1300
private theorem fv1040t1300 : FrontRegion A26 31 marked 1040 1300 := joinFront fv1040t1170 fv1170t1300
theorem good4 : FrontRegion A26 31 marked 1040 1300 := fv1040t1300
end Sowing.Packed.Fourth
