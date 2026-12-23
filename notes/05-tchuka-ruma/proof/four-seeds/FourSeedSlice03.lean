import FourSeedData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sowing.Packed.Fourth
private theorem fv780t812 : FrontRegion A26 31 marked 780 812 := checkFront (by decide +kernel)
private theorem fv812t845 : FrontRegion A26 31 marked 812 845 := checkFront (by decide +kernel)
private theorem fv780t845 : FrontRegion A26 31 marked 780 845 := joinFront fv780t812 fv812t845
private theorem fv845t877 : FrontRegion A26 31 marked 845 877 := checkFront (by decide +kernel)
private theorem fv877t910 : FrontRegion A26 31 marked 877 910 := checkFront (by decide +kernel)
private theorem fv845t910 : FrontRegion A26 31 marked 845 910 := joinFront fv845t877 fv877t910
private theorem fv780t910 : FrontRegion A26 31 marked 780 910 := joinFront fv780t845 fv845t910
private theorem fv910t942 : FrontRegion A26 31 marked 910 942 := checkFront (by decide +kernel)
private theorem fv942t975 : FrontRegion A26 31 marked 942 975 := checkFront (by decide +kernel)
private theorem fv910t975 : FrontRegion A26 31 marked 910 975 := joinFront fv910t942 fv942t975
private theorem fv975t1007 : FrontRegion A26 31 marked 975 1007 := checkFront (by decide +kernel)
private theorem fv1007t1040 : FrontRegion A26 31 marked 1007 1040 := checkFront (by decide +kernel)
private theorem fv975t1040 : FrontRegion A26 31 marked 975 1040 := joinFront fv975t1007 fv1007t1040
private theorem fv910t1040 : FrontRegion A26 31 marked 910 1040 := joinFront fv910t975 fv975t1040
private theorem fv780t1040 : FrontRegion A26 31 marked 780 1040 := joinFront fv780t910 fv910t1040
theorem good3 : FrontRegion A26 31 marked 780 1040 := fv780t1040
end Sowing.Packed.Fourth
