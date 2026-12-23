import FourSeedData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sowing.Packed.Fourth
private theorem fv1560t1592 : FrontRegion A26 31 marked 1560 1592 := checkFront (by decide +kernel)
private theorem fv1592t1625 : FrontRegion A26 31 marked 1592 1625 := checkFront (by decide +kernel)
private theorem fv1560t1625 : FrontRegion A26 31 marked 1560 1625 := joinFront fv1560t1592 fv1592t1625
private theorem fv1625t1657 : FrontRegion A26 31 marked 1625 1657 := checkFront (by decide +kernel)
private theorem fv1657t1690 : FrontRegion A26 31 marked 1657 1690 := checkFront (by decide +kernel)
private theorem fv1625t1690 : FrontRegion A26 31 marked 1625 1690 := joinFront fv1625t1657 fv1657t1690
private theorem fv1560t1690 : FrontRegion A26 31 marked 1560 1690 := joinFront fv1560t1625 fv1625t1690
private theorem fv1690t1722 : FrontRegion A26 31 marked 1690 1722 := checkFront (by decide +kernel)
private theorem fv1722t1755 : FrontRegion A26 31 marked 1722 1755 := checkFront (by decide +kernel)
private theorem fv1690t1755 : FrontRegion A26 31 marked 1690 1755 := joinFront fv1690t1722 fv1722t1755
private theorem fv1755t1787 : FrontRegion A26 31 marked 1755 1787 := checkFront (by decide +kernel)
private theorem fv1787t1820 : FrontRegion A26 31 marked 1787 1820 := checkFront (by decide +kernel)
private theorem fv1755t1820 : FrontRegion A26 31 marked 1755 1820 := joinFront fv1755t1787 fv1787t1820
private theorem fv1690t1820 : FrontRegion A26 31 marked 1690 1820 := joinFront fv1690t1755 fv1755t1820
private theorem fv1560t1820 : FrontRegion A26 31 marked 1560 1820 := joinFront fv1560t1690 fv1690t1820
theorem good6 : FrontRegion A26 31 marked 1560 1820 := fv1560t1820
end Sowing.Packed.Fourth
