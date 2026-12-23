import FourSeedData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sowing.Packed.Fourth
private theorem fv1820t1852 : FrontRegion A26 31 marked 1820 1852 := checkFront (by decide +kernel)
private theorem fv1852t1885 : FrontRegion A26 31 marked 1852 1885 := checkFront (by decide +kernel)
private theorem fv1820t1885 : FrontRegion A26 31 marked 1820 1885 := joinFront fv1820t1852 fv1852t1885
private theorem fv1885t1917 : FrontRegion A26 31 marked 1885 1917 := checkFront (by decide +kernel)
private theorem fv1917t1950 : FrontRegion A26 31 marked 1917 1950 := checkFront (by decide +kernel)
private theorem fv1885t1950 : FrontRegion A26 31 marked 1885 1950 := joinFront fv1885t1917 fv1917t1950
private theorem fv1820t1950 : FrontRegion A26 31 marked 1820 1950 := joinFront fv1820t1885 fv1885t1950
private theorem fv1950t1982 : FrontRegion A26 31 marked 1950 1982 := checkFront (by decide +kernel)
private theorem fv1982t2015 : FrontRegion A26 31 marked 1982 2015 := checkFront (by decide +kernel)
private theorem fv1950t2015 : FrontRegion A26 31 marked 1950 2015 := joinFront fv1950t1982 fv1982t2015
private theorem fv2015t2047 : FrontRegion A26 31 marked 2015 2047 := checkFront (by decide +kernel)
private theorem fv2047t2080 : FrontRegion A26 31 marked 2047 2080 := checkFront (by decide +kernel)
private theorem fv2015t2080 : FrontRegion A26 31 marked 2015 2080 := joinFront fv2015t2047 fv2047t2080
private theorem fv1950t2080 : FrontRegion A26 31 marked 1950 2080 := joinFront fv1950t2015 fv2015t2080
private theorem fv1820t2080 : FrontRegion A26 31 marked 1820 2080 := joinFront fv1820t1950 fv1950t2080
theorem good7 : FrontRegion A26 31 marked 1820 2080 := fv1820t2080
end Sowing.Packed.Fourth
