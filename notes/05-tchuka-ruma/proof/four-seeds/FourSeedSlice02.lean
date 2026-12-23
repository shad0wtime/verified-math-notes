import FourSeedData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sowing.Packed.Fourth
private theorem fv520t552 : FrontRegion A26 31 marked 520 552 := checkFront (by decide +kernel)
private theorem fv552t585 : FrontRegion A26 31 marked 552 585 := checkFront (by decide +kernel)
private theorem fv520t585 : FrontRegion A26 31 marked 520 585 := joinFront fv520t552 fv552t585
private theorem fv585t617 : FrontRegion A26 31 marked 585 617 := checkFront (by decide +kernel)
private theorem fv617t650 : FrontRegion A26 31 marked 617 650 := checkFront (by decide +kernel)
private theorem fv585t650 : FrontRegion A26 31 marked 585 650 := joinFront fv585t617 fv617t650
private theorem fv520t650 : FrontRegion A26 31 marked 520 650 := joinFront fv520t585 fv585t650
private theorem fv650t682 : FrontRegion A26 31 marked 650 682 := checkFront (by decide +kernel)
private theorem fv682t715 : FrontRegion A26 31 marked 682 715 := checkFront (by decide +kernel)
private theorem fv650t715 : FrontRegion A26 31 marked 650 715 := joinFront fv650t682 fv682t715
private theorem fv715t747 : FrontRegion A26 31 marked 715 747 := checkFront (by decide +kernel)
private theorem fv747t780 : FrontRegion A26 31 marked 747 780 := checkFront (by decide +kernel)
private theorem fv715t780 : FrontRegion A26 31 marked 715 780 := joinFront fv715t747 fv747t780
private theorem fv650t780 : FrontRegion A26 31 marked 650 780 := joinFront fv650t715 fv715t780
private theorem fv520t780 : FrontRegion A26 31 marked 520 780 := joinFront fv520t650 fv650t780
theorem good2 : FrontRegion A26 31 marked 520 780 := fv520t780
end Sowing.Packed.Fourth
