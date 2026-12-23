import FourSeedData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sowing.Packed.Fourth
private theorem fv2340t2372 : FrontRegion A26 31 marked 2340 2372 := checkFront (by decide +kernel)
private theorem fv2372t2405 : FrontRegion A26 31 marked 2372 2405 := checkFront (by decide +kernel)
private theorem fv2340t2405 : FrontRegion A26 31 marked 2340 2405 := joinFront fv2340t2372 fv2372t2405
private theorem fv2405t2437 : FrontRegion A26 31 marked 2405 2437 := checkFront (by decide +kernel)
private theorem fv2437t2470 : FrontRegion A26 31 marked 2437 2470 := checkFront (by decide +kernel)
private theorem fv2405t2470 : FrontRegion A26 31 marked 2405 2470 := joinFront fv2405t2437 fv2437t2470
private theorem fv2340t2470 : FrontRegion A26 31 marked 2340 2470 := joinFront fv2340t2405 fv2405t2470
private theorem fv2470t2502 : FrontRegion A26 31 marked 2470 2502 := checkFront (by decide +kernel)
private theorem fv2502t2535 : FrontRegion A26 31 marked 2502 2535 := checkFront (by decide +kernel)
private theorem fv2470t2535 : FrontRegion A26 31 marked 2470 2535 := joinFront fv2470t2502 fv2502t2535
private theorem fv2535t2567 : FrontRegion A26 31 marked 2535 2567 := checkFront (by decide +kernel)
private theorem fv2567t2600 : FrontRegion A26 31 marked 2567 2600 := checkFront (by decide +kernel)
private theorem fv2535t2600 : FrontRegion A26 31 marked 2535 2600 := joinFront fv2535t2567 fv2567t2600
private theorem fv2470t2600 : FrontRegion A26 31 marked 2470 2600 := joinFront fv2470t2535 fv2535t2600
private theorem fv2340t2600 : FrontRegion A26 31 marked 2340 2600 := joinFront fv2340t2470 fv2470t2600
theorem good9 : FrontRegion A26 31 marked 2340 2600 := fv2340t2600
end Sowing.Packed.Fourth
