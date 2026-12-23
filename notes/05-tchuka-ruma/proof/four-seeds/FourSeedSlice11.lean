import FourSeedData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sowing.Packed.Fourth
private theorem fv2860t2889 : FrontRegion A26 31 marked 2860 2889 := checkFront (by decide +kernel)
private theorem fv2889t2918 : FrontRegion A26 31 marked 2889 2918 := checkFront (by decide +kernel)
private theorem fv2860t2918 : FrontRegion A26 31 marked 2860 2918 := joinFront fv2860t2889 fv2889t2918
private theorem fv2918t2947 : FrontRegion A26 31 marked 2918 2947 := checkFront (by decide +kernel)
private theorem fv2947t2977 : FrontRegion A26 31 marked 2947 2977 := checkFront (by decide +kernel)
private theorem fv2918t2977 : FrontRegion A26 31 marked 2918 2977 := joinFront fv2918t2947 fv2947t2977
private theorem fv2860t2977 : FrontRegion A26 31 marked 2860 2977 := joinFront fv2860t2918 fv2918t2977
private theorem fv2977t3006 : FrontRegion A26 31 marked 2977 3006 := checkFront (by decide +kernel)
private theorem fv3006t3035 : FrontRegion A26 31 marked 3006 3035 := checkFront (by decide +kernel)
private theorem fv2977t3035 : FrontRegion A26 31 marked 2977 3035 := joinFront fv2977t3006 fv3006t3035
private theorem fv3035t3064 : FrontRegion A26 31 marked 3035 3064 := checkFront (by decide +kernel)
private theorem fv3064t3094 : FrontRegion A26 31 marked 3064 3094 := checkFront (by decide +kernel)
private theorem fv3035t3094 : FrontRegion A26 31 marked 3035 3094 := joinFront fv3035t3064 fv3064t3094
private theorem fv2977t3094 : FrontRegion A26 31 marked 2977 3094 := joinFront fv2977t3035 fv3035t3094
private theorem fv2860t3094 : FrontRegion A26 31 marked 2860 3094 := joinFront fv2860t2977 fv2977t3094
theorem good11 : FrontRegion A26 31 marked 2860 3094 := fv2860t3094
end Sowing.Packed.Fourth
