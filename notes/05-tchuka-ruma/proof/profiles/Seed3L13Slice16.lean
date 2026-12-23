import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x3072to3077 : Region a12 a13 t13 3072 3077 := mkRegion (by decide +kernel)
theorem r13slice16 : Region a12 a13 t13 3072 3077 := m13x3072to3077
end Sowing.Packed.Seed3
