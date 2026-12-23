import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x0to12 : Region a12 a13 t13 0 12 := mkRegion (by decide +kernel)
private theorem m13x12to24 : Region a12 a13 t13 12 24 := mkRegion (by decide +kernel)
private theorem m13x0to24 : Region a12 a13 t13 0 24 := joinRegion m13x0to12 m13x12to24
private theorem m13x24to36 : Region a12 a13 t13 24 36 := mkRegion (by decide +kernel)
private theorem m13x36to48 : Region a12 a13 t13 36 48 := mkRegion (by decide +kernel)
private theorem m13x24to48 : Region a12 a13 t13 24 48 := joinRegion m13x24to36 m13x36to48
private theorem m13x0to48 : Region a12 a13 t13 0 48 := joinRegion m13x0to24 m13x24to48
private theorem m13x48to60 : Region a12 a13 t13 48 60 := mkRegion (by decide +kernel)
private theorem m13x60to72 : Region a12 a13 t13 60 72 := mkRegion (by decide +kernel)
private theorem m13x48to72 : Region a12 a13 t13 48 72 := joinRegion m13x48to60 m13x60to72
private theorem m13x72to84 : Region a12 a13 t13 72 84 := mkRegion (by decide +kernel)
private theorem m13x84to96 : Region a12 a13 t13 84 96 := mkRegion (by decide +kernel)
private theorem m13x72to96 : Region a12 a13 t13 72 96 := joinRegion m13x72to84 m13x84to96
private theorem m13x48to96 : Region a12 a13 t13 48 96 := joinRegion m13x48to72 m13x72to96
private theorem m13x0to96 : Region a12 a13 t13 0 96 := joinRegion m13x0to48 m13x48to96
private theorem m13x96to108 : Region a12 a13 t13 96 108 := mkRegion (by decide +kernel)
private theorem m13x108to120 : Region a12 a13 t13 108 120 := mkRegion (by decide +kernel)
private theorem m13x96to120 : Region a12 a13 t13 96 120 := joinRegion m13x96to108 m13x108to120
private theorem m13x120to132 : Region a12 a13 t13 120 132 := mkRegion (by decide +kernel)
private theorem m13x132to144 : Region a12 a13 t13 132 144 := mkRegion (by decide +kernel)
private theorem m13x120to144 : Region a12 a13 t13 120 144 := joinRegion m13x120to132 m13x132to144
private theorem m13x96to144 : Region a12 a13 t13 96 144 := joinRegion m13x96to120 m13x120to144
private theorem m13x144to156 : Region a12 a13 t13 144 156 := mkRegion (by decide +kernel)
private theorem m13x156to168 : Region a12 a13 t13 156 168 := mkRegion (by decide +kernel)
private theorem m13x144to168 : Region a12 a13 t13 144 168 := joinRegion m13x144to156 m13x156to168
private theorem m13x168to180 : Region a12 a13 t13 168 180 := mkRegion (by decide +kernel)
private theorem m13x180to192 : Region a12 a13 t13 180 192 := mkRegion (by decide +kernel)
private theorem m13x168to192 : Region a12 a13 t13 168 192 := joinRegion m13x168to180 m13x180to192
private theorem m13x144to192 : Region a12 a13 t13 144 192 := joinRegion m13x144to168 m13x168to192
private theorem m13x96to192 : Region a12 a13 t13 96 192 := joinRegion m13x96to144 m13x144to192
private theorem m13x0to192 : Region a12 a13 t13 0 192 := joinRegion m13x0to96 m13x96to192
theorem r13slice0 : Region a12 a13 t13 0 192 := m13x0to192
end Sowing.Packed.Seed3
