import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x1152to1164 : Region a12 a13 t13 1152 1164 := mkRegion (by decide +kernel)
private theorem m13x1164to1176 : Region a12 a13 t13 1164 1176 := mkRegion (by decide +kernel)
private theorem m13x1152to1176 : Region a12 a13 t13 1152 1176 := joinRegion m13x1152to1164 m13x1164to1176
private theorem m13x1176to1188 : Region a12 a13 t13 1176 1188 := mkRegion (by decide +kernel)
private theorem m13x1188to1200 : Region a12 a13 t13 1188 1200 := mkRegion (by decide +kernel)
private theorem m13x1176to1200 : Region a12 a13 t13 1176 1200 := joinRegion m13x1176to1188 m13x1188to1200
private theorem m13x1152to1200 : Region a12 a13 t13 1152 1200 := joinRegion m13x1152to1176 m13x1176to1200
private theorem m13x1200to1212 : Region a12 a13 t13 1200 1212 := mkRegion (by decide +kernel)
private theorem m13x1212to1224 : Region a12 a13 t13 1212 1224 := mkRegion (by decide +kernel)
private theorem m13x1200to1224 : Region a12 a13 t13 1200 1224 := joinRegion m13x1200to1212 m13x1212to1224
private theorem m13x1224to1236 : Region a12 a13 t13 1224 1236 := mkRegion (by decide +kernel)
private theorem m13x1236to1248 : Region a12 a13 t13 1236 1248 := mkRegion (by decide +kernel)
private theorem m13x1224to1248 : Region a12 a13 t13 1224 1248 := joinRegion m13x1224to1236 m13x1236to1248
private theorem m13x1200to1248 : Region a12 a13 t13 1200 1248 := joinRegion m13x1200to1224 m13x1224to1248
private theorem m13x1152to1248 : Region a12 a13 t13 1152 1248 := joinRegion m13x1152to1200 m13x1200to1248
private theorem m13x1248to1260 : Region a12 a13 t13 1248 1260 := mkRegion (by decide +kernel)
private theorem m13x1260to1272 : Region a12 a13 t13 1260 1272 := mkRegion (by decide +kernel)
private theorem m13x1248to1272 : Region a12 a13 t13 1248 1272 := joinRegion m13x1248to1260 m13x1260to1272
private theorem m13x1272to1284 : Region a12 a13 t13 1272 1284 := mkRegion (by decide +kernel)
private theorem m13x1284to1296 : Region a12 a13 t13 1284 1296 := mkRegion (by decide +kernel)
private theorem m13x1272to1296 : Region a12 a13 t13 1272 1296 := joinRegion m13x1272to1284 m13x1284to1296
private theorem m13x1248to1296 : Region a12 a13 t13 1248 1296 := joinRegion m13x1248to1272 m13x1272to1296
private theorem m13x1296to1308 : Region a12 a13 t13 1296 1308 := mkRegion (by decide +kernel)
private theorem m13x1308to1320 : Region a12 a13 t13 1308 1320 := mkRegion (by decide +kernel)
private theorem m13x1296to1320 : Region a12 a13 t13 1296 1320 := joinRegion m13x1296to1308 m13x1308to1320
private theorem m13x1320to1332 : Region a12 a13 t13 1320 1332 := mkRegion (by decide +kernel)
private theorem m13x1332to1344 : Region a12 a13 t13 1332 1344 := mkRegion (by decide +kernel)
private theorem m13x1320to1344 : Region a12 a13 t13 1320 1344 := joinRegion m13x1320to1332 m13x1332to1344
private theorem m13x1296to1344 : Region a12 a13 t13 1296 1344 := joinRegion m13x1296to1320 m13x1320to1344
private theorem m13x1248to1344 : Region a12 a13 t13 1248 1344 := joinRegion m13x1248to1296 m13x1296to1344
private theorem m13x1152to1344 : Region a12 a13 t13 1152 1344 := joinRegion m13x1152to1248 m13x1248to1344
theorem r13slice6 : Region a12 a13 t13 1152 1344 := m13x1152to1344
end Sowing.Packed.Seed3
