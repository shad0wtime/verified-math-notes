import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x2304to2316 : Region a12 a13 t13 2304 2316 := mkRegion (by decide +kernel)
private theorem m13x2316to2328 : Region a12 a13 t13 2316 2328 := mkRegion (by decide +kernel)
private theorem m13x2304to2328 : Region a12 a13 t13 2304 2328 := joinRegion m13x2304to2316 m13x2316to2328
private theorem m13x2328to2340 : Region a12 a13 t13 2328 2340 := mkRegion (by decide +kernel)
private theorem m13x2340to2352 : Region a12 a13 t13 2340 2352 := mkRegion (by decide +kernel)
private theorem m13x2328to2352 : Region a12 a13 t13 2328 2352 := joinRegion m13x2328to2340 m13x2340to2352
private theorem m13x2304to2352 : Region a12 a13 t13 2304 2352 := joinRegion m13x2304to2328 m13x2328to2352
private theorem m13x2352to2364 : Region a12 a13 t13 2352 2364 := mkRegion (by decide +kernel)
private theorem m13x2364to2376 : Region a12 a13 t13 2364 2376 := mkRegion (by decide +kernel)
private theorem m13x2352to2376 : Region a12 a13 t13 2352 2376 := joinRegion m13x2352to2364 m13x2364to2376
private theorem m13x2376to2388 : Region a12 a13 t13 2376 2388 := mkRegion (by decide +kernel)
private theorem m13x2388to2400 : Region a12 a13 t13 2388 2400 := mkRegion (by decide +kernel)
private theorem m13x2376to2400 : Region a12 a13 t13 2376 2400 := joinRegion m13x2376to2388 m13x2388to2400
private theorem m13x2352to2400 : Region a12 a13 t13 2352 2400 := joinRegion m13x2352to2376 m13x2376to2400
private theorem m13x2304to2400 : Region a12 a13 t13 2304 2400 := joinRegion m13x2304to2352 m13x2352to2400
private theorem m13x2400to2412 : Region a12 a13 t13 2400 2412 := mkRegion (by decide +kernel)
private theorem m13x2412to2424 : Region a12 a13 t13 2412 2424 := mkRegion (by decide +kernel)
private theorem m13x2400to2424 : Region a12 a13 t13 2400 2424 := joinRegion m13x2400to2412 m13x2412to2424
private theorem m13x2424to2436 : Region a12 a13 t13 2424 2436 := mkRegion (by decide +kernel)
private theorem m13x2436to2448 : Region a12 a13 t13 2436 2448 := mkRegion (by decide +kernel)
private theorem m13x2424to2448 : Region a12 a13 t13 2424 2448 := joinRegion m13x2424to2436 m13x2436to2448
private theorem m13x2400to2448 : Region a12 a13 t13 2400 2448 := joinRegion m13x2400to2424 m13x2424to2448
private theorem m13x2448to2460 : Region a12 a13 t13 2448 2460 := mkRegion (by decide +kernel)
private theorem m13x2460to2472 : Region a12 a13 t13 2460 2472 := mkRegion (by decide +kernel)
private theorem m13x2448to2472 : Region a12 a13 t13 2448 2472 := joinRegion m13x2448to2460 m13x2460to2472
private theorem m13x2472to2484 : Region a12 a13 t13 2472 2484 := mkRegion (by decide +kernel)
private theorem m13x2484to2496 : Region a12 a13 t13 2484 2496 := mkRegion (by decide +kernel)
private theorem m13x2472to2496 : Region a12 a13 t13 2472 2496 := joinRegion m13x2472to2484 m13x2484to2496
private theorem m13x2448to2496 : Region a12 a13 t13 2448 2496 := joinRegion m13x2448to2472 m13x2472to2496
private theorem m13x2400to2496 : Region a12 a13 t13 2400 2496 := joinRegion m13x2400to2448 m13x2448to2496
private theorem m13x2304to2496 : Region a12 a13 t13 2304 2496 := joinRegion m13x2304to2400 m13x2400to2496
theorem r13slice12 : Region a12 a13 t13 2304 2496 := m13x2304to2496
end Sowing.Packed.Seed3
