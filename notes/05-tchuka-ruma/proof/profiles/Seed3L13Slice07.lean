import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x1344to1356 : Region a12 a13 t13 1344 1356 := mkRegion (by decide +kernel)
private theorem m13x1356to1368 : Region a12 a13 t13 1356 1368 := mkRegion (by decide +kernel)
private theorem m13x1344to1368 : Region a12 a13 t13 1344 1368 := joinRegion m13x1344to1356 m13x1356to1368
private theorem m13x1368to1380 : Region a12 a13 t13 1368 1380 := mkRegion (by decide +kernel)
private theorem m13x1380to1392 : Region a12 a13 t13 1380 1392 := mkRegion (by decide +kernel)
private theorem m13x1368to1392 : Region a12 a13 t13 1368 1392 := joinRegion m13x1368to1380 m13x1380to1392
private theorem m13x1344to1392 : Region a12 a13 t13 1344 1392 := joinRegion m13x1344to1368 m13x1368to1392
private theorem m13x1392to1404 : Region a12 a13 t13 1392 1404 := mkRegion (by decide +kernel)
private theorem m13x1404to1416 : Region a12 a13 t13 1404 1416 := mkRegion (by decide +kernel)
private theorem m13x1392to1416 : Region a12 a13 t13 1392 1416 := joinRegion m13x1392to1404 m13x1404to1416
private theorem m13x1416to1428 : Region a12 a13 t13 1416 1428 := mkRegion (by decide +kernel)
private theorem m13x1428to1440 : Region a12 a13 t13 1428 1440 := mkRegion (by decide +kernel)
private theorem m13x1416to1440 : Region a12 a13 t13 1416 1440 := joinRegion m13x1416to1428 m13x1428to1440
private theorem m13x1392to1440 : Region a12 a13 t13 1392 1440 := joinRegion m13x1392to1416 m13x1416to1440
private theorem m13x1344to1440 : Region a12 a13 t13 1344 1440 := joinRegion m13x1344to1392 m13x1392to1440
private theorem m13x1440to1452 : Region a12 a13 t13 1440 1452 := mkRegion (by decide +kernel)
private theorem m13x1452to1464 : Region a12 a13 t13 1452 1464 := mkRegion (by decide +kernel)
private theorem m13x1440to1464 : Region a12 a13 t13 1440 1464 := joinRegion m13x1440to1452 m13x1452to1464
private theorem m13x1464to1476 : Region a12 a13 t13 1464 1476 := mkRegion (by decide +kernel)
private theorem m13x1476to1488 : Region a12 a13 t13 1476 1488 := mkRegion (by decide +kernel)
private theorem m13x1464to1488 : Region a12 a13 t13 1464 1488 := joinRegion m13x1464to1476 m13x1476to1488
private theorem m13x1440to1488 : Region a12 a13 t13 1440 1488 := joinRegion m13x1440to1464 m13x1464to1488
private theorem m13x1488to1500 : Region a12 a13 t13 1488 1500 := mkRegion (by decide +kernel)
private theorem m13x1500to1512 : Region a12 a13 t13 1500 1512 := mkRegion (by decide +kernel)
private theorem m13x1488to1512 : Region a12 a13 t13 1488 1512 := joinRegion m13x1488to1500 m13x1500to1512
private theorem m13x1512to1524 : Region a12 a13 t13 1512 1524 := mkRegion (by decide +kernel)
private theorem m13x1524to1536 : Region a12 a13 t13 1524 1536 := mkRegion (by decide +kernel)
private theorem m13x1512to1536 : Region a12 a13 t13 1512 1536 := joinRegion m13x1512to1524 m13x1524to1536
private theorem m13x1488to1536 : Region a12 a13 t13 1488 1536 := joinRegion m13x1488to1512 m13x1512to1536
private theorem m13x1440to1536 : Region a12 a13 t13 1440 1536 := joinRegion m13x1440to1488 m13x1488to1536
private theorem m13x1344to1536 : Region a12 a13 t13 1344 1536 := joinRegion m13x1344to1440 m13x1440to1536
theorem r13slice7 : Region a12 a13 t13 1344 1536 := m13x1344to1536
end Sowing.Packed.Seed3
