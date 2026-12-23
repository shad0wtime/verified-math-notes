import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x384to396 : Region a12 a13 t13 384 396 := mkRegion (by decide +kernel)
private theorem m13x396to408 : Region a12 a13 t13 396 408 := mkRegion (by decide +kernel)
private theorem m13x384to408 : Region a12 a13 t13 384 408 := joinRegion m13x384to396 m13x396to408
private theorem m13x408to420 : Region a12 a13 t13 408 420 := mkRegion (by decide +kernel)
private theorem m13x420to432 : Region a12 a13 t13 420 432 := mkRegion (by decide +kernel)
private theorem m13x408to432 : Region a12 a13 t13 408 432 := joinRegion m13x408to420 m13x420to432
private theorem m13x384to432 : Region a12 a13 t13 384 432 := joinRegion m13x384to408 m13x408to432
private theorem m13x432to444 : Region a12 a13 t13 432 444 := mkRegion (by decide +kernel)
private theorem m13x444to456 : Region a12 a13 t13 444 456 := mkRegion (by decide +kernel)
private theorem m13x432to456 : Region a12 a13 t13 432 456 := joinRegion m13x432to444 m13x444to456
private theorem m13x456to468 : Region a12 a13 t13 456 468 := mkRegion (by decide +kernel)
private theorem m13x468to480 : Region a12 a13 t13 468 480 := mkRegion (by decide +kernel)
private theorem m13x456to480 : Region a12 a13 t13 456 480 := joinRegion m13x456to468 m13x468to480
private theorem m13x432to480 : Region a12 a13 t13 432 480 := joinRegion m13x432to456 m13x456to480
private theorem m13x384to480 : Region a12 a13 t13 384 480 := joinRegion m13x384to432 m13x432to480
private theorem m13x480to492 : Region a12 a13 t13 480 492 := mkRegion (by decide +kernel)
private theorem m13x492to504 : Region a12 a13 t13 492 504 := mkRegion (by decide +kernel)
private theorem m13x480to504 : Region a12 a13 t13 480 504 := joinRegion m13x480to492 m13x492to504
private theorem m13x504to516 : Region a12 a13 t13 504 516 := mkRegion (by decide +kernel)
private theorem m13x516to528 : Region a12 a13 t13 516 528 := mkRegion (by decide +kernel)
private theorem m13x504to528 : Region a12 a13 t13 504 528 := joinRegion m13x504to516 m13x516to528
private theorem m13x480to528 : Region a12 a13 t13 480 528 := joinRegion m13x480to504 m13x504to528
private theorem m13x528to540 : Region a12 a13 t13 528 540 := mkRegion (by decide +kernel)
private theorem m13x540to552 : Region a12 a13 t13 540 552 := mkRegion (by decide +kernel)
private theorem m13x528to552 : Region a12 a13 t13 528 552 := joinRegion m13x528to540 m13x540to552
private theorem m13x552to564 : Region a12 a13 t13 552 564 := mkRegion (by decide +kernel)
private theorem m13x564to576 : Region a12 a13 t13 564 576 := mkRegion (by decide +kernel)
private theorem m13x552to576 : Region a12 a13 t13 552 576 := joinRegion m13x552to564 m13x564to576
private theorem m13x528to576 : Region a12 a13 t13 528 576 := joinRegion m13x528to552 m13x552to576
private theorem m13x480to576 : Region a12 a13 t13 480 576 := joinRegion m13x480to528 m13x528to576
private theorem m13x384to576 : Region a12 a13 t13 384 576 := joinRegion m13x384to480 m13x480to576
theorem r13slice2 : Region a12 a13 t13 384 576 := m13x384to576
end Sowing.Packed.Seed3
