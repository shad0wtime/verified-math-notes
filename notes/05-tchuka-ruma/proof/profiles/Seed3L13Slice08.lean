import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x1536to1548 : Region a12 a13 t13 1536 1548 := mkRegion (by decide +kernel)
private theorem m13x1548to1560 : Region a12 a13 t13 1548 1560 := mkRegion (by decide +kernel)
private theorem m13x1536to1560 : Region a12 a13 t13 1536 1560 := joinRegion m13x1536to1548 m13x1548to1560
private theorem m13x1560to1572 : Region a12 a13 t13 1560 1572 := mkRegion (by decide +kernel)
private theorem m13x1572to1584 : Region a12 a13 t13 1572 1584 := mkRegion (by decide +kernel)
private theorem m13x1560to1584 : Region a12 a13 t13 1560 1584 := joinRegion m13x1560to1572 m13x1572to1584
private theorem m13x1536to1584 : Region a12 a13 t13 1536 1584 := joinRegion m13x1536to1560 m13x1560to1584
private theorem m13x1584to1596 : Region a12 a13 t13 1584 1596 := mkRegion (by decide +kernel)
private theorem m13x1596to1608 : Region a12 a13 t13 1596 1608 := mkRegion (by decide +kernel)
private theorem m13x1584to1608 : Region a12 a13 t13 1584 1608 := joinRegion m13x1584to1596 m13x1596to1608
private theorem m13x1608to1620 : Region a12 a13 t13 1608 1620 := mkRegion (by decide +kernel)
private theorem m13x1620to1632 : Region a12 a13 t13 1620 1632 := mkRegion (by decide +kernel)
private theorem m13x1608to1632 : Region a12 a13 t13 1608 1632 := joinRegion m13x1608to1620 m13x1620to1632
private theorem m13x1584to1632 : Region a12 a13 t13 1584 1632 := joinRegion m13x1584to1608 m13x1608to1632
private theorem m13x1536to1632 : Region a12 a13 t13 1536 1632 := joinRegion m13x1536to1584 m13x1584to1632
private theorem m13x1632to1644 : Region a12 a13 t13 1632 1644 := mkRegion (by decide +kernel)
private theorem m13x1644to1656 : Region a12 a13 t13 1644 1656 := mkRegion (by decide +kernel)
private theorem m13x1632to1656 : Region a12 a13 t13 1632 1656 := joinRegion m13x1632to1644 m13x1644to1656
private theorem m13x1656to1668 : Region a12 a13 t13 1656 1668 := mkRegion (by decide +kernel)
private theorem m13x1668to1680 : Region a12 a13 t13 1668 1680 := mkRegion (by decide +kernel)
private theorem m13x1656to1680 : Region a12 a13 t13 1656 1680 := joinRegion m13x1656to1668 m13x1668to1680
private theorem m13x1632to1680 : Region a12 a13 t13 1632 1680 := joinRegion m13x1632to1656 m13x1656to1680
private theorem m13x1680to1692 : Region a12 a13 t13 1680 1692 := mkRegion (by decide +kernel)
private theorem m13x1692to1704 : Region a12 a13 t13 1692 1704 := mkRegion (by decide +kernel)
private theorem m13x1680to1704 : Region a12 a13 t13 1680 1704 := joinRegion m13x1680to1692 m13x1692to1704
private theorem m13x1704to1716 : Region a12 a13 t13 1704 1716 := mkRegion (by decide +kernel)
private theorem m13x1716to1728 : Region a12 a13 t13 1716 1728 := mkRegion (by decide +kernel)
private theorem m13x1704to1728 : Region a12 a13 t13 1704 1728 := joinRegion m13x1704to1716 m13x1716to1728
private theorem m13x1680to1728 : Region a12 a13 t13 1680 1728 := joinRegion m13x1680to1704 m13x1704to1728
private theorem m13x1632to1728 : Region a12 a13 t13 1632 1728 := joinRegion m13x1632to1680 m13x1680to1728
private theorem m13x1536to1728 : Region a12 a13 t13 1536 1728 := joinRegion m13x1536to1632 m13x1632to1728
theorem r13slice8 : Region a12 a13 t13 1536 1728 := m13x1536to1728
end Sowing.Packed.Seed3
