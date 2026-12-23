import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x2496to2508 : Region a12 a13 t13 2496 2508 := mkRegion (by decide +kernel)
private theorem m13x2508to2520 : Region a12 a13 t13 2508 2520 := mkRegion (by decide +kernel)
private theorem m13x2496to2520 : Region a12 a13 t13 2496 2520 := joinRegion m13x2496to2508 m13x2508to2520
private theorem m13x2520to2532 : Region a12 a13 t13 2520 2532 := mkRegion (by decide +kernel)
private theorem m13x2532to2544 : Region a12 a13 t13 2532 2544 := mkRegion (by decide +kernel)
private theorem m13x2520to2544 : Region a12 a13 t13 2520 2544 := joinRegion m13x2520to2532 m13x2532to2544
private theorem m13x2496to2544 : Region a12 a13 t13 2496 2544 := joinRegion m13x2496to2520 m13x2520to2544
private theorem m13x2544to2556 : Region a12 a13 t13 2544 2556 := mkRegion (by decide +kernel)
private theorem m13x2556to2568 : Region a12 a13 t13 2556 2568 := mkRegion (by decide +kernel)
private theorem m13x2544to2568 : Region a12 a13 t13 2544 2568 := joinRegion m13x2544to2556 m13x2556to2568
private theorem m13x2568to2580 : Region a12 a13 t13 2568 2580 := mkRegion (by decide +kernel)
private theorem m13x2580to2592 : Region a12 a13 t13 2580 2592 := mkRegion (by decide +kernel)
private theorem m13x2568to2592 : Region a12 a13 t13 2568 2592 := joinRegion m13x2568to2580 m13x2580to2592
private theorem m13x2544to2592 : Region a12 a13 t13 2544 2592 := joinRegion m13x2544to2568 m13x2568to2592
private theorem m13x2496to2592 : Region a12 a13 t13 2496 2592 := joinRegion m13x2496to2544 m13x2544to2592
private theorem m13x2592to2604 : Region a12 a13 t13 2592 2604 := mkRegion (by decide +kernel)
private theorem m13x2604to2616 : Region a12 a13 t13 2604 2616 := mkRegion (by decide +kernel)
private theorem m13x2592to2616 : Region a12 a13 t13 2592 2616 := joinRegion m13x2592to2604 m13x2604to2616
private theorem m13x2616to2628 : Region a12 a13 t13 2616 2628 := mkRegion (by decide +kernel)
private theorem m13x2628to2640 : Region a12 a13 t13 2628 2640 := mkRegion (by decide +kernel)
private theorem m13x2616to2640 : Region a12 a13 t13 2616 2640 := joinRegion m13x2616to2628 m13x2628to2640
private theorem m13x2592to2640 : Region a12 a13 t13 2592 2640 := joinRegion m13x2592to2616 m13x2616to2640
private theorem m13x2640to2652 : Region a12 a13 t13 2640 2652 := mkRegion (by decide +kernel)
private theorem m13x2652to2664 : Region a12 a13 t13 2652 2664 := mkRegion (by decide +kernel)
private theorem m13x2640to2664 : Region a12 a13 t13 2640 2664 := joinRegion m13x2640to2652 m13x2652to2664
private theorem m13x2664to2676 : Region a12 a13 t13 2664 2676 := mkRegion (by decide +kernel)
private theorem m13x2676to2688 : Region a12 a13 t13 2676 2688 := mkRegion (by decide +kernel)
private theorem m13x2664to2688 : Region a12 a13 t13 2664 2688 := joinRegion m13x2664to2676 m13x2676to2688
private theorem m13x2640to2688 : Region a12 a13 t13 2640 2688 := joinRegion m13x2640to2664 m13x2664to2688
private theorem m13x2592to2688 : Region a12 a13 t13 2592 2688 := joinRegion m13x2592to2640 m13x2640to2688
private theorem m13x2496to2688 : Region a12 a13 t13 2496 2688 := joinRegion m13x2496to2592 m13x2592to2688
theorem r13slice13 : Region a12 a13 t13 2496 2688 := m13x2496to2688
end Sowing.Packed.Seed3
