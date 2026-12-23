import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x576to588 : Region a12 a13 t13 576 588 := mkRegion (by decide +kernel)
private theorem m13x588to600 : Region a12 a13 t13 588 600 := mkRegion (by decide +kernel)
private theorem m13x576to600 : Region a12 a13 t13 576 600 := joinRegion m13x576to588 m13x588to600
private theorem m13x600to612 : Region a12 a13 t13 600 612 := mkRegion (by decide +kernel)
private theorem m13x612to624 : Region a12 a13 t13 612 624 := mkRegion (by decide +kernel)
private theorem m13x600to624 : Region a12 a13 t13 600 624 := joinRegion m13x600to612 m13x612to624
private theorem m13x576to624 : Region a12 a13 t13 576 624 := joinRegion m13x576to600 m13x600to624
private theorem m13x624to636 : Region a12 a13 t13 624 636 := mkRegion (by decide +kernel)
private theorem m13x636to648 : Region a12 a13 t13 636 648 := mkRegion (by decide +kernel)
private theorem m13x624to648 : Region a12 a13 t13 624 648 := joinRegion m13x624to636 m13x636to648
private theorem m13x648to660 : Region a12 a13 t13 648 660 := mkRegion (by decide +kernel)
private theorem m13x660to672 : Region a12 a13 t13 660 672 := mkRegion (by decide +kernel)
private theorem m13x648to672 : Region a12 a13 t13 648 672 := joinRegion m13x648to660 m13x660to672
private theorem m13x624to672 : Region a12 a13 t13 624 672 := joinRegion m13x624to648 m13x648to672
private theorem m13x576to672 : Region a12 a13 t13 576 672 := joinRegion m13x576to624 m13x624to672
private theorem m13x672to684 : Region a12 a13 t13 672 684 := mkRegion (by decide +kernel)
private theorem m13x684to696 : Region a12 a13 t13 684 696 := mkRegion (by decide +kernel)
private theorem m13x672to696 : Region a12 a13 t13 672 696 := joinRegion m13x672to684 m13x684to696
private theorem m13x696to708 : Region a12 a13 t13 696 708 := mkRegion (by decide +kernel)
private theorem m13x708to720 : Region a12 a13 t13 708 720 := mkRegion (by decide +kernel)
private theorem m13x696to720 : Region a12 a13 t13 696 720 := joinRegion m13x696to708 m13x708to720
private theorem m13x672to720 : Region a12 a13 t13 672 720 := joinRegion m13x672to696 m13x696to720
private theorem m13x720to732 : Region a12 a13 t13 720 732 := mkRegion (by decide +kernel)
private theorem m13x732to744 : Region a12 a13 t13 732 744 := mkRegion (by decide +kernel)
private theorem m13x720to744 : Region a12 a13 t13 720 744 := joinRegion m13x720to732 m13x732to744
private theorem m13x744to756 : Region a12 a13 t13 744 756 := mkRegion (by decide +kernel)
private theorem m13x756to768 : Region a12 a13 t13 756 768 := mkRegion (by decide +kernel)
private theorem m13x744to768 : Region a12 a13 t13 744 768 := joinRegion m13x744to756 m13x756to768
private theorem m13x720to768 : Region a12 a13 t13 720 768 := joinRegion m13x720to744 m13x744to768
private theorem m13x672to768 : Region a12 a13 t13 672 768 := joinRegion m13x672to720 m13x720to768
private theorem m13x576to768 : Region a12 a13 t13 576 768 := joinRegion m13x576to672 m13x672to768
theorem r13slice3 : Region a12 a13 t13 576 768 := m13x576to768
end Sowing.Packed.Seed3
