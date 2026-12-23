import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x2688to2700 : Region a12 a13 t13 2688 2700 := mkRegion (by decide +kernel)
private theorem m13x2700to2712 : Region a12 a13 t13 2700 2712 := mkRegion (by decide +kernel)
private theorem m13x2688to2712 : Region a12 a13 t13 2688 2712 := joinRegion m13x2688to2700 m13x2700to2712
private theorem m13x2712to2724 : Region a12 a13 t13 2712 2724 := mkRegion (by decide +kernel)
private theorem m13x2724to2736 : Region a12 a13 t13 2724 2736 := mkRegion (by decide +kernel)
private theorem m13x2712to2736 : Region a12 a13 t13 2712 2736 := joinRegion m13x2712to2724 m13x2724to2736
private theorem m13x2688to2736 : Region a12 a13 t13 2688 2736 := joinRegion m13x2688to2712 m13x2712to2736
private theorem m13x2736to2748 : Region a12 a13 t13 2736 2748 := mkRegion (by decide +kernel)
private theorem m13x2748to2760 : Region a12 a13 t13 2748 2760 := mkRegion (by decide +kernel)
private theorem m13x2736to2760 : Region a12 a13 t13 2736 2760 := joinRegion m13x2736to2748 m13x2748to2760
private theorem m13x2760to2772 : Region a12 a13 t13 2760 2772 := mkRegion (by decide +kernel)
private theorem m13x2772to2784 : Region a12 a13 t13 2772 2784 := mkRegion (by decide +kernel)
private theorem m13x2760to2784 : Region a12 a13 t13 2760 2784 := joinRegion m13x2760to2772 m13x2772to2784
private theorem m13x2736to2784 : Region a12 a13 t13 2736 2784 := joinRegion m13x2736to2760 m13x2760to2784
private theorem m13x2688to2784 : Region a12 a13 t13 2688 2784 := joinRegion m13x2688to2736 m13x2736to2784
private theorem m13x2784to2796 : Region a12 a13 t13 2784 2796 := mkRegion (by decide +kernel)
private theorem m13x2796to2808 : Region a12 a13 t13 2796 2808 := mkRegion (by decide +kernel)
private theorem m13x2784to2808 : Region a12 a13 t13 2784 2808 := joinRegion m13x2784to2796 m13x2796to2808
private theorem m13x2808to2820 : Region a12 a13 t13 2808 2820 := mkRegion (by decide +kernel)
private theorem m13x2820to2832 : Region a12 a13 t13 2820 2832 := mkRegion (by decide +kernel)
private theorem m13x2808to2832 : Region a12 a13 t13 2808 2832 := joinRegion m13x2808to2820 m13x2820to2832
private theorem m13x2784to2832 : Region a12 a13 t13 2784 2832 := joinRegion m13x2784to2808 m13x2808to2832
private theorem m13x2832to2844 : Region a12 a13 t13 2832 2844 := mkRegion (by decide +kernel)
private theorem m13x2844to2856 : Region a12 a13 t13 2844 2856 := mkRegion (by decide +kernel)
private theorem m13x2832to2856 : Region a12 a13 t13 2832 2856 := joinRegion m13x2832to2844 m13x2844to2856
private theorem m13x2856to2868 : Region a12 a13 t13 2856 2868 := mkRegion (by decide +kernel)
private theorem m13x2868to2880 : Region a12 a13 t13 2868 2880 := mkRegion (by decide +kernel)
private theorem m13x2856to2880 : Region a12 a13 t13 2856 2880 := joinRegion m13x2856to2868 m13x2868to2880
private theorem m13x2832to2880 : Region a12 a13 t13 2832 2880 := joinRegion m13x2832to2856 m13x2856to2880
private theorem m13x2784to2880 : Region a12 a13 t13 2784 2880 := joinRegion m13x2784to2832 m13x2832to2880
private theorem m13x2688to2880 : Region a12 a13 t13 2688 2880 := joinRegion m13x2688to2784 m13x2784to2880
theorem r13slice14 : Region a12 a13 t13 2688 2880 := m13x2688to2880
end Sowing.Packed.Seed3
