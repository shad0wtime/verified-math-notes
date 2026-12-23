import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x2880to2892 : Region a12 a13 t13 2880 2892 := mkRegion (by decide +kernel)
private theorem m13x2892to2904 : Region a12 a13 t13 2892 2904 := mkRegion (by decide +kernel)
private theorem m13x2880to2904 : Region a12 a13 t13 2880 2904 := joinRegion m13x2880to2892 m13x2892to2904
private theorem m13x2904to2916 : Region a12 a13 t13 2904 2916 := mkRegion (by decide +kernel)
private theorem m13x2916to2928 : Region a12 a13 t13 2916 2928 := mkRegion (by decide +kernel)
private theorem m13x2904to2928 : Region a12 a13 t13 2904 2928 := joinRegion m13x2904to2916 m13x2916to2928
private theorem m13x2880to2928 : Region a12 a13 t13 2880 2928 := joinRegion m13x2880to2904 m13x2904to2928
private theorem m13x2928to2940 : Region a12 a13 t13 2928 2940 := mkRegion (by decide +kernel)
private theorem m13x2940to2952 : Region a12 a13 t13 2940 2952 := mkRegion (by decide +kernel)
private theorem m13x2928to2952 : Region a12 a13 t13 2928 2952 := joinRegion m13x2928to2940 m13x2940to2952
private theorem m13x2952to2964 : Region a12 a13 t13 2952 2964 := mkRegion (by decide +kernel)
private theorem m13x2964to2976 : Region a12 a13 t13 2964 2976 := mkRegion (by decide +kernel)
private theorem m13x2952to2976 : Region a12 a13 t13 2952 2976 := joinRegion m13x2952to2964 m13x2964to2976
private theorem m13x2928to2976 : Region a12 a13 t13 2928 2976 := joinRegion m13x2928to2952 m13x2952to2976
private theorem m13x2880to2976 : Region a12 a13 t13 2880 2976 := joinRegion m13x2880to2928 m13x2928to2976
private theorem m13x2976to2988 : Region a12 a13 t13 2976 2988 := mkRegion (by decide +kernel)
private theorem m13x2988to3000 : Region a12 a13 t13 2988 3000 := mkRegion (by decide +kernel)
private theorem m13x2976to3000 : Region a12 a13 t13 2976 3000 := joinRegion m13x2976to2988 m13x2988to3000
private theorem m13x3000to3012 : Region a12 a13 t13 3000 3012 := mkRegion (by decide +kernel)
private theorem m13x3012to3024 : Region a12 a13 t13 3012 3024 := mkRegion (by decide +kernel)
private theorem m13x3000to3024 : Region a12 a13 t13 3000 3024 := joinRegion m13x3000to3012 m13x3012to3024
private theorem m13x2976to3024 : Region a12 a13 t13 2976 3024 := joinRegion m13x2976to3000 m13x3000to3024
private theorem m13x3024to3036 : Region a12 a13 t13 3024 3036 := mkRegion (by decide +kernel)
private theorem m13x3036to3048 : Region a12 a13 t13 3036 3048 := mkRegion (by decide +kernel)
private theorem m13x3024to3048 : Region a12 a13 t13 3024 3048 := joinRegion m13x3024to3036 m13x3036to3048
private theorem m13x3048to3060 : Region a12 a13 t13 3048 3060 := mkRegion (by decide +kernel)
private theorem m13x3060to3072 : Region a12 a13 t13 3060 3072 := mkRegion (by decide +kernel)
private theorem m13x3048to3072 : Region a12 a13 t13 3048 3072 := joinRegion m13x3048to3060 m13x3060to3072
private theorem m13x3024to3072 : Region a12 a13 t13 3024 3072 := joinRegion m13x3024to3048 m13x3048to3072
private theorem m13x2976to3072 : Region a12 a13 t13 2976 3072 := joinRegion m13x2976to3024 m13x3024to3072
private theorem m13x2880to3072 : Region a12 a13 t13 2880 3072 := joinRegion m13x2880to2976 m13x2976to3072
theorem r13slice15 : Region a12 a13 t13 2880 3072 := m13x2880to3072
end Sowing.Packed.Seed3
