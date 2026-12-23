import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x960to972 : Region a12 a13 t13 960 972 := mkRegion (by decide +kernel)
private theorem m13x972to984 : Region a12 a13 t13 972 984 := mkRegion (by decide +kernel)
private theorem m13x960to984 : Region a12 a13 t13 960 984 := joinRegion m13x960to972 m13x972to984
private theorem m13x984to996 : Region a12 a13 t13 984 996 := mkRegion (by decide +kernel)
private theorem m13x996to1008 : Region a12 a13 t13 996 1008 := mkRegion (by decide +kernel)
private theorem m13x984to1008 : Region a12 a13 t13 984 1008 := joinRegion m13x984to996 m13x996to1008
private theorem m13x960to1008 : Region a12 a13 t13 960 1008 := joinRegion m13x960to984 m13x984to1008
private theorem m13x1008to1020 : Region a12 a13 t13 1008 1020 := mkRegion (by decide +kernel)
private theorem m13x1020to1032 : Region a12 a13 t13 1020 1032 := mkRegion (by decide +kernel)
private theorem m13x1008to1032 : Region a12 a13 t13 1008 1032 := joinRegion m13x1008to1020 m13x1020to1032
private theorem m13x1032to1044 : Region a12 a13 t13 1032 1044 := mkRegion (by decide +kernel)
private theorem m13x1044to1056 : Region a12 a13 t13 1044 1056 := mkRegion (by decide +kernel)
private theorem m13x1032to1056 : Region a12 a13 t13 1032 1056 := joinRegion m13x1032to1044 m13x1044to1056
private theorem m13x1008to1056 : Region a12 a13 t13 1008 1056 := joinRegion m13x1008to1032 m13x1032to1056
private theorem m13x960to1056 : Region a12 a13 t13 960 1056 := joinRegion m13x960to1008 m13x1008to1056
private theorem m13x1056to1068 : Region a12 a13 t13 1056 1068 := mkRegion (by decide +kernel)
private theorem m13x1068to1080 : Region a12 a13 t13 1068 1080 := mkRegion (by decide +kernel)
private theorem m13x1056to1080 : Region a12 a13 t13 1056 1080 := joinRegion m13x1056to1068 m13x1068to1080
private theorem m13x1080to1092 : Region a12 a13 t13 1080 1092 := mkRegion (by decide +kernel)
private theorem m13x1092to1104 : Region a12 a13 t13 1092 1104 := mkRegion (by decide +kernel)
private theorem m13x1080to1104 : Region a12 a13 t13 1080 1104 := joinRegion m13x1080to1092 m13x1092to1104
private theorem m13x1056to1104 : Region a12 a13 t13 1056 1104 := joinRegion m13x1056to1080 m13x1080to1104
private theorem m13x1104to1116 : Region a12 a13 t13 1104 1116 := mkRegion (by decide +kernel)
private theorem m13x1116to1128 : Region a12 a13 t13 1116 1128 := mkRegion (by decide +kernel)
private theorem m13x1104to1128 : Region a12 a13 t13 1104 1128 := joinRegion m13x1104to1116 m13x1116to1128
private theorem m13x1128to1140 : Region a12 a13 t13 1128 1140 := mkRegion (by decide +kernel)
private theorem m13x1140to1152 : Region a12 a13 t13 1140 1152 := mkRegion (by decide +kernel)
private theorem m13x1128to1152 : Region a12 a13 t13 1128 1152 := joinRegion m13x1128to1140 m13x1140to1152
private theorem m13x1104to1152 : Region a12 a13 t13 1104 1152 := joinRegion m13x1104to1128 m13x1128to1152
private theorem m13x1056to1152 : Region a12 a13 t13 1056 1152 := joinRegion m13x1056to1104 m13x1104to1152
private theorem m13x960to1152 : Region a12 a13 t13 960 1152 := joinRegion m13x960to1056 m13x1056to1152
theorem r13slice5 : Region a12 a13 t13 960 1152 := m13x960to1152
end Sowing.Packed.Seed3
