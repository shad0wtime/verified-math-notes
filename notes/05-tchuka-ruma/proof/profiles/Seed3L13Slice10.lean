import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x1920to1932 : Region a12 a13 t13 1920 1932 := mkRegion (by decide +kernel)
private theorem m13x1932to1944 : Region a12 a13 t13 1932 1944 := mkRegion (by decide +kernel)
private theorem m13x1920to1944 : Region a12 a13 t13 1920 1944 := joinRegion m13x1920to1932 m13x1932to1944
private theorem m13x1944to1956 : Region a12 a13 t13 1944 1956 := mkRegion (by decide +kernel)
private theorem m13x1956to1968 : Region a12 a13 t13 1956 1968 := mkRegion (by decide +kernel)
private theorem m13x1944to1968 : Region a12 a13 t13 1944 1968 := joinRegion m13x1944to1956 m13x1956to1968
private theorem m13x1920to1968 : Region a12 a13 t13 1920 1968 := joinRegion m13x1920to1944 m13x1944to1968
private theorem m13x1968to1980 : Region a12 a13 t13 1968 1980 := mkRegion (by decide +kernel)
private theorem m13x1980to1992 : Region a12 a13 t13 1980 1992 := mkRegion (by decide +kernel)
private theorem m13x1968to1992 : Region a12 a13 t13 1968 1992 := joinRegion m13x1968to1980 m13x1980to1992
private theorem m13x1992to2004 : Region a12 a13 t13 1992 2004 := mkRegion (by decide +kernel)
private theorem m13x2004to2016 : Region a12 a13 t13 2004 2016 := mkRegion (by decide +kernel)
private theorem m13x1992to2016 : Region a12 a13 t13 1992 2016 := joinRegion m13x1992to2004 m13x2004to2016
private theorem m13x1968to2016 : Region a12 a13 t13 1968 2016 := joinRegion m13x1968to1992 m13x1992to2016
private theorem m13x1920to2016 : Region a12 a13 t13 1920 2016 := joinRegion m13x1920to1968 m13x1968to2016
private theorem m13x2016to2028 : Region a12 a13 t13 2016 2028 := mkRegion (by decide +kernel)
private theorem m13x2028to2040 : Region a12 a13 t13 2028 2040 := mkRegion (by decide +kernel)
private theorem m13x2016to2040 : Region a12 a13 t13 2016 2040 := joinRegion m13x2016to2028 m13x2028to2040
private theorem m13x2040to2052 : Region a12 a13 t13 2040 2052 := mkRegion (by decide +kernel)
private theorem m13x2052to2064 : Region a12 a13 t13 2052 2064 := mkRegion (by decide +kernel)
private theorem m13x2040to2064 : Region a12 a13 t13 2040 2064 := joinRegion m13x2040to2052 m13x2052to2064
private theorem m13x2016to2064 : Region a12 a13 t13 2016 2064 := joinRegion m13x2016to2040 m13x2040to2064
private theorem m13x2064to2076 : Region a12 a13 t13 2064 2076 := mkRegion (by decide +kernel)
private theorem m13x2076to2088 : Region a12 a13 t13 2076 2088 := mkRegion (by decide +kernel)
private theorem m13x2064to2088 : Region a12 a13 t13 2064 2088 := joinRegion m13x2064to2076 m13x2076to2088
private theorem m13x2088to2100 : Region a12 a13 t13 2088 2100 := mkRegion (by decide +kernel)
private theorem m13x2100to2112 : Region a12 a13 t13 2100 2112 := mkRegion (by decide +kernel)
private theorem m13x2088to2112 : Region a12 a13 t13 2088 2112 := joinRegion m13x2088to2100 m13x2100to2112
private theorem m13x2064to2112 : Region a12 a13 t13 2064 2112 := joinRegion m13x2064to2088 m13x2088to2112
private theorem m13x2016to2112 : Region a12 a13 t13 2016 2112 := joinRegion m13x2016to2064 m13x2064to2112
private theorem m13x1920to2112 : Region a12 a13 t13 1920 2112 := joinRegion m13x1920to2016 m13x2016to2112
theorem r13slice10 : Region a12 a13 t13 1920 2112 := m13x1920to2112
end Sowing.Packed.Seed3
