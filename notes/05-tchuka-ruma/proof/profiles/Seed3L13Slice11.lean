import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x2112to2124 : Region a12 a13 t13 2112 2124 := mkRegion (by decide +kernel)
private theorem m13x2124to2136 : Region a12 a13 t13 2124 2136 := mkRegion (by decide +kernel)
private theorem m13x2112to2136 : Region a12 a13 t13 2112 2136 := joinRegion m13x2112to2124 m13x2124to2136
private theorem m13x2136to2148 : Region a12 a13 t13 2136 2148 := mkRegion (by decide +kernel)
private theorem m13x2148to2160 : Region a12 a13 t13 2148 2160 := mkRegion (by decide +kernel)
private theorem m13x2136to2160 : Region a12 a13 t13 2136 2160 := joinRegion m13x2136to2148 m13x2148to2160
private theorem m13x2112to2160 : Region a12 a13 t13 2112 2160 := joinRegion m13x2112to2136 m13x2136to2160
private theorem m13x2160to2172 : Region a12 a13 t13 2160 2172 := mkRegion (by decide +kernel)
private theorem m13x2172to2184 : Region a12 a13 t13 2172 2184 := mkRegion (by decide +kernel)
private theorem m13x2160to2184 : Region a12 a13 t13 2160 2184 := joinRegion m13x2160to2172 m13x2172to2184
private theorem m13x2184to2196 : Region a12 a13 t13 2184 2196 := mkRegion (by decide +kernel)
private theorem m13x2196to2208 : Region a12 a13 t13 2196 2208 := mkRegion (by decide +kernel)
private theorem m13x2184to2208 : Region a12 a13 t13 2184 2208 := joinRegion m13x2184to2196 m13x2196to2208
private theorem m13x2160to2208 : Region a12 a13 t13 2160 2208 := joinRegion m13x2160to2184 m13x2184to2208
private theorem m13x2112to2208 : Region a12 a13 t13 2112 2208 := joinRegion m13x2112to2160 m13x2160to2208
private theorem m13x2208to2220 : Region a12 a13 t13 2208 2220 := mkRegion (by decide +kernel)
private theorem m13x2220to2232 : Region a12 a13 t13 2220 2232 := mkRegion (by decide +kernel)
private theorem m13x2208to2232 : Region a12 a13 t13 2208 2232 := joinRegion m13x2208to2220 m13x2220to2232
private theorem m13x2232to2244 : Region a12 a13 t13 2232 2244 := mkRegion (by decide +kernel)
private theorem m13x2244to2256 : Region a12 a13 t13 2244 2256 := mkRegion (by decide +kernel)
private theorem m13x2232to2256 : Region a12 a13 t13 2232 2256 := joinRegion m13x2232to2244 m13x2244to2256
private theorem m13x2208to2256 : Region a12 a13 t13 2208 2256 := joinRegion m13x2208to2232 m13x2232to2256
private theorem m13x2256to2268 : Region a12 a13 t13 2256 2268 := mkRegion (by decide +kernel)
private theorem m13x2268to2280 : Region a12 a13 t13 2268 2280 := mkRegion (by decide +kernel)
private theorem m13x2256to2280 : Region a12 a13 t13 2256 2280 := joinRegion m13x2256to2268 m13x2268to2280
private theorem m13x2280to2292 : Region a12 a13 t13 2280 2292 := mkRegion (by decide +kernel)
private theorem m13x2292to2304 : Region a12 a13 t13 2292 2304 := mkRegion (by decide +kernel)
private theorem m13x2280to2304 : Region a12 a13 t13 2280 2304 := joinRegion m13x2280to2292 m13x2292to2304
private theorem m13x2256to2304 : Region a12 a13 t13 2256 2304 := joinRegion m13x2256to2280 m13x2280to2304
private theorem m13x2208to2304 : Region a12 a13 t13 2208 2304 := joinRegion m13x2208to2256 m13x2256to2304
private theorem m13x2112to2304 : Region a12 a13 t13 2112 2304 := joinRegion m13x2112to2208 m13x2208to2304
theorem r13slice11 : Region a12 a13 t13 2112 2304 := m13x2112to2304
end Sowing.Packed.Seed3
