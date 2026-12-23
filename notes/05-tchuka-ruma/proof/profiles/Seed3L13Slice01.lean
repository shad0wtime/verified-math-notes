import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x192to204 : Region a12 a13 t13 192 204 := mkRegion (by decide +kernel)
private theorem m13x204to216 : Region a12 a13 t13 204 216 := mkRegion (by decide +kernel)
private theorem m13x192to216 : Region a12 a13 t13 192 216 := joinRegion m13x192to204 m13x204to216
private theorem m13x216to228 : Region a12 a13 t13 216 228 := mkRegion (by decide +kernel)
private theorem m13x228to240 : Region a12 a13 t13 228 240 := mkRegion (by decide +kernel)
private theorem m13x216to240 : Region a12 a13 t13 216 240 := joinRegion m13x216to228 m13x228to240
private theorem m13x192to240 : Region a12 a13 t13 192 240 := joinRegion m13x192to216 m13x216to240
private theorem m13x240to252 : Region a12 a13 t13 240 252 := mkRegion (by decide +kernel)
private theorem m13x252to264 : Region a12 a13 t13 252 264 := mkRegion (by decide +kernel)
private theorem m13x240to264 : Region a12 a13 t13 240 264 := joinRegion m13x240to252 m13x252to264
private theorem m13x264to276 : Region a12 a13 t13 264 276 := mkRegion (by decide +kernel)
private theorem m13x276to288 : Region a12 a13 t13 276 288 := mkRegion (by decide +kernel)
private theorem m13x264to288 : Region a12 a13 t13 264 288 := joinRegion m13x264to276 m13x276to288
private theorem m13x240to288 : Region a12 a13 t13 240 288 := joinRegion m13x240to264 m13x264to288
private theorem m13x192to288 : Region a12 a13 t13 192 288 := joinRegion m13x192to240 m13x240to288
private theorem m13x288to300 : Region a12 a13 t13 288 300 := mkRegion (by decide +kernel)
private theorem m13x300to312 : Region a12 a13 t13 300 312 := mkRegion (by decide +kernel)
private theorem m13x288to312 : Region a12 a13 t13 288 312 := joinRegion m13x288to300 m13x300to312
private theorem m13x312to324 : Region a12 a13 t13 312 324 := mkRegion (by decide +kernel)
private theorem m13x324to336 : Region a12 a13 t13 324 336 := mkRegion (by decide +kernel)
private theorem m13x312to336 : Region a12 a13 t13 312 336 := joinRegion m13x312to324 m13x324to336
private theorem m13x288to336 : Region a12 a13 t13 288 336 := joinRegion m13x288to312 m13x312to336
private theorem m13x336to348 : Region a12 a13 t13 336 348 := mkRegion (by decide +kernel)
private theorem m13x348to360 : Region a12 a13 t13 348 360 := mkRegion (by decide +kernel)
private theorem m13x336to360 : Region a12 a13 t13 336 360 := joinRegion m13x336to348 m13x348to360
private theorem m13x360to372 : Region a12 a13 t13 360 372 := mkRegion (by decide +kernel)
private theorem m13x372to384 : Region a12 a13 t13 372 384 := mkRegion (by decide +kernel)
private theorem m13x360to384 : Region a12 a13 t13 360 384 := joinRegion m13x360to372 m13x372to384
private theorem m13x336to384 : Region a12 a13 t13 336 384 := joinRegion m13x336to360 m13x360to384
private theorem m13x288to384 : Region a12 a13 t13 288 384 := joinRegion m13x288to336 m13x336to384
private theorem m13x192to384 : Region a12 a13 t13 192 384 := joinRegion m13x192to288 m13x288to384
theorem r13slice1 : Region a12 a13 t13 192 384 := m13x192to384
end Sowing.Packed.Seed3
