import Seed3L06
import Metric
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace Sowing.Packed.Seed3
private def z6b0x23 (i : Nat) : Nat := (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x4cd35155145574b2cd3ce48c else 0x3cd51428e44d30e39148e59b) else (if i < 3 then 0x51c41851061451c38b3cf296 else (if i < 4 then 0x69639555a69230c30c310410 else 0x41248c2cb35534d59045634e))) else (if i < 8 then (if i < 6 then 0x30d3983934c935554d41230f else (if i < 7 then 0x49139b4cd24935555d41460e else 0x3d74cf5d74d36cd38e3ce693)) else (if i < 9 then 0x6512cb2cb3cb3cf3cf3d34db else (if i < 10 then 0x3153d054c35955534d354519 else 0x50c3d12ce3d144b2ca28c50c)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x51c3d35cd2cc357352488314 else (if i < 13 then 0x49149240d69a48c508508314 else 0x4926a248e59230d34e38d654)) else (if i < 15 then 0x60a48a39028a39238a38e38e else (if i < 16 then 0x2d32cb50b41031430c3134d3 else 0x2d34d32ce40a38e40a289249))) else (if i < 20 then (if i < 18 then 0x4db49630a2cc410496311447 else (if i < 19 then 0x4504513cc65944b4c74c72d3 else 0x3513d839239849049235a413)) else (if i < 21 then 0x35145124d34d351459661851 else (if i < 22 then 0x49725134d34f44924d449359 else 0x24821229328f7cf2cf2d32d2)))))
private def z6b23x47 (i : Nat) : Nat := (if i < 35 then (if i < 29 then (if i < 26 then (if i < 24 then 0x3d154b19248a34934e54d3c9 else (if i < 25 then 0x80b60a18628a69124d50a2cf else 0x44d5d13d144c64f3d241c410)) else (if i < 27 then 0x20c30c51061862081040c5cd else (if i < 28 then 0x41050c414410318310410414 else 0x39e38e58e59229144c30c390))) else (if i < 32 then (if i < 30 then 0x20c31430c2081c7451249556 else (if i < 31 then 0x5d114524964830e40e151449 else 0x4d75df7cf3cb38f6cf3cf7ca)) else (if i < 33 then 0x2cd3cb4cb5cb3cf3cf1cb2cb else (if i < 34 then 0x18641020851d3553554102cb else 0x78959410460b34d1102d32cb)))) else (if i < 41 then (if i < 38 then (if i < 36 then 0x18a29259679e38e28e68e38e else (if i < 37 then 0x3cf28a28c38a48a58a38e38e else 0x3cf4921453cf1c74dc314314)) else (if i < 39 then 0x34d64d35d2154c30d740c303 else (if i < 40 then 0x18b2cb38e2d554934d34955d else 0x60c70751258b08e5c410e386))) else (if i < 44 then (if i < 42 then 0x34c28a51450c30c30851c30c else (if i < 43 then 0x2db45528135634d14a28a28d else 0x30b2534d32cb2cb4db2cb2d7)) else (if i < 45 then 0x28828a28031530c30424924c else (if i < 46 then 0x24818828a24724b2cb2c32cb else 0x81c9)))))
private def z6b0x47 (i : Nat) : Nat := (if i < 23 then z6b0x23 i else z6b23x47 i)
private def z6data (i : Nat) : Nat := z6b0x47 i
private def z6 (i : Nat) : Nat := readField 6 63 z6data i
private def metric6 : Metric := ⟨739,z6⟩
private theorem d6r0t92 : DistRegion a6 metric6 0 92 := distRegion (by decide +kernel)
private theorem d6r92t184 : DistRegion a6 metric6 92 184 := distRegion (by decide +kernel)
private theorem d6r0t184 : DistRegion a6 metric6 0 184 := joinDist d6r0t92 d6r92t184
private theorem d6r184t276 : DistRegion a6 metric6 184 276 := distRegion (by decide +kernel)
private theorem d6r276t369 : DistRegion a6 metric6 276 369 := distRegion (by decide +kernel)
private theorem d6r184t369 : DistRegion a6 metric6 184 369 := joinDist d6r184t276 d6r276t369
private theorem d6r0t369 : DistRegion a6 metric6 0 369 := joinDist d6r0t184 d6r184t369
private theorem d6r369t461 : DistRegion a6 metric6 369 461 := distRegion (by decide +kernel)
private theorem d6r461t554 : DistRegion a6 metric6 461 554 := distRegion (by decide +kernel)
private theorem d6r369t554 : DistRegion a6 metric6 369 554 := joinDist d6r369t461 d6r461t554
private theorem d6r554t646 : DistRegion a6 metric6 554 646 := distRegion (by decide +kernel)
private theorem d6r646t739 : DistRegion a6 metric6 646 739 := distRegion (by decide +kernel)
private theorem d6r554t739 : DistRegion a6 metric6 554 739 := joinDist d6r554t646 d6r646t739
private theorem d6r369t739 : DistRegion a6 metric6 369 739 := joinDist d6r369t554 d6r554t739
private theorem d6r0t739 : DistRegion a6 metric6 0 739 := joinDist d6r0t369 d6r369t739
theorem low6 {n b} (h : Play 3 n 6 b) : 12≤n := metricLeast c6 d6r0t739 h
end Sowing.Packed.Seed3
