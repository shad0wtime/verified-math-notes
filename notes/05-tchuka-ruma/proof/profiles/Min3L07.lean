import Seed3L07
import Metric
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace Sowing.Packed.Seed3
private def z7b0x36 (i : Nat) : Nat := (if i < 18 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x45555945155d30b38d3ce48c else 0x39144d30e44e5ce59649334d) else (if i < 3 then 0x3d25ce78f38f3ca29e58d34e else 0x81851461062471051471c3cb)) else (if i < 6 then (if i < 5 then 0x45230c40c30c410410514518 else 0x59048d59a48e68d39555555e) else (if i < 7 then 0x35535041050f41248c2d554d else (if i < 8 then 0x54925535d55575548c45048c else 0x39470e88d34e38f39a4ce393)))) else (if i < 13 then (if i < 11 then (if i < 10 then 0x59345749169635d55d765751 else 0x5d78db3d34db6db38f4cf50e) else (if i < 12 then 0x3cf3d34d34d77d74d37d73d7 else 0x51d4112cb3cb2d72cf3cf5cf)) else (if i < 15 then (if i < 14 then 0x54f44c55944d65030d354514 else 0x50c3cf3d338f4512cb29450c) else (if i < 16 then 0x50850c71451c5112d03d12cc else (if i < 17 then 0x84c30d34e35948d68d692508 else 0x41969531c51c7247103536cd))))) else (if i < 27 then (if i < 22 then (if i < 20 then (if i < 19 then 0x39254e4d6355513490496452 else 0x6926a249e78e5965a249a68d) else (if i < 21 then 0x58a38e40e38e58e392492892 else 0x4d34d34dc29228e49228e392)) else (if i < 24 then (if i < 23 then 0x4cb5102d841341030f2cc4d3 else 0x40a2d32cb38e38e40a2894d3) else (if i < 25 then 0x4c74c74d32db4d36db40a3ce else (if i < 26 then 0x49231049269a32044c64c651 else 0x6542db4db6e36cc49a3202d2)))) else (if i < 31 then (if i < 29 then (if i < 28 then 0x68d6954184d244f4554113d8 else 0x56145964e3d739a50e4da892) else (if i < 30 then 0x45975945966186145d74d555 else 0x24d34d3cf35534d351451861)) else (if i < 33 then (if i < 32 then 0x45545124965936164d451455 else 0x3cf3cb2924924926c9459351) else (if i < 34 then 0x34d54d38f24921249328f49a else (if i < 35 then 0x48a29a68944e6cd3c929248d else 0x4512cf4516592df4182d8186))))))
private def z7b36x73 (i : Nat) : Nat := (if i < 54 then (if i < 45 then (if i < 40 then (if i < 38 then (if i < 37 then 0x39071091829a6a24594ca791 else 0x49985164c6543cf5d7491690) else (if i < 39 then 0x82081041c70c51450d3594cd else 0x42081072061ca18510618618)) else (if i < 42 then (if i < 41 then 0x41041051420c30c38e31430c else 0x41852041441041860c818310) else (if i < 43 then 0x65538e396251451458310418 else (if i < 44 then 0x45131430c2081d145124e651 else 0x5c515124965921055a308251)))) else (if i < 49 then (if i < 47 then (if i < 46 then 0x8d75d165985241061838f5ca else 0x7cf3d34cb4ce5903cd3db3cf) else (if i < 48 then 0x34d3532cf7df3db9d35d77df else 0x5cb2df5cb3cf3cf3c72cb2cb)) else (if i < 51 then (if i < 50 then 0x34d5482104104172cf3df4d7 else 0x2104104cb2c6410408358614) else (if i < 52 then 0x44f5cd3962561046073d464b else (if i < 53 then 0x38a3ce30e68e3a2596518a20 else 0x30c30e79e39a99259679e78e))))) else (if i < 63 then (if i < 58 then (if i < 56 then (if i < 55 then 0x58a29e58a38e38e38628a28a else 0x4cc3141cf3cf3d628e39e496) else (if i < 57 then 0x6121cf3cf48f14f3cf1cc5d7 else 0x5e77d039630d2155430d718e)) else (if i < 60 then (if i < 59 then 0x55d75d34e34b35954d855553 else 0x35554954934d34d2492cb34d) else (if i < 61 then 0x5c438e3862d62cb18e38e38e else (if i < 62 then 0x5125a678b30751409614638e else 0x28c31471c71c30d312318520)))) else (if i < 68 then (if i < 65 then (if i < 64 then 0x34c31451450c30c30820c28a else 0xcd34d14a29528a28534d34d) else (if i < 66 then 0x44b5df45595d28b05514d356 else (if i < 67 then 0x2cb2c924b2cb4db6db6cb2cb else 0x24430c30c30b2d34d34cb2cb))) else (if i < 70 then (if i < 69 then 0x28a28010c31530c30c109509 else 0x2cb0c82cb2cb28a28a28a208) else (if i < 71 then 0x1ca2892492471c92432cb2cb else (if i < 72 then 0x24924624920820618820a28a else 0x1041451861882081c71c7))))))
private def z7b0x73 (i : Nat) : Nat := (if i < 36 then z7b0x36 i else z7b36x73 i)
private def z7data (i : Nat) : Nat := z7b0x73 i
private def z7 (i : Nat) : Nat := readField 6 63 z7data i
private def metric7 : Metric := ⟨1166,z7⟩
private theorem d7r0t72 : DistRegion a7 metric7 0 72 := distRegion (by decide +kernel)
private theorem d7r72t145 : DistRegion a7 metric7 72 145 := distRegion (by decide +kernel)
private theorem d7r0t145 : DistRegion a7 metric7 0 145 := joinDist d7r0t72 d7r72t145
private theorem d7r145t218 : DistRegion a7 metric7 145 218 := distRegion (by decide +kernel)
private theorem d7r218t291 : DistRegion a7 metric7 218 291 := distRegion (by decide +kernel)
private theorem d7r145t291 : DistRegion a7 metric7 145 291 := joinDist d7r145t218 d7r218t291
private theorem d7r0t291 : DistRegion a7 metric7 0 291 := joinDist d7r0t145 d7r145t291
private theorem d7r291t364 : DistRegion a7 metric7 291 364 := distRegion (by decide +kernel)
private theorem d7r364t437 : DistRegion a7 metric7 364 437 := distRegion (by decide +kernel)
private theorem d7r291t437 : DistRegion a7 metric7 291 437 := joinDist d7r291t364 d7r364t437
private theorem d7r437t510 : DistRegion a7 metric7 437 510 := distRegion (by decide +kernel)
private theorem d7r510t583 : DistRegion a7 metric7 510 583 := distRegion (by decide +kernel)
private theorem d7r437t583 : DistRegion a7 metric7 437 583 := joinDist d7r437t510 d7r510t583
private theorem d7r291t583 : DistRegion a7 metric7 291 583 := joinDist d7r291t437 d7r437t583
private theorem d7r0t583 : DistRegion a7 metric7 0 583 := joinDist d7r0t291 d7r291t583
private theorem d7r583t655 : DistRegion a7 metric7 583 655 := distRegion (by decide +kernel)
private theorem d7r655t728 : DistRegion a7 metric7 655 728 := distRegion (by decide +kernel)
private theorem d7r583t728 : DistRegion a7 metric7 583 728 := joinDist d7r583t655 d7r655t728
private theorem d7r728t801 : DistRegion a7 metric7 728 801 := distRegion (by decide +kernel)
private theorem d7r801t874 : DistRegion a7 metric7 801 874 := distRegion (by decide +kernel)
private theorem d7r728t874 : DistRegion a7 metric7 728 874 := joinDist d7r728t801 d7r801t874
private theorem d7r583t874 : DistRegion a7 metric7 583 874 := joinDist d7r583t728 d7r728t874
private theorem d7r874t947 : DistRegion a7 metric7 874 947 := distRegion (by decide +kernel)
private theorem d7r947t1020 : DistRegion a7 metric7 947 1020 := distRegion (by decide +kernel)
private theorem d7r874t1020 : DistRegion a7 metric7 874 1020 := joinDist d7r874t947 d7r947t1020
private theorem d7r1020t1093 : DistRegion a7 metric7 1020 1093 := distRegion (by decide +kernel)
private theorem d7r1093t1166 : DistRegion a7 metric7 1093 1166 := distRegion (by decide +kernel)
private theorem d7r1020t1166 : DistRegion a7 metric7 1020 1166 := joinDist d7r1020t1093 d7r1093t1166
private theorem d7r874t1166 : DistRegion a7 metric7 874 1166 := joinDist d7r874t1020 d7r1020t1166
private theorem d7r583t1166 : DistRegion a7 metric7 583 1166 := joinDist d7r583t874 d7r874t1166
private theorem d7r0t1166 : DistRegion a7 metric7 0 1166 := joinDist d7r0t583 d7r583t1166
theorem low7 {n b} (h : Play 3 n 7 b) : 12≤n := metricLeast c7 d7r0t1166 h
end Sowing.Packed.Seed3
