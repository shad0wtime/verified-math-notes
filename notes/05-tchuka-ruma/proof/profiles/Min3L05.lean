import Seed3L05
import Metric
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace Sowing.Packed.Seed3
private def z5b0x29 (i : Nat) : Nat := (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 0x5992d4b5ad8d5083a9c8 else (if i < 2 then 0xa2d67539eb3b94e5a8ce else 0x632144318c6318c64210)) else (if i < 5 then (if i < 4 then 0x6b5494c925ab6cd51608 else 0x6b6147314b9396b6b535) else (if i < 6 then 0x7bdef9cd4e5b9d3945a9 else 0x79d6b7be675ad6b5ad6b))) else (if i < 10 then (if i < 8 then 0xa31894222b4128cab124 else (if i < 9 then 0x4318f9b569545aa53188 else 0x73a496a9cd6d25194194)) else (if i < 12 then (if i < 11 then 0x729d07294a53a4a7494e else 0x9cd6e4396c528735d103) else (if i < 13 then 0x3ad726296a649894ad67 else 0x6c5ea73a4d84e308bd73)))) else (if i < 21 then (if i < 17 then (if i < 15 then 0x4a72d8d6314e5b14b5ad else (if i < 16 then 0x6ad494ca626b52d6c5e9 else 0x5452d525715a1123494d)) else (if i < 19 then (if i < 18 then 0x6312d6c58f7ca1c848ca else 0x83b0c852148430c8510c) else (if i < 20 then 0x4b994625088c42c6418c else 0xdbdf12a628641c73c4b1))) else (if i < 25 then (if i < 23 then (if i < 22 then 0x7b6eb7ceeb79d6b5adcf else 0x698d02366b442005ad6b) else (if i < 24 then 0x9594e3294a769ce8128b else 0x78d923bdea5294e6594e)) else (if i < 27 then (if i < 26 then 0x72eb54b52dcb5e39c185 else 0x52a94a310cc3a4b2396e) else (if i < 28 then 0x9ce6b5ddb1536ca6b58c else 0x12a5ad6a6552c62d69)))))
private def z5data (i : Nat) : Nat := z5b0x29 i
private def z5 (i : Nat) : Nat := readField 5 31 z5data i
private def metric5 : Metric := ⟨462,z5⟩
private theorem d5r0t57 : DistRegion a5 metric5 0 57 := distRegion (by decide +kernel)
private theorem d5r57t115 : DistRegion a5 metric5 57 115 := distRegion (by decide +kernel)
private theorem d5r0t115 : DistRegion a5 metric5 0 115 := joinDist d5r0t57 d5r57t115
private theorem d5r115t173 : DistRegion a5 metric5 115 173 := distRegion (by decide +kernel)
private theorem d5r173t231 : DistRegion a5 metric5 173 231 := distRegion (by decide +kernel)
private theorem d5r115t231 : DistRegion a5 metric5 115 231 := joinDist d5r115t173 d5r173t231
private theorem d5r0t231 : DistRegion a5 metric5 0 231 := joinDist d5r0t115 d5r115t231
private theorem d5r231t288 : DistRegion a5 metric5 231 288 := distRegion (by decide +kernel)
private theorem d5r288t346 : DistRegion a5 metric5 288 346 := distRegion (by decide +kernel)
private theorem d5r231t346 : DistRegion a5 metric5 231 346 := joinDist d5r231t288 d5r288t346
private theorem d5r346t404 : DistRegion a5 metric5 346 404 := distRegion (by decide +kernel)
private theorem d5r404t462 : DistRegion a5 metric5 404 462 := distRegion (by decide +kernel)
private theorem d5r346t462 : DistRegion a5 metric5 346 462 := joinDist d5r346t404 d5r404t462
private theorem d5r231t462 : DistRegion a5 metric5 231 462 := joinDist d5r231t346 d5r346t462
private theorem d5r0t462 : DistRegion a5 metric5 0 462 := joinDist d5r0t231 d5r231t462
theorem low5 {n b} (h : Play 3 n 5 b) : 8≤n := metricLeast c5 d5r0t462 h
end Sowing.Packed.Seed3
