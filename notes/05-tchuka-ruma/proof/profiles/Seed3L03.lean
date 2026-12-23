import Seed3L02
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace Sowing.Packed.Seed3
private def g3rowdata (i : Nat) : Nat := (if i < 2 then (if i < 1 then 0x4047c8f11b6328608b21442644507a0d414c1d823008 else 0x60cbc9712d2584ac9512925049c9312524848c911212) else (if i < 3 then 0x8850ca114047e4f89e93c2764e89c93746c4d49a1332 else (if i < 4 then 0xaa550a99522a2540a794e29a530a594a29091ca31452 else 0x612c057caf15d2b856cad15a1b2560ab9562)))
private def g3row (i : Nat) : Nat := readField 11 2047 g3rowdata i
private def g3edgedata (i : Nat) : Nat := (if i < 3 then (if i < 1 then 0x428d03a0c22c8a8200901e05018046000300801 else (if i < 2 then 0x4789d8709b26a9941e98a5d168501504e922460f else 0xc582d0b02b0a8290a0a7298a5090a3289212801f)) else (if i < 5 then (if i < 4 then 0xa56902d0b3a6f32a2e020c530a6b07a2a010bc2e else 0xcfebeaf711af139ad4bb086bace6b8adcb680cb5) else (if i < 6 then 0x32e89a1a841284912047d18c5d10c3308b2d06c0 else 0xc384c)))
private def g3edge (i : Nat) : Nat := readField 10 1023 g3edgedata i
def a3 : Graph := sparseGraph 77 3 7 g3row g3edge
private def m3data (i : Nat) : Nat := (if i < 6 then (if i < 3 then (if i < 1 then 0x3a1004a62dc61c060002e0a38f02 else (if i < 2 then 0x20408600b043a7c6838096cc08d else 0x5a2de01362808102040890338081)) else (if i < 4 then 0x1e040812605a0100a89148004880 else (if i < 5 then 0x204095020408102040900204081 else 0x6a892454201597330809602bc098))) else (if i < 9 then (if i < 7 then 0x50010204f8002040a30204000 else (if i < 8 then 0x8e98001700540102012810204081 else 0x204081000003d020580000d93a9)) else (if i < 11 then (if i < 10 then 0x20004302e408100ec0810200032 else 0x204081000243f02040808204081) else (if i < 12 then 0x33648002040cc03100810204046 else 0x81))))
def t3 : MapTable := packedMap 28 7 7 m3data
private theorem l3r0x14 : Region a2 a3 t3 0 14 := mkRegion (by decide +kernel)
private theorem l3r14x28 : Region a2 a3 t3 14 28 := mkRegion (by decide +kernel)
private theorem l3j0x28 : Region a2 a3 t3 0 28 := joinRegion l3r0x14 l3r14x28
theorem c3 : Covers 3 3 a3 := next_covers c2 ⟨t3,tableFromRegion l3j0x28,by decide +kernel,by decide +kernel⟩
end Sowing.Packed.Seed3
