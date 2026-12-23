import Seed3L01
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace Sowing.Packed.Seed3
private def g2rowdata (i : Nat) : Nat := (if i < 1 then 0x592a9389245208f47235170a44a1e0b03806 else 0x8942a13027d3c9d4e26d33184ba)
private def g2row (i : Nat) : Nat := readField 9 511 g2rowdata i
private def g2edgedata (i : Nat) : Nat := (if i < 1 then 0x2f2e0d8c2baaa9870886258304600201 else (if i < 2 then 0xb9b8b7b5b68235a834aba58113121110 else 0xa41b3a))
private def g2edge (i : Nat) : Nat := readField 8 255 g2edgedata i
def a2 : Graph := sparseGraph 28 2 5 g2row g2edge
private def m2data (i : Nat) : Nat := (if i < 1 then 0xc6585ed6e768c14221c2 else 0x168478f9297ada666)
def t2 : MapTable := packedMap 5 6 5 m2data
private theorem l2r0x5 : Region a1 a2 t2 0 5 := mkRegion (by decide +kernel)
theorem c2 : Covers 3 2 a2 := next_covers c1 ⟨t2,tableFromRegion l2r0x5,by decide +kernel,by decide +kernel⟩
end Sowing.Packed.Seed3
