import Chunk
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace Sowing.Packed.Seed3
abbrev a0 := uniform 3
theorem c0 : Covers 3 0 a0 := covers0 _
private def g1rowdata (i : Nat) : Nat := 0x2a8da484
private def g1row (i : Nat) : Nat := readField 6 63 g1rowdata i
private def g1edgedata (i : Nat) : Nat := 0x8448e2601
private def g1edge (i : Nat) : Nat := readField 6 63 g1edgedata i
def a1 : Graph := sparseGraph 5 2 3 g1row g1edge
private def m1data (i : Nat) : Nat := 0x672a
def t1 : MapTable := packedMap 1 5 3 m1data
private theorem l1r0x1 : Region a0 a1 t1 0 1 := mkRegion (by decide +kernel)
theorem c1 : Covers 3 1 a1 := next_covers c0 ⟨t1,tableFromRegion l1r0x1,by decide +kernel,by decide +kernel⟩
end Sowing.Packed.Seed3
