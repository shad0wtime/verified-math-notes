import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool13 : List Nat := [0,1,2,3,4,5,6,7,8,9,14,15,22,23,31,39,40,48,56,61,62,63]
theorem poolOk13 : poolAt ⟨-3,5,5⟩ = pool13 := by decide +kernel
theorem scanOk13 : scan pool13 5 0 0 = true := by decide +kernel
#print axioms scanOk13
end Crescents
