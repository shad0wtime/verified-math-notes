import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool6 : List Nat := [0,1,2,3,4,5,6,7,8,9,14,15,22,23,31,39,47,48,55,56,61,62,63]
theorem poolOk6 : poolAt ⟨-1,1,1⟩ = pool6 := by decide +kernel
theorem scanOk6 : scan pool6 5 0 0 = true := by decide +kernel
#print axioms scanOk6
end Crescents
