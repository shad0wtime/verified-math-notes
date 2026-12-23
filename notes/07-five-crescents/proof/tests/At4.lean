import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool4 : List Nat := [0,1,2,3,6,7,8,14,15,22,23,31,39,47,48,54,55,56,60,61,62,63]
theorem poolOk4 : poolAt ⟨-5,1,5⟩ = pool4 := by decide +kernel
theorem scanOk4 : scan pool4 5 0 0 = true := by decide +kernel
#print axioms scanOk4
end Crescents
