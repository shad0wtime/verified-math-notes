import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool5 : List Nat := [0,1,2,3,6,7,8,9,14,15,22,23,31,39,47,48,55,56,60,61,62,63]
theorem poolOk5 : poolAt ⟨-5,3,5⟩ = pool5 := by decide +kernel
theorem scanOk5 : scan pool5 5 0 0 = true := by decide +kernel
#print axioms scanOk5
end Crescents
