import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool18 : List Nat := [0,1,2,3,4,6,7,8,9,14,15,23,31,39,40,48,55,56,57,61,62,63]
theorem poolOk18 : poolAt ⟨-9,21,29⟩ = pool18 := by decide +kernel
theorem scanOk18 : scan pool18 5 0 0 = true := by decide +kernel
#print axioms scanOk18
end Crescents
