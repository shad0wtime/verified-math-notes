import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool14 : List Nat := [0,1,2,3,6,7,8,14,15,23,31,39,40,48,54,55,56,57,60,61,62,63]
theorem poolOk14 : poolAt ⟨-17,1,29⟩ = pool14 := by decide +kernel
theorem scanOk14 : scan pool14 5 0 0 = true := by decide +kernel
#print axioms scanOk14
end Crescents
