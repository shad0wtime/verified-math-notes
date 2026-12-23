import Finite
namespace Crescents
set_option maxHeartbeats 1000000000
set_option maxRecDepth 1000000
def pool10 : List Nat := [0,1,2,6,7,8,14,15,23,31,39,40,48,54,55,56,57,59,60,61,62,63]
theorem poolOk10 : poolAt ⟨-21,-9,29⟩ = pool10 := by decide +kernel
theorem scanOk10 : scan pool10 5 0 0 = true := by decide +kernel
#print axioms scanOk10
end Crescents
